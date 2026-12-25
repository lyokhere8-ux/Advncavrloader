const express = require('express');
const http = require('http');
const { Server } = require('socket.io');
const path = require('path');
const fs = require('fs');
const crypto = require('crypto');
const pino = require('pino');
const baileys = require('baileys');

const {
  default: makeWASocket,
  useMultiFileAuthState,
  DisconnectReason,
  delay,
  fetchLatestBaileysVersion,
  Browsers,
  makeCacheableSignalKeyStore
} = baileys;

const normalizeJid =
  typeof baileys.jidNormalizedUser === 'function'
    ? baileys.jidNormalizedUser
    : (jid) => {
        const raw = String(jid || '').trim();
        if (!raw) return '';
        const [userPart, domainPart] = raw.split('@');
        const cleanUser = String(userPart || '').split(':')[0];
        return domainPart ? `${cleanUser}@${domainPart}` : cleanUser;
      };

const app = express();
const server = http.createServer(app);
const io = new Server(server);

const PORT = Number(process.env.PORT || 3000);
const PANEL_BRAND = 'LEVI SŌKYOKU';
const PREMIUM_KEY = String(process.env.PREMIUM_KEY || 'LEVIDADDY09').trim();

const PUBLIC_DIR = path.join(__dirname, 'public');
const ASSETS_DIR = path.join(PUBLIC_DIR, 'assets');

const DATA_DIR = path.join(__dirname, process.env.DATA_DIR || 'data');
const USERS_FILE = path.join(DATA_DIR, 'users.json');
const STATES_DIR = path.join(DATA_DIR, 'states');
const SESSION_ROOT = path.join(__dirname, process.env.SESSION_DIR || 'auth');

const MIN_CUSTOM_DELAY = Number(process.env.MIN_CUSTOM_DELAY || 1000);
const MAX_ACCOUNTS_PER_USER = Number(process.env.MAX_ACCOUNTS_PER_USER || 5);
const MAX_LINES_PER_USER = Number(process.env.MAX_LINES_PER_USER || 5000);

fs.mkdirSync(DATA_DIR, { recursive: true });
fs.mkdirSync(STATES_DIR, { recursive: true });
fs.mkdirSync(SESSION_ROOT, { recursive: true });

app.disable('x-powered-by');
app.use((req, res, next) => {
  res.setHeader('X-Content-Type-Options', 'nosniff');
  res.setHeader('X-Frame-Options', 'SAMEORIGIN');
  res.setHeader('Referrer-Policy', 'no-referrer');
  next();
});

app.use(express.json({ limit: '5mb' }));

if (fs.existsSync(ASSETS_DIR)) {
  app.use('/assets', express.static(ASSETS_DIR, { fallthrough: false }));
  app.use('/assets', (err, req, res, next) => {
    if (err && err.status === 404) {
      return res.status(404).json({ ok: false, error: 'Asset not found', path: req.originalUrl });
    }
    return next(err);
  });
}
app.use(express.static(PUBLIC_DIR));

const rateBuckets = new Map();
function allowRate(ip, limit = 25, windowMs = 60_000) {
  const now = Date.now();
  const key = String(ip || 'unknown');
  const rec = rateBuckets.get(key) || { count: 0, resetAt: now + windowMs };
  if (now > rec.resetAt) {
    rec.count = 0;
    rec.resetAt = now + windowMs;
  }
  rec.count += 1;
  rateBuckets.set(key, rec);
  return rec.count <= limit;
}

const normalizeNum = (v) => String(v || '').replace(/\D/g, '');
const jidKey = (jid) => String(jid || '').split('@')[0].split(':')[0];
const safeUserKey = (id) => String(id || '').replace(/[^a-zA-Z0-9_-]/g, '_');

function writeJsonSafe(filePath, data) {
  const tmp = `${filePath}.${process.pid}.${crypto.randomBytes(4).toString('hex')}.tmp`;
  fs.writeFileSync(tmp, JSON.stringify(data, null, 2));
  fs.renameSync(tmp, filePath);
}

function parseQuoteList(raw) {
  return String(raw || '')
    .split(/[\r\n,]+/)
    .map((s) => s.trim())
    .filter(Boolean);
}

// Strict line-by-line parser: handles \r\n, \r, BOM, and ignores blank lines
function parseTxtLines(input) {
  const raw = Array.isArray(input) ? input.join('\n') : String(input || '');
  return raw
    .replace(/^\uFEFF/, '')
    .split(/\r\n|\r|\n/)
    .map((line) => line.trim())
    .filter(Boolean)
    .slice(0, MAX_LINES_PER_USER);
}

function parseCustomDelayMs(rawDelay, fallbackMs = 5000) {
  const num = Number(rawDelay);
  if (!Number.isFinite(num) || num <= 0) return Math.max(MIN_CUSTOM_DELAY, fallbackMs);
  const ms = num <= 120 ? Math.round(num * 1000) : Math.round(num);
  return Math.max(MIN_CUSTOM_DELAY, ms);
}

function formatCountStyle(style, countVal) {
  const tpl = String(style || '(count)').trim() || '(count)';
  if (/count/i.test(tpl)) return tpl.replace(/count/gi, String(countVal));
  return `${tpl} ${countVal}`;
}

function formatOutgoingText({
  tagText,
  topNameEnabled,
  topName,
  bottomNameEnabled,
  bottomName,
  lineText,
  countEnabled,
  countStyle,
  countVal
}) {
  const cleanTop = topNameEnabled ? String(topName || '').trim() : '';
  const cleanBottom = bottomNameEnabled ? String(bottomName || '').trim() : '';
  const cleanTags = String(tagText || '').trim();
  const cleanLine = String(lineText || '').replace(/\r?\n+/g, ' ').trim();

  const blocks = [];
  if (cleanTop) blocks.push(cleanTop);
  if (cleanTags) blocks.push(cleanTags);
  if (cleanLine) blocks.push(cleanLine);
  if (cleanBottom) blocks.push(cleanBottom);

  let body = blocks.join('\n');
  if (countEnabled) {
    const countLine = formatCountStyle(countStyle, countVal);
    body = body ? `${body}\n\n${countLine}` : countLine;
  }
  return body;
}

function hashPassword(password, salt = crypto.randomBytes(16).toString('hex')) {
  const derived = crypto.scryptSync(String(password), salt, 64).toString('hex');
  return `${salt}:${derived}`;
}

function verifyPassword(password, stored) {
  const [salt, keyHex] = String(stored || '').split(':');
  if (!salt || !keyHex) return false;
  const derived = crypto.scryptSync(String(password), salt, 64);
  const keyBuf = Buffer.from(keyHex, 'hex');
  if (derived.length !== keyBuf.length) return false;
  return crypto.timingSafeEqual(derived, keyBuf);
}

function loadUsers() {
  try {
    if (!fs.existsSync(USERS_FILE)) return [];
    const parsed = JSON.parse(fs.readFileSync(USERS_FILE, 'utf8'));
    return Array.isArray(parsed) ? parsed : [];
  } catch {
    return [];
  }
}

function saveUsers(users) {
  writeJsonSafe(USERS_FILE, users);
}

function setUserPremium(userId, isPremium) {
  const users = loadUsers();
  const idx = users.findIndex((u) => u.id === userId);
  if (idx === -1) return false;
  users[idx].premium = Boolean(isPremium);
  saveUsers(users);
  return true;
}

function seedDefaultAdminIfEmpty() {
  const users = loadUsers();
  if (users.length > 0) return;
  const defaultUser = String(process.env.PANEL_USER || '@leviakagun.com').trim().toLowerCase();
  const defaultPass = String(process.env.PANEL_PASS || 'LEVISVR09').trim();
  users.push({
    id: crypto.randomUUID(),
    username: defaultUser,
    passwordHash: hashPassword(defaultPass),
    role: 'admin',
    premium: false,
    createdAt: new Date().toISOString()
  });
  saveUsers(users);
}
seedDefaultAdminIfEmpty();

const authSessions = new Map();
const userRuntimes = new Map();

function userStateFile(userId) {
  return path.join(STATES_DIR, `${safeUserKey(userId)}.json`);
}
function userAuthDir(userId) {
  return path.join(SESSION_ROOT, safeUserKey(userId));
}
function loadPersistedUserState(userId) {
  try {
    const file = userStateFile(userId);
    if (!fs.existsSync(file)) return null;
    return JSON.parse(fs.readFileSync(file, 'utf8'));
  } catch {
    return null;
  }
}

function makeDefaultProfile() {
  return {
    lines: [],
    lineIndex: 0,
    msgCounter: 0,
    countEnabled: true,
    countStyle: '(count)',
    gcTopName: '',
    gcBottomName: '',
    gcTopNameEnabled: false,
    gcBottomNameEnabled: false,
    gcDelayMs: 5000,
    dmTopName: '',
    dmBottomName: '',
    dmTopNameEnabled: false,
    dmBottomNameEnabled: false,
    dmDelayMs: 5000
  };
}

function getAccountProfile(rt, phone) {
  const clean = normalizeNum(phone) || '_default';
  if (!rt.accountProfiles[clean]) {
    rt.accountProfiles[clean] = makeDefaultProfile();
  }
  return rt.accountProfiles[clean];
}

function getUserRuntime(userId) {
  const key = safeUserKey(userId);
  if (userRuntimes.has(key)) return userRuntimes.get(key);

  const persisted = loadPersistedUserState(key);
  const profiles = {};
  if (persisted?.accountProfiles && typeof persisted.accountProfiles === 'object') {
    for (const [k, v] of Object.entries(persisted.accountProfiles)) {
      const cleanKey = normalizeNum(k) || '_default';
      profiles[cleanKey] = {
        ...makeDefaultProfile(),
        ...v,
        lines: parseTxtLines(v?.lines || [])
      };
    }
  }

  const rt = {
    userId: key,
    accountProfiles: profiles,
    pairedNumbers: Array.isArray(persisted?.pairedNumbers)
      ? persisted.pairedNumbers.map(normalizeNum).filter(Boolean).slice(0, MAX_ACCOUNTS_PER_USER)
      : [],
    groups: Array.isArray(persisted?.groups) ? persisted.groups : [],
    sessions: new Map(),
    gcJobs: new Map(),
    dmJobs: new Map(),
    pendingGcJobs: Array.isArray(persisted?.gcJobs) ? persisted.gcJobs : [],
    pendingDmJobs: Array.isArray(persisted?.dmJobs) ? persisted.dmJobs : []
  };

  userRuntimes.set(key, rt);
  return rt;
}

function saveUserState(rt) {
  try {
    const gcJobsArr = [...rt.gcJobs.values()].map((j) => ({
      jobId: j.jobId,
      active: j.active,
      senderPhone: j.senderPhone,
      groupJid: j.groupJid,
      tagNumbers: j.tagNumbers,
      topName: j.topName,
      bottomName: j.bottomName,
      topNameEnabled: j.topNameEnabled,
      bottomNameEnabled: j.bottomNameEnabled,
      delayMs: j.delayMs,
      lineIndex: j.lineIndex
    }));

    const dmJobsArr = [...rt.dmJobs.values()].map((j) => ({
      jobId: j.jobId,
      active: j.active,
      senderPhone: j.senderPhone,
      dmJids: j.dmJids,
      topName: j.topName,
      bottomName: j.bottomName,
      topNameEnabled: j.topNameEnabled,
      bottomNameEnabled: j.bottomNameEnabled,
      delayMs: j.delayMs,
      lineIndex: j.lineIndex,
      targetIndex: j.targetIndex
    }));

    writeJsonSafe(userStateFile(rt.userId), {
      accountProfiles: rt.accountProfiles,
      pairedNumbers: rt.pairedNumbers,
      groups: rt.groups,
      gcJobs: gcJobsArr,
      dmJobs: dmJobsArr
    });
  } catch {}
}

function emitUserLog(userId, type, msg) {
  const time = new Date().toLocaleTimeString('en-GB', { hour12: false });
  io.to(`user:${safeUserKey(userId)}`).emit('log', { type, msg: `[${time}] ${msg}` });
}

function getSessionEntry(rt, phone) {
  const clean = normalizeNum(phone);
  if (!rt.sessions.has(clean)) {
    rt.sessions.set(clean, {
      phone: clean,
      sock: null,
      status: 'Offline',
      connectedNumber: clean,
      isConnecting: false,
      pendingPhone: clean
    });
  }
  return rt.sessions.get(clean);
}

function getExactOnlineSock(rt, phone) {
  const clean = normalizeNum(phone);
  if (!clean) return null;
  const entry = rt.sessions.get(clean);
  if (entry && entry.status === 'Online' && entry.sock) return entry;
  return null;
}

function getFirstOnlineSock(rt) {
  for (const entry of rt.sessions.values()) {
    if (entry.status === 'Online' && entry.sock) return entry;
  }
  return null;
}

async function syncUserGroups(rt, senderEntry) {
  if (!senderEntry?.sock || senderEntry.status !== 'Online') return;
  try {
    const allGroups = await senderEntry.sock.groupFetchAllParticipating();
    const list = Object.values(allGroups || {})
      .filter((g) => g?.id)
      .map((g) => ({
        jid: g.id,
        subject: g.subject || g.id,
        participantsCount: Array.isArray(g.participants) ? g.participants.length : 0,
        ownerPhone: senderEntry.phone
      }))
      .sort((a, b) => a.subject.localeCompare(b.subject));

    const merged = new Map();
    for (const g of rt.groups || []) merged.set(g.jid, g);
    for (const g of list) merged.set(g.jid, g);
    rt.groups = [...merged.values()];
    saveUserState(rt);
    io.to(`user:${rt.userId}`).emit('groups_update', rt.groups);
    emitUserLog(rt.userId, 'success', `[GC SYNC] ${list.length} groups fetched from +${senderEntry.phone}.`);
  } catch (err) {
    emitUserLog(rt.userId, 'error', `[GC SYNC ERR] ${err.message}`);
  }
}

function broadcastUserState(userId) {
  const rt = getUserRuntime(userId);
  const uniqueNums = new Set(rt.pairedNumbers.map(normalizeNum).filter(Boolean));
  for (const [k, s] of rt.sessions.entries()) {
    if (k) uniqueNums.add(k);
    if (s.status === 'Online' && s.connectedNumber) uniqueNums.add(normalizeNum(s.connectedNumber));
  }
  rt.pairedNumbers = [...uniqueNums].slice(0, MAX_ACCOUNTS_PER_USER);

  const accounts = rt.pairedNumbers.map((phone) => {
    const entry = rt.sessions.get(phone);
    const prof = getAccountProfile(rt, phone);
    const isOnline = entry?.status === 'Online';
    const activeGc = [...rt.gcJobs.values()].filter((j) => j.active && j.senderPhone === phone).length;
    const activeDm = [...rt.dmJobs.values()].filter((j) => j.active && j.senderPhone === phone).length;
    return {
      phone,
      status: isOnline ? 'Online' : 'Offline',
      connectedNumber: entry?.connectedNumber || phone,
      lineCount: prof.lines.length,
      msgCounter: prof.msgCounter,
      activeGc,
      activeDm
    };
  });

  const onlineAccounts = accounts.filter((a) => a.status === 'Online');
  const onlineCount = onlineAccounts.length;
  const offlineCount = Math.max(0, accounts.length - onlineCount);
  const primaryPhone = onlineAccounts[0]?.phone || rt.pairedNumbers[0] || '_default';
  const primaryProf = getAccountProfile(rt, primaryPhone);

  const activeGcJobs = [...rt.gcJobs.values()]
    .filter((j) => j.active)
    .map((j) => ({ jobId: j.jobId, senderPhone: j.senderPhone, groupJid: j.groupJid, delayMs: j.delayMs }));
  const activeDmJobs = [...rt.dmJobs.values()]
    .filter((j) => j.active)
    .map((j) => ({ jobId: j.jobId, senderPhone: j.senderPhone, targets: j.dmJids.length, delayMs: j.delayMs }));

  io.to(`user:${rt.userId}`).emit('status_update', {
    brand: PANEL_BRAND,
    status: onlineCount > 0 ? 'Online' : 'Offline',
    connectedNumber: onlineAccounts[0]?.connectedNumber || 'Not Connected',
    accounts,
    accountProfiles: rt.accountProfiles,
    pairedNumbers: rt.pairedNumbers,
    onlineCount,
    offlineCount,
    lineCount: primaryProf.lines.length,
    msgCounter: primaryProf.msgCounter,
    countEnabled: primaryProf.countEnabled,
    countStyle: primaryProf.countStyle,
    gcRunning: activeGcJobs.length > 0,
    gcJobs: activeGcJobs,
    gcSelectedJid: activeGcJobs[0]?.groupJid || '',
    dmRunning: activeDmJobs.length > 0,
    dmJobs: activeDmJobs,
    dmTargetCount: activeDmJobs.reduce((acc, j) => acc + j.targets, 0),
    gcDelayMs: activeGcJobs[0]?.delayMs || primaryProf.gcDelayMs || 5000,
    dmDelayMs: activeDmJobs[0]?.delayMs || primaryProf.dmDelayMs || 5000
  });
  io.to(`user:${rt.userId}`).emit('groups_update', rt.groups);
}

function extractToken(req) {
  const h = req.headers.authorization || '';
  return h.startsWith('Bearer ') ? h.slice(7).trim() : '';
}

function requireAuth(req, res, next) {
  const token = extractToken(req);
  const session = authSessions.get(token);
  if (!token || !session) return res.status(401).json({ ok: false, error: 'Unauthorized' });
  const dbUser = loadUsers().find((u) => u.id === session.userId);
  session.premium = Boolean(dbUser?.premium);
  req.user = session;
  next();
}

app.get('/', (req, res) => res.sendFile(path.join(PUBLIC_DIR, 'index.html')));

app.get('/health', (req, res) => {
  let anyOnline = false;
  for (const rt of userRuntimes.values()) {
    if ([...rt.sessions.values()].some((s) => s.status === 'Online')) { anyOnline = true; break; }
  }
  res.status(200).json({ ok: true, status: anyOnline ? 'Online' : 'Offline' });
});

app.post('/api/register', (req, res) => {
  if (!allowRate(req.ip, 15, 60_000)) return res.status(429).json({ ok: false, error: 'Too many requests' });
  const username = String(req.body?.user || '').trim().toLowerCase();
  const password = String(req.body?.pass || '').trim();
  if (username.length < 3 || password.length < 6) {
    return res.status(400).json({ ok: false, error: 'Username (3+) and password (6+) required.' });
  }
  const users = loadUsers();
  if (users.some((u) => u.username === username)) {
    return res.status(409).json({ ok: false, error: 'Username already exists.' });
  }
  const user = {
    id: crypto.randomUUID(),
    username,
    passwordHash: hashPassword(password),
    role: 'user',
    premium: false,
    createdAt: new Date().toISOString()
  };
  users.push(user);
  saveUsers(users);

  const token = crypto.randomBytes(24).toString('hex');
  const session = { userId: user.id, username: user.username, role: user.role, premium: false };
  authSessions.set(token, session);
  res.json({ ok: true, token, user: session });
});

app.post('/api/login', (req, res) => {
  if (!allowRate(req.ip, 25, 60_000)) return res.status(429).json({ ok: false, error: 'Too many requests' });
  const username = String(req.body?.user || '').trim().toLowerCase();
  const password = String(req.body?.pass || '').trim();
  const user = loadUsers().find((u) => u.username === username);
  if (!user || !verifyPassword(password, user.passwordHash)) {
    return res.status(401).json({ ok: false, error: 'Invalid credentials' });
  }
  const token = crypto.randomBytes(24).toString('hex');
  const session = { userId: user.id, username: user.username, role: user.role, premium: Boolean(user.premium) };
  authSessions.set(token, session);
  res.json({ ok: true, token, user: session });
});

app.post('/api/premium/unlock', requireAuth, (req, res) => {
  if (!allowRate(req.ip, 15, 60_000)) return res.status(429).json({ ok: false, error: 'Too many requests' });
  const key = String(req.body?.key || '').trim();
  if (!key || key !== PREMIUM_KEY) {
    return res.status(403).json({ ok: false, error: 'Wrong PREMIUM password' });
  }
  setUserPremium(req.user.userId, true);
  req.user.premium = true;
  io.to(`user:${safeUserKey(req.user.userId)}`).emit('premium_status', { premium: true });
  res.json({ ok: true, premium: true });
});

app.post('/api/logout', requireAuth, (req, res) => {
  authSessions.delete(extractToken(req));
  res.json({ ok: true });
});

async function buildGroupMentions(rt, groupJid, rawTagInputs, senderSock) {
  const cleanNums = (Array.isArray(rawTagInputs) ? rawTagInputs : [])
    .map(normalizeNum)
    .filter((n) => n.length >= 7);
  if (!cleanNums.length) return { tagText: '', mentions: [], details: [] };

  let participants = [];
  try {
    const meta = await senderSock.groupMetadata(groupJid);
    participants = Array.isArray(meta?.participants) ? meta.participants : [];
  } catch (err) {
    emitUserLog(rt.userId, 'error', `[GROUP META ERR] ${err.message}`);
  }

  const mentions = [];
  const tagLabels = [];
  const details = [];
  for (const num of cleanNums) {
    const matched = participants.find((p) =>
      [p?.jid, p?.id, p?.lid, p?.phoneNumber].filter(Boolean).some((c) => {
        const key = jidKey(c);
        return key === num || (key.length >= 7 && num.endsWith(key)) || (num.length >= 7 && key.endsWith(num));
      })
    );
    if (matched) {
      const exactJid = matched?.lid || matched?.jid || matched?.id;
      const target = exactJid.endsWith('@lid') ? exactJid : normalizeJid(exactJid);
      const handle = `@${jidKey(target)}`;
      if (!mentions.includes(target)) mentions.push(target);
      tagLabels.push(handle);
      details.push(`${num}->${handle}`);
    } else {
      const fallback = `${num}@s.whatsapp.net`;
      if (!mentions.includes(fallback)) mentions.push(fallback);
      tagLabels.push(`@${num}`);
      details.push(`${num}->UNMATCHED`);
    }
  }
  return { tagText: tagLabels.join(' '), mentions, details };
}

async function sendLineWithCustomGap(rt, senderEntry, targetJid, text, mentions = [], customDelayMs = 5000, quoteMsg = null) {
  if (!senderEntry?.sock || senderEntry.status !== 'Online') return null;
  try {
    const typingWait = Math.min(1800, Math.max(250, Math.floor(customDelayMs * 0.35)));
    await senderEntry.sock.sendPresenceUpdate('composing', targetJid).catch(() => {});
    await delay(typingWait);
    await senderEntry.sock.sendPresenceUpdate('paused', targetJid).catch(() => {});
    const payload = mentions.length ? { text, mentions } : { text };
    const opts = quoteMsg ? { quoted: quoteMsg } : undefined;
    return await senderEntry.sock.sendMessage(targetJid, payload, opts);
  } catch (err) {
    emitUserLog(rt.userId, 'error', `[SEND ERROR +${senderEntry.phone}] ${err.message}`);
    return null;
  }
}

function startGcJobInterval(rt, job) {
  if (!job?.active) return;
  if (job.timer) clearInterval(job.timer);

  job.timer = setInterval(async () => {
    if (!job.active || job.busy) return;
    const sender = getExactOnlineSock(rt, job.senderPhone);
    const prof = getAccountProfile(rt, job.senderPhone);
    if (!sender || !prof.lines.length || !job.groupJid) return;

    job.busy = true;
    try {
      const idx = job.lineIndex % prof.lines.length;
      const line = prof.lines[idx];
      job.lineIndex = (idx + 1) % prof.lines.length;
      prof.msgCounter += 1;
      saveUserState(rt);

      const { tagText, mentions, details } = await buildGroupMentions(
        rt,
        job.groupJid,
        job.tagNumbers,
        sender.sock
      );
      const finalMsg = formatOutgoingText({
        tagText,
        topNameEnabled: job.topNameEnabled,
        topName: job.topName,
        bottomNameEnabled: job.bottomNameEnabled,
        bottomName: job.bottomName,
        lineText: line,
        countEnabled: prof.countEnabled,
        countStyle: prof.countStyle,
        countVal: prof.msgCounter
      });

      const sent = await sendLineWithCustomGap(rt, sender, job.groupJid, finalMsg, mentions, job.delayMs);
      if (sent) {
        broadcastUserState(rt.userId);
        emitUserLog(rt.userId, 'success', `[GC #${prof.msgCounter} +${sender.phone}] Line ${idx + 1}/${prof.lines.length}${details.length ? ` | ${details.join(', ')}` : ''}`);
      }
    } finally {
      job.busy = false;
    }
  }, job.delayMs);
}

function startDmJobInterval(rt, job) {
  if (!job?.active) return;
  if (job.timer) clearInterval(job.timer);

  job.timer = setInterval(async () => {
    if (!job.active || job.busy) return;
    const sender = getExactOnlineSock(rt, job.senderPhone);
    const prof = getAccountProfile(rt, job.senderPhone);
    if (!sender || !prof.lines.length || !job.dmJids.length) return;

    job.busy = true;
    try {
      const targetJid = job.dmJids[job.targetIndex % job.dmJids.length];
      job.targetIndex = (job.targetIndex + 1) % job.dmJids.length;
      const idx = job.lineIndex % prof.lines.length;
      const line = prof.lines[idx];
      job.lineIndex = (idx + 1) % prof.lines.length;
      prof.msgCounter += 1;
      saveUserState(rt);

      const finalMsg = formatOutgoingText({
        tagText: '',
        topNameEnabled: job.topNameEnabled,
        topName: job.topName,
        bottomNameEnabled: job.bottomNameEnabled,
        bottomName: job.bottomName,
        lineText: line,
        countEnabled: prof.countEnabled,
        countStyle: prof.countStyle,
        countVal: prof.msgCounter
      });

      const sent = await sendLineWithCustomGap(rt, sender, targetJid, finalMsg, [], job.delayMs);
      if (sent) {
        broadcastUserState(rt.userId);
        emitUserLog(rt.userId, 'success', `[DM #${prof.msgCounter} +${sender.phone}] Line ${idx + 1}/${prof.lines.length} -> ${jidKey(targetJid)}`);
      }
    } finally {
      job.busy = false;
    }
  }, job.delayMs);
}

function resumePersistedJobsForAccount(rt, phone) {
  const clean = normalizeNum(phone);
  for (const saved of rt.pendingGcJobs || []) {
    if (normalizeNum(saved.senderPhone) === clean && saved.active && saved.groupJid) {
      const jobId = `${clean}:${saved.groupJid}`;
      const existing = rt.gcJobs.get(jobId);
      if (!existing || !existing.active) {
        const job = {
          jobId,
          active: true,
          senderPhone: clean,
          groupJid: saved.groupJid,
          tagNumbers: Array.isArray(saved.tagNumbers) ? saved.tagNumbers : [],
          topName: String(saved.topName || '').trim(),
          bottomName: String(saved.bottomName || '').trim(),
          topNameEnabled: Boolean(saved.topNameEnabled),
          bottomNameEnabled: Boolean(saved.bottomNameEnabled),
          delayMs: parseCustomDelayMs(saved.delayMs, 5000),
          lineIndex: Number(saved.lineIndex || 0),
          timer: null,
          busy: false
        };
        rt.gcJobs.set(jobId, job);
        startGcJobInterval(rt, job);
      }
    }
  }
  for (const saved of rt.pendingDmJobs || []) {
    if (normalizeNum(saved.senderPhone) === clean && saved.active && Array.isArray(saved.dmJids) && saved.dmJids.length) {
      const jobId = clean;
      const existing = rt.dmJobs.get(jobId);
      if (!existing || !existing.active) {
        const job = {
          jobId,
          active: true,
          senderPhone: clean,
          dmJids: saved.dmJids,
          topName: String(saved.topName || '').trim(),
          bottomName: String(saved.bottomName || '').trim(),
          topNameEnabled: Boolean(saved.topNameEnabled),
          bottomNameEnabled: Boolean(saved.bottomNameEnabled),
          delayMs: parseCustomDelayMs(saved.delayMs, 5000),
          lineIndex: Number(saved.lineIndex || 0),
          targetIndex: Number(saved.targetIndex || 0),
          timer: null,
          busy: false
        };
        rt.dmJobs.set(jobId, job);
        startDmJobInterval(rt, job);
      }
    }
  }
}

async function connectWhatsAppForUser(rt, phone, requestPair = false) {
  const clean = normalizeNum(phone);
  if (!clean || clean.length < 10) return;

  getAccountProfile(rt, clean);
  if (!rt.pairedNumbers.includes(clean)) {
    if (rt.pairedNumbers.length >= MAX_ACCOUNTS_PER_USER) {
      return emitUserLog(rt.userId, 'error', `[LIMIT] Max ${MAX_ACCOUNTS_PER_USER} accounts per user.`);
    }
    rt.pairedNumbers.push(clean);
    saveUserState(rt);
  }

  const entry = getSessionEntry(rt, clean);
  if (requestPair) entry.pendingPhone = clean;
  if (entry.isConnecting) return;
  entry.isConnecting = true;

  const authPath = path.join(userAuthDir(rt.userId), clean);
  fs.mkdirSync(authPath, { recursive: true });

  try {
    const { state, saveCreds } = await useMultiFileAuthState(authPath);
    const { version } = await fetchLatestBaileysVersion();
    const sock = makeWASocket({
      version,
      logger: pino({ level: 'silent' }),
      auth: { creds: state.creds, keys: makeCacheableSignalKeyStore(state.keys, pino({ level: 'silent' })) },
      browser: Browsers.ubuntu('Chrome'),
      printQRInTerminal: false,
      markOnlineOnConnect: false,
      syncFullHistory: false,
      keepAliveIntervalMs: 25000
    });

    entry.sock = sock;
    sock.ev.on('creds.update', saveCreds);
    let pairAsked = false;

    sock.ev.on('connection.update', async ({ connection, lastDisconnect }) => {
      if (!state.creds.registered && !pairAsked && entry.pendingPhone && (connection === 'connecting' || connection === 'open' || !connection)) {
        pairAsked = true;
        try {
          await delay(3000);
          let code = await sock.requestPairingCode(entry.pendingPhone);
          code = code?.match(/.{1,4}/g)?.join('-') || code;
          emitUserLog(rt.userId, 'success', `[PAIRING +${entry.pendingPhone}] Code ready.`);
          io.to(`user:${rt.userId}`).emit('pairing_code', { phone: entry.pendingPhone, code });
        } catch (err) {
          pairAsked = false;
          emitUserLog(rt.userId, 'error', `[PAIRING FAILED +${entry.pendingPhone}] ${err.message}`);
        }
      }

      if (connection === 'open') {
        entry.isConnecting = false;
        entry.pendingPhone = null;
        const num = sock.user?.id ? jidKey(sock.user.id) : clean;
        entry.connectedNumber = num;
        entry.status = 'Online';
        broadcastUserState(rt.userId);
        emitUserLog(rt.userId, 'success', `[ONLINE] +${num} connected.`);
        await syncUserGroups(rt, entry);
        resumePersistedJobsForAccount(rt, clean);
      }

      if (connection === 'close') {
        entry.isConnecting = false;
        pairAsked = false;
        entry.sock = null;
        entry.status = 'Offline';
        const code = lastDisconnect?.error?.output?.statusCode;
        broadcastUserState(rt.userId);
        emitUserLog(rt.userId, 'error', `[OFFLINE +${clean}] Closed (${code || 'N/A'}).`);
        if (code !== DisconnectReason.loggedOut) {
          setTimeout(() => connectWhatsAppForUser(rt, clean, false), 7000);
        } else {
          entry.pendingPhone = null;
          if (fs.existsSync(authPath)) fs.rmSync(authPath, { recursive: true, force: true });
        }
      }
    });
  } catch (err) {
    entry.isConnecting = false;
    emitUserLog(rt.userId, 'error', `[SOCKET ERROR +${clean}] ${err.message}`);
    setTimeout(() => connectWhatsAppForUser(rt, clean, false), 7000);
  }
}

function restoreAllUsersSessions() {
  if (!fs.existsSync(SESSION_ROOT)) return;
  for (const userDir of fs.readdirSync(SESSION_ROOT, { withFileTypes: true })) {
    if (!userDir.isDirectory()) continue;
    const rt = getUserRuntime(userDir.name);
    const fullUserAuth = path.join(SESSION_ROOT, userDir.name);
    for (const phoneDir of fs.readdirSync(fullUserAuth, { withFileTypes: true })) {
      if (!phoneDir.isDirectory()) continue;
      const phone = normalizeNum(phoneDir.name);
      if (phone && fs.existsSync(path.join(fullUserAuth, phoneDir.name, 'creds.json'))) {
        connectWhatsAppForUser(rt, phone, false);
      }
    }
  }
}

io.use((socket, next) => {
  const token = socket.handshake.auth?.token;
  const session = authSessions.get(token);
  if (!token || !session) return next(new Error('Unauthorized'));
  socket.data.user = session;
  next();
});

io.on('connection', (socket) => {
  const userId = safeUserKey(socket.data.user.userId);
  const rt = getUserRuntime(userId);
  socket.join(`user:${userId}`);
  const dbUser = loadUsers().find((u) => u.id === socket.data.user.userId);
  socket.emit('premium_status', { premium: Boolean(dbUser?.premium) });
  broadcastUserState(userId);

  const isPremium = () => Boolean(loadUsers().find((u) => u.id === socket.data.user.userId)?.premium);

  const resolveAccountPhone = (phone) => {
    const clean = normalizeNum(phone);
    if (clean) return clean;
    const firstOn = getFirstOnlineSock(rt);
    return firstOn?.phone || rt.pairedNumbers[0] || '_default';
  };

  socket.on('refresh_groups', async ({ senderPhone } = {}) => {
    const clean = resolveAccountPhone(senderPhone);
    const sender = getExactOnlineSock(rt, clean);
    if (!sender) return emitUserLog(userId, 'error', `[GC SYNC] +${clean} is not online.`);
    await syncUserGroups(rt, sender);
  });

  socket.on('pair_bot', async ({ phone }) => {
    const clean = normalizeNum(phone);
    if (!clean || clean.length < 10) return emitUserLog(userId, 'error', '[ERROR] Enter valid number.');
    if (!isPremium() && rt.pairedNumbers.length >= 1 && !rt.pairedNumbers.includes(clean)) {
      return emitUserLog(userId, 'error', '[PREMIUM] Unlock PREMIUM for multi-account pairing.');
    }
    emitUserLog(userId, 'info', `[PAIRING] Generating code for +${clean}...`);
    await connectWhatsAppForUser(rt, clean, true);
  });

  socket.on('logout_bot', async ({ phone } = {}) => {
    if (!isPremium()) return emitUserLog(userId, 'error', '[PREMIUM] Unlink requires PREMIUM.');
    const target = normalizeNum(phone) || [...rt.sessions.keys()][0] || '';
    if (!target) return;

    for (const [k, job] of rt.gcJobs.entries()) {
      if (job.senderPhone === target) { if (job.timer) clearInterval(job.timer); rt.gcJobs.delete(k); }
    }
    for (const [k, job] of rt.dmJobs.entries()) {
      if (job.senderPhone === target) { if (job.timer) clearInterval(job.timer); rt.dmJobs.delete(k); }
    }

    const entry = rt.sessions.get(target);
    if (entry?.sock) { try { await entry.sock.logout(); } catch {} }
    const authPath = path.join(userAuthDir(userId), target);
    if (fs.existsSync(authPath)) fs.rmSync(authPath, { recursive: true, force: true });
    rt.sessions.delete(target);
    rt.pairedNumbers = rt.pairedNumbers.filter((n) => n !== target);
    saveUserState(rt);
    broadcastUserState(userId);
  });

  socket.on('upload_lines', ({ senderPhone, lines }) => {
    const parsed = parseTxtLines(lines);
    if (!parsed.length) return emitUserLog(userId, 'error', '[ERROR] File is empty.');
    const cleanPhone = resolveAccountPhone(senderPhone);
    const prof = getAccountProfile(rt, cleanPhone);
    prof.lines = parsed;
    prof.lineIndex = 0;
    saveUserState(rt);
    broadcastUserState(userId);
    emitUserLog(userId, 'success', `[LINES +${cleanPhone}] ${prof.lines.length} lines loaded (line-by-line).`);
  });

  socket.on('update_count_config', ({ senderPhone, enabled, style, reset }) => {
    const cleanPhone = resolveAccountPhone(senderPhone);
    const prof = getAccountProfile(rt, cleanPhone);
    if (typeof enabled === 'boolean') prof.countEnabled = enabled;
    if (typeof style === 'string' && style.trim()) prof.countStyle = style.trim();
    if (reset) prof.msgCounter = 0;
    saveUserState(rt);
    broadcastUserState(userId);
  });

  socket.on('update_gc_names', ({ senderPhone, topNameEnabled, topName, bottomNameEnabled, bottomName, targetName }) => {
    const cleanPhone = resolveAccountPhone(senderPhone);
    const prof = getAccountProfile(rt, cleanPhone);
    if (typeof topNameEnabled === 'boolean') prof.gcTopNameEnabled = topNameEnabled;
    if (typeof bottomNameEnabled === 'boolean') prof.gcBottomNameEnabled = bottomNameEnabled;
    if (typeof topName === 'string') prof.gcTopName = topName.trim();
    if (typeof bottomName === 'string') prof.gcBottomName = bottomName.trim();
    if (!prof.gcTopName && typeof targetName === 'string') prof.gcTopName = targetName.trim();

    for (const job of rt.gcJobs.values()) {
      if (job.senderPhone === cleanPhone && job.active) {
        job.topNameEnabled = prof.gcTopNameEnabled;
        job.bottomNameEnabled = prof.gcBottomNameEnabled;
        job.topName = prof.gcTopName;
        job.bottomName = prof.gcBottomName;
      }
    }
    saveUserState(rt);
    broadcastUserState(userId);
  });

  socket.on('start_gc_loop', async ({
    senderPhone,
    groupJid,
    gcTarget,
    tagNumbers,
    topName,
    bottomName,
    topNameEnabled,
    bottomNameEnabled,
    delayMs,
    lines
  }) => {
    const cleanPhone = resolveAccountPhone(senderPhone);
    const sender = getExactOnlineSock(rt, cleanPhone);
    if (!sender) return emitUserLog(userId, 'error', `[ERROR] Selected account +${cleanPhone} is not online.`);

    const prof = getAccountProfile(rt, cleanPhone);
    const incomingLines = parseTxtLines(lines);
    if (incomingLines.length) {
      prof.lines = incomingLines;
      prof.lineIndex = 0;
    }
    if (!prof.lines.length) return emitUserLog(userId, 'error', `[ERROR] Upload .txt lines for +${cleanPhone} first.`);

    const selectedJid = String(groupJid || gcTarget || '').trim();
    if (!selectedJid.endsWith('@g.us')) {
      return emitUserLog(userId, 'error', '[ERROR] Select a fetched GC from the list.');
    }

    const cleanTags = isPremium()
      ? (Array.isArray(tagNumbers) ? tagNumbers : parseQuoteList(tagNumbers)).map(normalizeNum).filter((n) => n.length >= 7)
      : [];
    const customMs = parseCustomDelayMs(delayMs, prof.gcDelayMs || 5000);

    const jobId = `${cleanPhone}:${selectedJid}`;
    const existing = rt.gcJobs.get(jobId);
    if (existing?.timer) clearInterval(existing.timer);

    const job = {
      jobId,
      active: true,
      senderPhone: cleanPhone,
      groupJid: selectedJid,
      tagNumbers: cleanTags,
      topName: String(topName || '').trim(),
      bottomName: String(bottomName || '').trim(),
      topNameEnabled: Boolean(topNameEnabled),
      bottomNameEnabled: Boolean(bottomNameEnabled),
      delayMs: customMs,
      lineIndex: 0,
      timer: null,
      busy: false
    };

    prof.gcTopName = job.topName;
    prof.gcBottomName = job.bottomName;
    prof.gcTopNameEnabled = job.topNameEnabled;
    prof.gcBottomNameEnabled = job.bottomNameEnabled;
    prof.gcDelayMs = customMs;

    rt.gcJobs.set(jobId, job);
    saveUserState(rt);
    broadcastUserState(userId);
    startGcJobInterval(rt, job);
    emitUserLog(userId, 'success', `[GC START +${cleanPhone}] ${selectedJid} | Lines: ${prof.lines.length} | Delay: ${customMs}ms`);
  });

  socket.on('update_gc_delay', ({ senderPhone, groupJid, delayMs }) => {
    const cleanPhone = resolveAccountPhone(senderPhone);
    const prof = getAccountProfile(rt, cleanPhone);
    const customMs = parseCustomDelayMs(delayMs, 5000);
    prof.gcDelayMs = customMs;

    for (const job of rt.gcJobs.values()) {
      if (job.senderPhone === cleanPhone && (!groupJid || job.groupJid === groupJid) && job.active) {
        job.delayMs = customMs;
        startGcJobInterval(rt, job);
      }
    }
    saveUserState(rt);
    broadcastUserState(userId);
  });

  socket.on('stop_gc_loop', ({ senderPhone, groupJid } = {}) => {
    const cleanPhone = normalizeNum(senderPhone);
    for (const [k, job] of rt.gcJobs.entries()) {
      const matchPhone = !cleanPhone || job.senderPhone === cleanPhone;
      const matchGc = !groupJid || job.groupJid === groupJid;
      if (matchPhone && matchGc) {
        if (job.timer) clearInterval(job.timer);
        rt.gcJobs.delete(k);
      }
    }
    saveUserState(rt);
    broadcastUserState(userId);
    emitUserLog(userId, 'info', `[GC STOP] ${cleanPhone ? `+${cleanPhone}` : 'All'} halted.`);
  });

  socket.on('update_dm_target_name', ({ senderPhone, topNameEnabled, targetName }) => {
    const cleanPhone = resolveAccountPhone(senderPhone);
    const prof = getAccountProfile(rt, cleanPhone);
    if (typeof topNameEnabled === 'boolean') prof.dmTopNameEnabled = topNameEnabled;
    if (typeof targetName === 'string') prof.dmTopName = targetName.trim();
    const job = rt.dmJobs.get(cleanPhone);
    if (job?.active) {
      job.topNameEnabled = prof.dmTopNameEnabled;
      job.topName = prof.dmTopName;
    }
    saveUserState(rt);
  });

  socket.on('update_dm_delay', ({ senderPhone, delayMs }) => {
    const cleanPhone = resolveAccountPhone(senderPhone);
    const prof = getAccountProfile(rt, cleanPhone);
    const customMs = parseCustomDelayMs(delayMs, 5000);
    prof.dmDelayMs = customMs;
    const job = rt.dmJobs.get(cleanPhone);
    if (job?.active) {
      job.delayMs = customMs;
      startDmJobInterval(rt, job);
    }
    saveUserState(rt);
  });

  socket.on('start_dm_loop', ({ senderPhone, dmNumbers, topNameEnabled, targetName, delayMs, lines }) => {
    if (!isPremium()) return emitUserLog(userId, 'error', '[PREMIUM] Direct Feed requires PREMIUM.');
    const cleanPhone = resolveAccountPhone(senderPhone);
    const sender = getExactOnlineSock(rt, cleanPhone);
    if (!sender) return emitUserLog(userId, 'error', `[ERROR] Selected account +${cleanPhone} is not online.`);

    const prof = getAccountProfile(rt, cleanPhone);
    const incomingLines = parseTxtLines(lines);
    if (incomingLines.length) {
      prof.lines = incomingLines;
      prof.lineIndex = 0;
    }
    if (!prof.lines.length) return emitUserLog(userId, 'error', `[ERROR] Upload .txt file for +${cleanPhone} first.`);

    const cleanNumbers = (Array.isArray(dmNumbers) ? dmNumbers : parseQuoteList(dmNumbers))
      .map(normalizeNum)
      .filter((n) => n.length >= 7);
    if (!cleanNumbers.length) return emitUserLog(userId, 'error', '[ERROR] Enter number.');

    const customMs = parseCustomDelayMs(delayMs, prof.dmDelayMs || 5000);
    const existing = rt.dmJobs.get(cleanPhone);
    if (existing?.timer) clearInterval(existing.timer);

    const job = {
      jobId: cleanPhone,
      active: true,
      senderPhone: cleanPhone,
      dmJids: cleanNumbers.map((n) => `${n}@s.whatsapp.net`),
      topName: typeof targetName === 'string' ? targetName.trim() : prof.dmTopName,
      bottomName: prof.dmBottomName,
      topNameEnabled: typeof topNameEnabled === 'boolean' ? topNameEnabled : prof.dmTopNameEnabled,
      bottomNameEnabled: prof.dmBottomNameEnabled,
      delayMs: customMs,
      lineIndex: 0,
      targetIndex: 0,
      timer: null,
      busy: false
    };
    prof.dmDelayMs = customMs;
    rt.dmJobs.set(cleanPhone, job);
    saveUserState(rt);
    broadcastUserState(userId);
    startDmJobInterval(rt, job);
  });

  socket.on('stop_dm_loop', ({ senderPhone } = {}) => {
    if (!isPremium()) return;
    const cleanPhone = normalizeNum(senderPhone);
    if (cleanPhone) {
      const job = rt.dmJobs.get(cleanPhone);
      if (job?.timer) clearInterval(job.timer);
      rt.dmJobs.delete(cleanPhone);
    } else {
      for (const [k, job] of rt.dmJobs.entries()) {
        if (job.timer) clearInterval(job.timer);
        rt.dmJobs.delete(k);
      }
    }
    saveUserState(rt);
    broadcastUserState(userId);
  });

  socket.on('send_slide_swipe', async ({ senderPhone, targetJid, mode = 'slide', count = 1, text = '', lines = [] }) => {
    if (!isPremium()) return emitUserLog(userId, 'error', '[PREMIUM] Slide/Swipe requires PREMIUM.');
    const cleanPhone = resolveAccountPhone(senderPhone);
    const sender = getExactOnlineSock(rt, cleanPhone);
    const cleanTarget = String(targetJid || '').trim();
    if (!sender || !cleanTarget) return emitUserLog(userId, 'error', `[SLIDE/SWIPE] +${cleanPhone} offline or target missing.`);
    const jid = cleanTarget.includes('@') ? cleanTarget : `${normalizeNum(cleanTarget)}@s.whatsapp.net`;

    const prof = getAccountProfile(rt, cleanPhone);
    const incomingLines = parseTxtLines(lines);
    if (incomingLines.length) prof.lines = incomingLines;
    const pool = prof.lines.length ? prof.lines : parseTxtLines(text || 'Slide');
    const total = Math.min(10, Math.max(1, Number(count) || 1));
    const actionMode = mode === 'swipe' ? 'swipe' : 'slide';

    let lastMsg = null;
    for (let i = 0; i < total; i++) {
      prof.msgCounter += 1;
      const body = formatOutgoingText({
        tagText: '',
        topNameEnabled: prof.gcTopNameEnabled,
        topName: prof.gcTopName,
        bottomNameEnabled: prof.gcBottomNameEnabled,
        bottomName: prof.gcBottomName,
        lineText: pool[(prof.msgCounter - 1) % pool.length],
        countEnabled: prof.countEnabled,
        countStyle: prof.countStyle,
        countVal: prof.msgCounter
      });
      const quoteRef = actionMode === 'slide' ? lastMsg : null;
      const sent = await sendLineWithCustomGap(rt, sender, jid, body, [], MIN_CUSTOM_DELAY, quoteRef);
      if (sent) lastMsg = sent;
    }
    saveUserState(rt);
    broadcastUserState(userId);
    emitUserLog(userId, 'success', `[${actionMode.toUpperCase()} +${cleanPhone}] Sent ${total} -> ${jidKey(jid)}`);
  });
});

restoreAllUsersSessions();
server.listen(PORT, () => {
  console.log(`${PANEL_BRAND} public multi-user running on port ${PORT}`);
});
