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
const TRACKS_DIR = path.join(ASSETS_DIR, 'tracks');

const DATA_DIR = path.join(__dirname, process.env.DATA_DIR || 'data');
const USERS_FILE = path.join(DATA_DIR, 'users.json');
const STATES_DIR = path.join(DATA_DIR, 'states');
const SESSION_ROOT = path.join(__dirname, process.env.SESSION_DIR || 'auth');

const MIN_CUSTOM_DELAY = Number(process.env.MIN_CUSTOM_DELAY || 1000);
const MAX_ACCOUNTS_PER_USER = Number(process.env.MAX_ACCOUNTS_PER_USER || 5);
const MAX_LINES_PER_USER = Number(process.env.MAX_LINES_PER_USER || 5000);

fs.mkdirSync(TRACKS_DIR, { recursive: true });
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

app.use(express.json({ limit: '2mb' }));

// Static assets & tracks (JSON 404 instead of HTML on missing media)
app.use('/assets', express.static(ASSETS_DIR, { fallthrough: false }));
app.use(express.static(PUBLIC_DIR));

app.use('/assets', (err, req, res, next) => {
  if (err && err.status === 404) {
    return res.status(404).json({ ok: false, error: 'Asset not found', path: req.originalUrl });
  }
  return next(err);
});

const CURATED_TRACK_META = [
  { id: 'papaoutai', title: 'Papaoutai — Stromae', file: 'papaoutai.mp3' },
  { id: 'happy-nation', title: 'Happy Nation', file: 'happy-nation.mp3' },
  { id: 'lay-all-your-love', title: 'Lay All Your Love On Me', file: 'lay-all-your-love.mp3' },
  { id: 'derniere-danse', title: 'Dernière Danse — Indila', file: 'derniere-danse.mp3' },
  { id: 'morning-light', title: 'Morning Light — Forza Horizon', file: 'morning-light.mp3' }
];

app.get('/api/tracks', (req, res) => {
  try {
    const diskFiles = new Set(
      fs
        .readdirSync(TRACKS_DIR)
        .filter((f) => /\.(mp3|ogg|wav|m4a)$/i.test(f))
    );

    const tracks = CURATED_TRACK_META.map((t) => ({
      ...t,
      available: diskFiles.has(t.file),
      url: `/assets/tracks/${encodeURIComponent(t.file)}`
    }));

    for (const file of [...diskFiles].sort((a, b) => a.localeCompare(b))) {
      if (!tracks.some((t) => t.file === file)) {
        tracks.push({
          id: file.replace(/\.[^.]+$/, ''),
          title: file.replace(/\.[^.]+$/, '').replace(/[-_]+/g, ' '),
          file,
          available: true,
          url: `/assets/tracks/${encodeURIComponent(file)}`
        });
      }
    }

    return res.json({ ok: true, tracks });
  } catch (err) {
    return res.status(500).json({ ok: false, error: err.message });
  }
});

// Simple IP rate limiter for public auth & unlock endpoints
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
  const cleanLine = String(lineText || '').trim();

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

function getUserRuntime(userId) {
  const key = safeUserKey(userId);
  if (userRuntimes.has(key)) return userRuntimes.get(key);

  const persisted = loadPersistedUserState(key);
  const rt = {
    userId: key,
    lines: Array.isArray(persisted?.lines) ? persisted.lines.slice(0, MAX_LINES_PER_USER) : [],
    pairedNumbers: Array.isArray(persisted?.pairedNumbers)
      ? persisted.pairedNumbers.map(normalizeNum).filter(Boolean).slice(0, MAX_ACCOUNTS_PER_USER)
      : [],
    groups: Array.isArray(persisted?.groups) ? persisted.groups : [],
    msgCounter: Number(persisted?.msgCounter || 0),
    countEnabled: Boolean(persisted?.countEnabled ?? true),
    countStyle: String(persisted?.countStyle || '(count)'),
    gcTopName: String(persisted?.gcTopName || '').trim(),
    gcBottomName: String(persisted?.gcBottomName || '').trim(),
    gcTopNameEnabled: Boolean(persisted?.gcTopNameEnabled),
    gcBottomNameEnabled: Boolean(persisted?.gcBottomNameEnabled),
    gcDelayMs: parseCustomDelayMs(persisted?.gcDelayMs, 5000),
    dmTopName: String(persisted?.dmTopName || '').trim(),
    dmBottomName: String(persisted?.dmBottomName || '').trim(),
    dmTopNameEnabled: Boolean(persisted?.dmTopNameEnabled),
    dmBottomNameEnabled: Boolean(persisted?.dmBottomNameEnabled),
    dmDelayMs: parseCustomDelayMs(persisted?.dmDelayMs, 5000),
    sessions: new Map(),
    gcJob: persisted?.gcJob?.active
      ? {
          active: true,
          senderPhone: normalizeNum(persisted.gcJob.senderPhone || ''),
          groupJid: persisted.gcJob.groupJid || null,
          tagNumbers: Array.isArray(persisted.gcJob.tagNumbers) ? persisted.gcJob.tagNumbers : [],
          topName: String(persisted.gcJob.topName || '').trim(),
          bottomName: String(persisted.gcJob.bottomName || '').trim(),
          topNameEnabled: Boolean(persisted.gcJob.topNameEnabled),
          bottomNameEnabled: Boolean(persisted.gcJob.bottomNameEnabled),
          delayMs: parseCustomDelayMs(persisted.gcJob.delayMs, 5000),
          lineIndex: Number(persisted.gcJob.lineIndex || 0),
          timer: null,
          busy: false
        }
      : null,
    dmJob: persisted?.dmJob?.active
      ? {
          active: true,
          senderPhone: normalizeNum(persisted.dmJob.senderPhone || ''),
          dmJids: Array.isArray(persisted.dmJob.dmJids) ? persisted.dmJob.dmJids : [],
          topName: String(persisted.dmJob.topName || '').trim(),
          bottomName: String(persisted.dmJob.bottomName || '').trim(),
          topNameEnabled: Boolean(persisted.dmJob.topNameEnabled),
          bottomNameEnabled: Boolean(persisted.dmJob.bottomNameEnabled),
          delayMs: parseCustomDelayMs(persisted.dmJob.delayMs, 5000),
          lineIndex: Number(persisted.dmJob.lineIndex || 0),
          targetIndex: Number(persisted.dmJob.targetIndex || 0),
          timer: null,
          busy: false
        }
      : null
  };
  userRuntimes.set(key, rt);
  return rt;
}

function saveUserState(rt) {
  try {
    const payload = {
      lines: rt.lines,
      pairedNumbers: rt.pairedNumbers,
      groups: rt.groups,
      msgCounter: rt.msgCounter,
      countEnabled: rt.countEnabled,
      countStyle: rt.countStyle,
      gcTopName: rt.gcTopName,
      gcBottomName: rt.gcBottomName,
      gcTopNameEnabled: rt.gcTopNameEnabled,
      gcBottomNameEnabled: rt.gcBottomNameEnabled,
      gcDelayMs: rt.gcDelayMs,
      dmTopName: rt.dmTopName,
      dmBottomName: rt.dmBottomName,
      dmTopNameEnabled: rt.dmTopNameEnabled,
      dmBottomNameEnabled: rt.dmBottomNameEnabled,
      dmDelayMs: rt.dmDelayMs,
      gcJob: rt.gcJob
        ? {
            active: rt.gcJob.active,
            senderPhone: rt.gcJob.senderPhone || '',
            groupJid: rt.gcJob.groupJid,
            tagNumbers: rt.gcJob.tagNumbers,
            topName: rt.gcJob.topName || '',
            bottomName: rt.gcJob.bottomName || '',
            topNameEnabled: Boolean(rt.gcJob.topNameEnabled),
            bottomNameEnabled: Boolean(rt.gcJob.bottomNameEnabled),
            delayMs: rt.gcJob.delayMs,
            lineIndex: rt.gcJob.lineIndex
          }
        : null,
      dmJob: rt.dmJob
        ? {
            active: rt.dmJob.active,
            senderPhone: rt.dmJob.senderPhone || '',
            dmJids: rt.dmJob.dmJids,
            topName: rt.dmJob.topName || '',
            bottomName: rt.dmJob.bottomName || '',
            topNameEnabled: Boolean(rt.dmJob.topNameEnabled),
            bottomNameEnabled: Boolean(rt.dmJob.bottomNameEnabled),
            delayMs: rt.dmJob.delayMs,
            lineIndex: rt.dmJob.lineIndex,
            targetIndex: rt.dmJob.targetIndex
          }
        : null
    };
    writeJsonSafe(userStateFile(rt.userId), payload);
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

function getActiveSock(rt, preferredPhone = null) {
  if (preferredPhone) {
    const entry = rt.sessions.get(normalizeNum(preferredPhone));
    if (entry && entry.status === 'Online' && entry.sock) return entry;
  }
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
    const isOnline = entry?.status === 'Online';
    return {
      phone,
      status: isOnline ? 'Online' : 'Offline',
      connectedNumber: entry?.connectedNumber || phone
    };
  });

  const onlineAccounts = accounts.filter((a) => a.status === 'Online');
  const onlineCount = onlineAccounts.length;
  const offlineCount = Math.max(0, accounts.length - onlineCount);

  io.to(`user:${rt.userId}`).emit('status_update', {
    brand: PANEL_BRAND,
    status: onlineCount > 0 ? 'Online' : 'Offline',
    connectedNumber: onlineAccounts[0]?.connectedNumber || 'Not Connected',
    accounts,
    pairedNumbers: rt.pairedNumbers,
    onlineCount,
    offlineCount,
    lineCount: rt.lines.length,
    msgCounter: rt.msgCounter,
    countEnabled: rt.countEnabled,
    countStyle: rt.countStyle,
    gcRunning: Boolean(rt.gcJob?.active),
    gcSelectedJid: rt.gcJob?.groupJid || '',
    dmRunning: Boolean(rt.dmJob?.active),
    dmTargetCount: rt.dmJob?.dmJids?.length || 0,
    gcDelayMs: rt.gcJob?.delayMs || rt.gcDelayMs || 5000,
    dmDelayMs: rt.dmJob?.delayMs || rt.dmDelayMs || 5000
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

function runGcInterval(rt) {
  if (!rt.gcJob?.active) return;
  if (rt.gcJob.timer) clearInterval(rt.gcJob.timer);

  rt.gcJob.timer = setInterval(async () => {
    if (!rt.gcJob?.active || rt.gcJob.busy) return;
    const sender = getActiveSock(rt, rt.gcJob.senderPhone);
    if (!sender || !rt.lines.length || !rt.gcJob.groupJid) return;

    rt.gcJob.busy = true;
    try {
      const line = rt.lines[rt.gcJob.lineIndex % rt.lines.length];
      const currentLineNum = (rt.gcJob.lineIndex % rt.lines.length) + 1;
      rt.gcJob.lineIndex = (rt.gcJob.lineIndex + 1) % rt.lines.length;
      rt.msgCounter += 1;
      saveUserState(rt);

      const { tagText, mentions, details } = await buildGroupMentions(
        rt,
        rt.gcJob.groupJid,
        rt.gcJob.tagNumbers,
        sender.sock
      );
      const finalMsg = formatOutgoingText({
        tagText,
        topNameEnabled: rt.gcJob.topNameEnabled,
        topName: rt.gcJob.topName,
        bottomNameEnabled: rt.gcJob.bottomNameEnabled,
        bottomName: rt.gcJob.bottomName,
        lineText: line,
        countEnabled: rt.countEnabled,
        countStyle: rt.countStyle,
        countVal: rt.msgCounter
      });

      const sent = await sendLineWithCustomGap(rt, sender, rt.gcJob.groupJid, finalMsg, mentions, rt.gcJob.delayMs);
      if (sent) {
        broadcastUserState(rt.userId);
        emitUserLog(rt.userId, 'success', `[GC #${rt.msgCounter} +${sender.phone}] Line #${currentLineNum}${details.length ? ` | ${details.join(', ')}` : ''}`);
      }
    } finally {
      rt.gcJob.busy = false;
    }
  }, rt.gcJob.delayMs);
}

function runDmInterval(rt) {
  if (!rt.dmJob?.active) return;
  if (rt.dmJob.timer) clearInterval(rt.dmJob.timer);

  rt.dmJob.timer = setInterval(async () => {
    if (!rt.dmJob?.active || rt.dmJob.busy) return;
    const sender = getActiveSock(rt, rt.dmJob.senderPhone);
    if (!sender || !rt.lines.length || !rt.dmJob.dmJids.length) return;

    rt.dmJob.busy = true;
    try {
      const targetJid = rt.dmJob.dmJids[rt.dmJob.targetIndex % rt.dmJob.dmJids.length];
      rt.dmJob.targetIndex = (rt.dmJob.targetIndex + 1) % rt.dmJob.dmJids.length;
      const line = rt.lines[rt.dmJob.lineIndex % rt.lines.length];
      const currentLineNum = (rt.dmJob.lineIndex % rt.lines.length) + 1;
      rt.dmJob.lineIndex = (rt.dmJob.lineIndex + 1) % rt.lines.length;
      rt.msgCounter += 1;
      saveUserState(rt);

      const finalMsg = formatOutgoingText({
        tagText: '',
        topNameEnabled: rt.dmJob.topNameEnabled,
        topName: rt.dmJob.topName,
        bottomNameEnabled: rt.dmJob.bottomNameEnabled,
        bottomName: rt.dmJob.bottomName,
        lineText: line,
        countEnabled: rt.countEnabled,
        countStyle: rt.countStyle,
        countVal: rt.msgCounter
      });

      const sent = await sendLineWithCustomGap(rt, sender, targetJid, finalMsg, [], rt.dmJob.delayMs);
      if (sent) {
        broadcastUserState(rt.userId);
        emitUserLog(rt.userId, 'success', `[DM #${rt.msgCounter} +${sender.phone}] Line #${currentLineNum} -> ${jidKey(targetJid)}`);
      }
    } finally {
      rt.dmJob.busy = false;
    }
  }, rt.dmJob.delayMs);
}

async function connectWhatsAppForUser(rt, phone, requestPair = false) {
  const clean = normalizeNum(phone);
  if (!clean || clean.length < 10) return;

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
        if (rt.gcJob?.active) runGcInterval(rt);
        if (rt.dmJob?.active) runDmInterval(rt);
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

  socket.on('refresh_groups', async ({ senderPhone } = {}) => {
    const sender = getActiveSock(rt, senderPhone);
    if (!sender) return emitUserLog(userId, 'error', '[GC SYNC] No online WhatsApp account.');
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
    const entry = rt.sessions.get(target);
    if (entry?.sock) { try { await entry.sock.logout(); } catch {} }
    const authPath = path.join(userAuthDir(userId), target);
    if (fs.existsSync(authPath)) fs.rmSync(authPath, { recursive: true, force: true });
    rt.sessions.delete(target);
    rt.pairedNumbers = rt.pairedNumbers.filter((n) => n !== target);
    if (![...rt.sessions.values()].some((s) => s.status === 'Online')) {
      if (rt.gcJob?.timer) clearInterval(rt.gcJob.timer);
      if (rt.dmJob?.timer) clearInterval(rt.dmJob.timer);
      rt.gcJob = null;
      rt.dmJob = null;
    }
    saveUserState(rt);
    broadcastUserState(userId);
  });

  socket.on('upload_lines', ({ lines }) => {
    if (!Array.isArray(lines) || !lines.length) return emitUserLog(userId, 'error', '[ERROR] File is empty.');
    rt.lines = lines.map((l) => String(l).trim()).filter(Boolean).slice(0, MAX_LINES_PER_USER);
    saveUserState(rt);
    broadcastUserState(userId);
    emitUserLog(userId, 'success', `[LINES] ${rt.lines.length} lines loaded.`);
  });

  socket.on('update_count_config', ({ enabled, style, reset }) => {
    if (typeof enabled === 'boolean') rt.countEnabled = enabled;
    if (typeof style === 'string' && style.trim()) rt.countStyle = style.trim();
    if (reset) rt.msgCounter = 0;
    saveUserState(rt);
    broadcastUserState(userId);
  });

  socket.on('update_gc_names', ({ topNameEnabled, topName, bottomNameEnabled, bottomName, targetName }) => {
    if (typeof topNameEnabled === 'boolean') rt.gcTopNameEnabled = topNameEnabled;
    if (typeof bottomNameEnabled === 'boolean') rt.gcBottomNameEnabled = bottomNameEnabled;
    if (typeof topName === 'string') rt.gcTopName = topName.trim();
    if (typeof bottomName === 'string') rt.gcBottomName = bottomName.trim();
    if (!rt.gcTopName && typeof targetName === 'string') rt.gcTopName = targetName.trim();
    if (rt.gcJob?.active) {
      rt.gcJob.topNameEnabled = rt.gcTopNameEnabled;
      rt.gcJob.bottomNameEnabled = rt.gcBottomNameEnabled;
      rt.gcJob.topName = rt.gcTopName;
      rt.gcJob.bottomName = rt.gcBottomName;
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
    if (Array.isArray(lines) && lines.length) {
      rt.lines = lines.map((l) => String(l).trim()).filter(Boolean).slice(0, MAX_LINES_PER_USER);
    }
    if (!rt.lines.length) return emitUserLog(userId, 'error', '[ERROR] Upload .txt lines first.');
    const sender = getActiveSock(rt, senderPhone);
    if (!sender) return emitUserLog(userId, 'error', '[ERROR] Pair WhatsApp first.');

    const selectedJid = String(groupJid || gcTarget || '').trim();
    if (!selectedJid.endsWith('@g.us')) {
      return emitUserLog(userId, 'error', '[ERROR] Select a fetched GC from the list.');
    }

    const cleanTags = isPremium()
      ? (Array.isArray(tagNumbers) ? tagNumbers : parseQuoteList(tagNumbers)).map(normalizeNum).filter((n) => n.length >= 7)
      : [];
    const customMs = parseCustomDelayMs(delayMs, 5000);

    if (rt.gcJob?.timer) clearInterval(rt.gcJob.timer);
    rt.gcJob = {
      active: true,
      senderPhone: sender.phone,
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
    rt.gcTopName = rt.gcJob.topName;
    rt.gcBottomName = rt.gcJob.bottomName;
    rt.gcTopNameEnabled = rt.gcJob.topNameEnabled;
    rt.gcBottomNameEnabled = rt.gcJob.bottomNameEnabled;
    rt.gcDelayMs = customMs;
    saveUserState(rt);
    broadcastUserState(userId);
    runGcInterval(rt);
    emitUserLog(userId, 'success', `[GC START +${sender.phone}] ${selectedJid} | Delay: ${customMs}ms`);
  });

  socket.on('update_gc_delay', ({ delayMs }) => {
    const customMs = parseCustomDelayMs(delayMs, 5000);
    rt.gcDelayMs = customMs;
    if (rt.gcJob?.active) { rt.gcJob.delayMs = customMs; runGcInterval(rt); }
    saveUserState(rt);
    broadcastUserState(userId);
  });

  socket.on('stop_gc_loop', () => {
    if (rt.gcJob?.timer) clearInterval(rt.gcJob.timer);
    rt.gcJob = null;
    saveUserState(rt);
    broadcastUserState(userId);
  });

  socket.on('update_dm_target_name', ({ topNameEnabled, targetName }) => {
    if (typeof topNameEnabled === 'boolean') rt.dmTopNameEnabled = topNameEnabled;
    if (typeof targetName === 'string') rt.dmTopName = targetName.trim();
    if (rt.dmJob?.active) {
      rt.dmJob.topNameEnabled = rt.dmTopNameEnabled;
      rt.dmJob.topName = rt.dmTopName;
    }
    saveUserState(rt);
  });

  socket.on('update_dm_delay', ({ delayMs }) => {
    const customMs = parseCustomDelayMs(delayMs, 5000);
    rt.dmDelayMs = customMs;
    if (rt.dmJob?.active) { rt.dmJob.delayMs = customMs; runDmInterval(rt); }
    saveUserState(rt);
  });

  socket.on('start_dm_loop', ({ senderPhone, dmNumbers, topNameEnabled, targetName, delayMs, lines }) => {
    if (!isPremium()) return emitUserLog(userId, 'error', '[PREMIUM] Direct Feed requires PREMIUM.');
    if (Array.isArray(lines) && lines.length) {
      rt.lines = lines.map((l) => String(l).trim()).filter(Boolean).slice(0, MAX_LINES_PER_USER);
    }
    if (!rt.lines.length) return emitUserLog(userId, 'error', '[ERROR] Upload .txt file first.');
    const sender = getActiveSock(rt, senderPhone);
    if (!sender) return emitUserLog(userId, 'error', '[ERROR] Pair WhatsApp first.');

    const cleanNumbers = (Array.isArray(dmNumbers) ? dmNumbers : parseQuoteList(dmNumbers))
      .map(normalizeNum)
      .filter((n) => n.length >= 7);
    if (!cleanNumbers.length) return emitUserLog(userId, 'error', '[ERROR] Enter number.');

    const customMs = parseCustomDelayMs(delayMs, 5000);
    if (rt.dmJob?.timer) clearInterval(rt.dmJob.timer);
    rt.dmJob = {
      active: true,
      senderPhone: sender.phone,
      dmJids: cleanNumbers.map((n) => `${n}@s.whatsapp.net`),
      topName: typeof targetName === 'string' ? targetName.trim() : rt.dmTopName,
      bottomName: rt.dmBottomName,
      topNameEnabled: typeof topNameEnabled === 'boolean' ? topNameEnabled : rt.dmTopNameEnabled,
      bottomNameEnabled: rt.dmBottomNameEnabled,
      delayMs: customMs,
      lineIndex: 0,
      targetIndex: 0,
      timer: null,
      busy: false
    };
    rt.dmDelayMs = customMs;
    saveUserState(rt);
    broadcastUserState(userId);
    runDmInterval(rt);
  });

  socket.on('stop_dm_loop', () => {
    if (!isPremium()) return;
    if (rt.dmJob?.timer) clearInterval(rt.dmJob.timer);
    rt.dmJob = null;
    saveUserState(rt);
    broadcastUserState(userId);
  });

  // Separate Slide (quoted/reply) vs Swipe (fast sequential)
  socket.on('send_slide_swipe', async ({ senderPhone, targetJid, mode = 'slide', count = 1, text = '', lines = [] }) => {
    if (!isPremium()) return emitUserLog(userId, 'error', '[PREMIUM] Slide/Swipe requires PREMIUM.');
    const sender = getActiveSock(rt, senderPhone);
    const cleanTarget = String(targetJid || '').trim();
    if (!sender || !cleanTarget) return emitUserLog(userId, 'error', '[SLIDE/SWIPE] Connect WhatsApp & select target.');
    const jid = cleanTarget.includes('@') ? cleanTarget : `${normalizeNum(cleanTarget)}@s.whatsapp.net`;

    if (Array.isArray(lines) && lines.length) {
      rt.lines = lines.map((l) => String(l).trim()).filter(Boolean).slice(0, MAX_LINES_PER_USER);
    }
    const pool = rt.lines.length ? rt.lines : [String(text || '').trim() || 'Slide'];
    const total = Math.min(10, Math.max(1, Number(count) || 1));
    const actionMode = mode === 'swipe' ? 'swipe' : 'slide';

    let lastMsg = null;
    for (let i = 0; i < total; i++) {
      rt.msgCounter += 1;
      const body = formatOutgoingText({
        tagText: '',
        topNameEnabled: rt.gcTopNameEnabled,
        topName: rt.gcTopName,
        bottomNameEnabled: rt.gcBottomNameEnabled,
        bottomName: rt.gcBottomName,
        lineText: pool[(rt.msgCounter - 1) % pool.length],
        countEnabled: rt.countEnabled,
        countStyle: rt.countStyle,
        countVal: rt.msgCounter
      });
      const quoteRef = actionMode === 'slide' ? lastMsg : null;
      const sent = await sendLineWithCustomGap(rt, sender, jid, body, [], MIN_CUSTOM_DELAY, quoteRef);
      if (sent) lastMsg = sent;
    }
    saveUserState(rt);
    broadcastUserState(userId);
    emitUserLog(userId, 'success', `[${actionMode.toUpperCase()}] Sent ${total} -> ${jidKey(jid)}`);
  });
});

restoreAllUsersSessions();
server.listen(PORT, () => {
  const existingTracks = fs.readdirSync(TRACKS_DIR).filter((f) => /\.(mp3|ogg|wav|m4a)$/i.test(f));
  console.log(`${PANEL_BRAND} public multi-user running on port ${PORT} | Tracks: ${existingTracks.length ? existingTracks.join(', ') : 'NONE'}`);
});
