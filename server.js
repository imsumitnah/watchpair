'use strict';
/*
 * Watchpair server. No packages needed, only Node 18 or newer.
 *  - serves index.html
 *  - keeps the list of groups (the lobby)
 *  - passes WebRTC setup messages, chat and YouTube sync between people in a group
 * Video and voice do not go through this server. They flow directly between browsers.
 * Everything is kept in memory, so groups disappear when the server restarts.
 */
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const PORT = process.env.PORT || 3000;
const INDEX = path.join(__dirname, 'index.html');

const CATEGORIES = ['Movies & shows', 'YouTube', 'Music', 'Gaming', 'Study', 'Sports', 'Just chatting', 'Other'];
const MAX_MEDIA = 8;          // groups up to this size get voice and screen sharing
const MAX_CAPACITY = 50;      // bigger groups are chat and YouTube only
const MAX_ROOMS = 400;
const MAX_ROOMS_PER_IP = Number(process.env.MAX_ROOMS_PER_IP) || 10; // phones on one carrier often share an address
const CHAT_KEEP = 50;
const GRACE_MS = 25000;       // how long a dropped connection may come back
const YT_ID = /^[A-Za-z0-9_-]{11}$/;
const CODE_CHARS = '23456789ABCDEFGHJKMNPQRSTUVWXYZ';

// Optional: set ICE_SERVERS on the host as JSON to add a TURN server, for example
// [{"urls":"turn:example.com:443?transport=tcp","username":"u","credential":"p"}]
let ICE = null;
try { if (process.env.ICE_SERVERS) ICE = JSON.parse(process.env.ICE_SERVERS); } catch { console.error('ICE_SERVERS is not valid JSON, ignoring it'); }

// YouTube search. Create a free key (see README steps) and set it as YOUTUBE_API_KEY on the host.
// Without a key everything else works, and people paste YouTube links instead of searching.
const YT_KEY = process.env.YOUTUBE_API_KEY || '';
const YT_BASE = process.env.YT_API_BASE || 'https://www.googleapis.com/youtube/v3'; // only changed by tests
const YT_TTL = 6 * 60 * 60 * 1000;   // a search is remembered for 6 hours, because the free daily allowance is small
const YT_CACHE_MAX = 500;
const ytCache = new Map();           // search words -> { at, items }

const clients = new Map();    // secret session id -> client
const byUid = new Map();      // public id -> client
const rooms = new Map();      // room code -> room

/* ---------- small helpers ---------- */
const now = () => Date.now();
const clean = (s, max) => String(s == null ? '' : s).replace(/[\u0000-\u001f\u007f]/g, ' ').replace(/\s+/g, ' ').trim().slice(0, max);
const colorOk = (c) => (/^#[0-9a-fA-F]{6}$/.test(String(c)) ? String(c) : '#3b82f6');
const clampTime = (t) => Math.max(0, Math.min(Number(t) || 0, 1e6));
const randomId = (len, chars) => Array.from(crypto.randomBytes(len), (b) => chars[b % chars.length]).join('');
const newUid = () => { let u; do { u = crypto.randomBytes(4).toString('hex'); } while (byUid.has(u)); return u; };
const newRoomId = () => { let id; do { id = randomId(6, CODE_CHARS); } while (rooms.has(id)); return id; };
const ipOf = (req) => String(req.headers['x-forwarded-for'] || req.socket.remoteAddress || '').split(',')[0].trim();

function push(c, obj) {
  if (c && c.res && !c.res.writableEnded) {
    try { c.res.write('data: ' + JSON.stringify(obj) + '\n\n'); } catch { /* connection is closing */ }
  }
}
function toRoom(room, obj, exceptUid) {
  const raw = 'data: ' + JSON.stringify(obj) + '\n\n';
  for (const uid of room.members.keys()) {
    if (uid === exceptUid) continue;
    const c = byUid.get(uid);
    if (c && c.res && !c.res.writableEnded) { try { c.res.write(raw); } catch { /* ignore */ } }
  }
}

/* ---------- views sent to browsers ---------- */
function stageView(room) {
  if (!room.stage) return null;
  const s = { type: room.stage.type, uid: room.stage.uid, name: room.stage.name };
  if (s.type === 'yt' && room.yt) {
    const y = room.yt;
    s.yt = { id: y.id, time: y.playing ? y.time + (now() - y.at) / 1000 : y.time, playing: y.playing };
  }
  return s;
}
function roomState(room) {
  return {
    id: room.id, name: room.name, topic: room.topic, category: room.category, capacity: room.capacity,
    media: room.capacity <= MAX_MEDIA, visibility: room.visibility, host: room.host,
    members: [...room.members.values()], stage: stageView(room), chat: room.chat
  };
}
function lobbyList() {
  const out = [];
  for (const r of rooms.values()) {
    if (r.visibility !== 'public') continue;
    out.push({
      id: r.id, name: r.name, topic: r.topic, category: r.category, capacity: r.capacity,
      media: r.capacity <= MAX_MEDIA, count: r.members.size, host: r.host, stage: r.stage ? r.stage.type : null,
      members: [...r.members.values()].slice(0, 8).map((m) => ({ uid: m.uid, name: m.name, color: m.color }))
    });
  }
  out.sort((a, b) => b.count - a.count || a.name.localeCompare(b.name));
  return out;
}
let lobbyTimer = null;
function lobbyDirty() {
  if (lobbyTimer) return;
  lobbyTimer = setTimeout(() => {
    lobbyTimer = null;
    const raw = 'data: ' + JSON.stringify({ type: 'lobby', rooms: lobbyList() }) + '\n\n';
    for (const c of clients.values()) {
      if (!c.room && c.res && !c.res.writableEnded) { try { c.res.write(raw); } catch { /* ignore */ } }
    }
  }, 250);
}

/* ---------- joining and leaving ---------- */
function joinRoom(c, room) {
  if (c.room) leaveRoom(c);
  const member = { uid: c.uid, name: c.name, color: c.color, mic: false };
  room.members.set(c.uid, member);
  c.room = room.id;
  toRoom(room, { type: 'joined', member }, c.uid);
  lobbyDirty();
}
function leaveRoom(c) {
  const room = rooms.get(c.room);
  c.room = null;
  if (!room || !room.members.delete(c.uid)) return;
  if (room.members.size === 0) { rooms.delete(room.id); lobbyDirty(); return; }
  if (room.host === c.uid) room.host = room.members.keys().next().value;
  toRoom(room, { type: 'left', uid: c.uid, host: room.host });
  if (room.stage && room.stage.uid === c.uid) {
    room.stage = null;
    room.yt = null;
    toRoom(room, { type: 'stage', stage: null });
  }
  lobbyDirty();
}
function removeClient(c) {
  leaveRoom(c);
  clients.delete(c.sid);
  byUid.delete(c.uid);
}
const roomOf = (c) => (c.room ? rooms.get(c.room) : null);


/* ---------- YouTube search ---------- */
function decodeEntities(str) {
  return String(str).replace(/&(#x[0-9a-f]+|#\d+|amp|lt|gt|quot|apos);/gi, (m, e) => {
    const k = e.toLowerCase();
    if (k === 'amp') return '&';
    if (k === 'lt') return '<';
    if (k === 'gt') return '>';
    if (k === 'quot') return '"';
    if (k === 'apos') return "'";
    const n = k[1] === 'x' ? parseInt(k.slice(2), 16) : parseInt(k.slice(1), 10);
    return n > 0 && n < 0x110000 ? String.fromCodePoint(n) : m;
  });
}
function isoSeconds(d) {
  const m = /^P(?:(\d+)D)?T?(?:(\d+)H)?(?:(\d+)M)?(?:(\d+)S)?$/.exec(String(d || ''));
  if (!m) return 0;
  return (+m[1] || 0) * 86400 + (+m[2] || 0) * 3600 + (+m[3] || 0) * 60 + (+m[4] || 0);
}
async function googleGet(endpoint, params) {
  const u = new URL(YT_BASE + '/' + endpoint);
  u.search = new URLSearchParams({ ...params, key: YT_KEY }).toString();
  const ctl = new AbortController();
  const timer = setTimeout(() => ctl.abort(), 7000);
  try {
    const r = await fetch(u, { signal: ctl.signal });
    if (!r.ok) {
      let reason = '';
      try { const j = await r.json(); reason = (j.error && j.error.errors && j.error.errors[0] && j.error.errors[0].reason) || (j.error && j.error.status) || ''; } catch { /* ignore */ }
      const err = new Error('YouTube API ' + r.status + ' ' + reason); // the key is never put in the message
      err.code = /quota|limit/i.test(reason) || r.status === 429 ? 'quota' : 'failed';
      throw err;
    }
    return await r.json();
  } finally { clearTimeout(timer); }
}
async function ytSearch(q) {
  const key = q.toLowerCase();
  const hit = ytCache.get(key);
  if (hit && now() - hit.at < YT_TTL) return hit.items;
  const found = await googleGet('search', { part: 'snippet', type: 'video', videoEmbeddable: 'true', videoSyndicated: 'true', safeSearch: 'moderate', maxResults: '12', q });
  const base = (found.items || [])
    .filter((i) => i && i.id && YT_ID.test(String(i.id.videoId || '')) && i.snippet)
    .map((i) => ({ id: i.id.videoId, title: clean(decodeEntities(i.snippet.title), 120), channel: clean(decodeEntities(i.snippet.channelTitle), 60), dur: 0 }));
  let items = base;
  if (base.length) {
    try { // lengths, and a second check that each video really allows embedding. If this extra step fails the results are still shown.
      const info = await googleGet('videos', { part: 'contentDetails,status', id: base.map((b) => b.id).join(',') });
      const byId = new Map((info.items || []).map((v) => [v.id, v]));
      items = base.filter((b) => { const v = byId.get(b.id); return !(v && v.status && v.status.embeddable === false); })
        .map((b) => { const v = byId.get(b.id); return { ...b, dur: v && v.contentDetails ? isoSeconds(v.contentDetails.duration) : 0 }; });
    } catch { items = base; }
  }
  if (ytCache.size >= YT_CACHE_MAX) ytCache.delete(ytCache.keys().next().value);
  ytCache.set(key, { at: now(), items });
  return items;
}

/* ---------- actions the browser can ask for ---------- */
const handlers = {
  profile(c, m) {
    c.name = clean(m.name, 24) || c.name;
    if (m.color) c.color = colorOk(m.color);
    const room = roomOf(c);
    if (room && room.members.has(c.uid)) {
      const me = room.members.get(c.uid);
      me.name = c.name; me.color = c.color;
      toRoom(room, { type: 'member', member: me }, c.uid);
      if (room.stage && room.stage.uid === c.uid) room.stage.name = c.name;
    }
    lobbyDirty();
    return { ok: true };
  },

  create(c, m) {
    if (rooms.size >= MAX_ROOMS) return { ok: false, error: 'busy' };
    let mine = 0;
    for (const r of rooms.values()) if (r.ip === c.ip) mine++;
    if (mine >= MAX_ROOMS_PER_IP) return { ok: false, error: 'limit' };
    const name = clean(m.name, 40);
    if (!name) return { ok: false, error: 'name' };
    const room = {
      id: newRoomId(), name, topic: clean(m.topic, 60),
      category: CATEGORIES.includes(m.category) ? m.category : 'Other',
      capacity: Math.max(2, Math.min(MAX_CAPACITY, parseInt(m.capacity, 10) || 6)),
      visibility: m.visibility === 'private' ? 'private' : 'public',
      host: c.uid, members: new Map(), stage: null, yt: null, chat: [], ip: c.ip, createdAt: now()
    };
    rooms.set(room.id, room);
    joinRoom(c, room);
    return { ok: true, room: roomState(room) };
  },

  join(c, m) {
    const room = rooms.get(clean(m.room, 6).toUpperCase());
    if (!room) return { ok: false, error: 'notfound' };
    if (room.members.has(c.uid)) return { ok: true, room: roomState(room) };
    if (room.members.size >= room.capacity) return { ok: false, error: 'full' };
    joinRoom(c, room);
    return { ok: true, room: roomState(room) };
  },

  leave(c) {
    leaveRoom(c);
    return { ok: true, rooms: lobbyList() };
  },

  signal(c, m) {
    const room = roomOf(c);
    const to = String(m.to || '');
    if (!room || !room.members.has(to)) return { ok: false };
    push(byUid.get(to), { type: 'signal', from: c.uid, data: m.data });
    return { ok: true };
  },

  chat(c, m) {
    const room = roomOf(c);
    if (!room) return { ok: false };
    const t = now();
    c.chatTimes = (c.chatTimes || []).filter((x) => t - x < 3000);
    if (c.chatTimes.length >= 5) return { ok: false, error: 'slow' };
    c.chatTimes.push(t);
    const text = clean(m.text, 500);
    if (!text) return { ok: true };
    const msg = { type: 'chat', uid: c.uid, name: c.name, text, ts: t };
    room.chat.push(msg);
    if (room.chat.length > CHAT_KEEP) room.chat.shift();
    toRoom(room, msg, c.uid);
    return { ok: true };
  },

  presence(c, m) {
    const room = roomOf(c);
    if (!room) return { ok: false };
    const me = room.members.get(c.uid);
    me.mic = !!m.mic && room.capacity <= MAX_MEDIA;
    toRoom(room, { type: 'member', member: me }, c.uid);
    return { ok: true };
  },

  // Only one thing is on the big screen at a time: a shared screen or a YouTube video.
  stage(c, m) {
    const room = roomOf(c);
    if (!room) return { ok: false };
    const busy = room.stage && room.stage.uid !== c.uid;
    if (m.action === 'screen') {
      if (room.capacity > MAX_MEDIA) return { ok: false, error: 'nomedia' };
      if (busy) return { ok: false, error: 'busy', by: room.stage.name };
      room.stage = { type: 'screen', uid: c.uid, name: c.name };
      room.yt = null;
    } else if (m.action === 'yt') {
      const id = String(m.id || '');
      if (!YT_ID.test(id)) return { ok: false, error: 'badid' };
      if (busy) return { ok: false, error: 'busy', by: room.stage.name };
      room.stage = { type: 'yt', uid: c.uid, name: c.name };
      room.yt = { id, time: clampTime(m.time), playing: true, at: now() };
    } else if (m.action === 'stop') {
      if (!room.stage) return { ok: true, stage: null };
      if (room.stage.uid !== c.uid && room.host !== c.uid) return { ok: false, error: 'denied' };
      room.stage = null;
      room.yt = null;
    } else {
      return { ok: false };
    }
    const view = stageView(room);
    toRoom(room, { type: 'stage', stage: view }, c.uid);
    lobbyDirty();
    return { ok: true, stage: view };
  },


  async ytsearch(c, m) {
    if (!roomOf(c)) return { ok: false };
    if (!YT_KEY) return { ok: false, error: 'nokey' };
    const q = clean(m.q, 80);
    if (q.length < 2) return { ok: false, error: 'q' };
    const t = now();
    c.ytTimes = (c.ytTimes || []).filter((x) => t - x < 60000);
    if (!ytCache.has(q.toLowerCase())) { // searches answered from memory are free, so they are not counted
      if (c.ytTimes.length >= 6) return { ok: false, error: 'slow' };
      c.ytTimes.push(t);
    }
    try { return { ok: true, items: await ytSearch(q) }; }
    catch (e) { console.error('youtube search failed:', e.message); return { ok: false, error: e.code === 'quota' ? 'quota' : 'failed' }; }
  },

  yt(c, m) {
    const room = roomOf(c);
    if (!room || !room.stage || room.stage.type !== 'yt' || !room.yt) return { ok: false };
    const time = clampTime(m.time);
    if (m.a === 'play') room.yt = { id: room.yt.id, time, playing: true, at: now() };
    else if (m.a === 'pause') room.yt = { id: room.yt.id, time, playing: false, at: now() };
    else if (m.a === 'seek') room.yt = { id: room.yt.id, time, playing: room.yt.playing, at: now() };
    else return { ok: false };
    toRoom(room, { type: 'yt', a: m.a, time, from: c.uid }, c.uid);
    return { ok: true };
  }
};

/* ---------- web server ---------- */
function readBody(req, limit) {
  return new Promise((resolve, reject) => {
    const chunks = [];
    let size = 0;
    req.on('data', (d) => {
      size += d.length;
      if (size > limit) { reject(new Error('too big')); req.destroy(); return; }
      chunks.push(d);
    });
    req.on('end', () => {
      try { resolve(JSON.parse(Buffer.concat(chunks).toString('utf8') || '{}')); } catch (e) { reject(e); }
    });
    req.on('error', reject);
  });
}

const baseHeaders = {
  'X-Content-Type-Options': 'nosniff',
  'Referrer-Policy': 'strict-origin-when-cross-origin' // YouTube needs this to allow its player
};

function sendJson(res, code, obj) {
  res.writeHead(code, { ...baseHeaders, 'Content-Type': 'application/json', 'Cache-Control': 'no-store' });
  res.end(JSON.stringify(obj));
}

function openStream(req, res, url) {
  const sid = clean(url.searchParams.get('sid'), 64);
  if (sid.length < 16) { res.writeHead(400); res.end(); return; }
  let c = clients.get(sid);
  if (c) {
    clearTimeout(c.grace);
    if (c.res) { try { c.res.end(); } catch { /* ignore */ } }
  } else {
    c = {
      sid, uid: newUid(), name: clean(url.searchParams.get('name'), 24) || 'Guest',
      color: colorOk(url.searchParams.get('color')), room: null, ip: ipOf(req), chatTimes: [], res: null, grace: null
    };
    clients.set(sid, c);
    byUid.set(c.uid, c);
  }
  c.res = res;
  res.writeHead(200, {
    ...baseHeaders,
    'Content-Type': 'text/event-stream',
    'Cache-Control': 'no-cache, no-transform',
    Connection: 'keep-alive',
    'X-Accel-Buffering': 'no'
  });
  res.write(':' + ' '.repeat(2048) + '\n'); // padding so proxies that buffer small responses let the stream through
  res.write('retry: 2000\n\n');
  const room = roomOf(c);
  push(c, {
    type: 'welcome', uid: c.uid, ice: ICE, ytSearch: !!YT_KEY, rooms: lobbyList(), cats: CATEGORIES, maxMedia: MAX_MEDIA, maxCap: MAX_CAPACITY,
    room: room ? roomState(room) : null
  });
  req.on('close', () => {
    if (c.res === res) {
      c.res = null;
      c.grace = setTimeout(() => removeClient(c), GRACE_MS);
    }
  });
}

const server = http.createServer(async (req, res) => {
  let url;
  try { url = new URL(req.url, 'http://localhost'); } catch { res.writeHead(400); res.end(); return; }

  if (req.method === 'GET' && (url.pathname === '/' || url.pathname === '/index.html')) {
    fs.readFile(INDEX, (err, data) => {
      if (err) { res.writeHead(500); res.end('index.html is missing next to server.js'); return; }
      res.writeHead(200, { ...baseHeaders, 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-cache' });
      res.end(data);
    });
    return;
  }
  if (req.method === 'GET' && url.pathname === '/healthz') {
    res.writeHead(200, { 'Content-Type': 'text/plain' });
    res.end('ok');
    return;
  }
  if (req.method === 'GET' && url.pathname === '/events') { openStream(req, res, url); return; }

  if (req.method === 'POST' && url.pathname === '/api') {
    try {
      const body = await readBody(req, 65536);
      const c = clients.get(String(body.sid || ''));
      if (!c) { sendJson(res, 401, { ok: false, error: 'session' }); return; }
      if (!Object.prototype.hasOwnProperty.call(handlers, body.type)) { sendJson(res, 400, { ok: false, error: 'type' }); return; }
      sendJson(res, 200, (await handlers[body.type](c, body)) || { ok: true });
    } catch (e) {
      sendJson(res, 400, { ok: false, error: 'bad request' });
    }
    return;
  }

  res.writeHead(404, { 'Content-Type': 'text/plain' });
  res.end('Not found');
});

// Keeps connections open through proxies.
setInterval(() => {
  for (const c of clients.values()) {
    if (c.res && !c.res.writableEnded) { try { c.res.write(': ping\n\n'); } catch { /* ignore */ } }
  }
}, 15000).unref();

process.on('uncaughtException', (e) => console.error('uncaught:', e));

if (require.main === module) {
  server.listen(PORT, () => console.log('Watchpair is running on port ' + PORT));
}
module.exports = { server };
