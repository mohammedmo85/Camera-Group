// خادم الاعتماد المركزي على Cloudflare Workers + Durable Objects (تخزين SQLite).
// الصفحة تبقى على GitHub Pages، وهذا الخادم هو الـ API فقط. يتحقق فعلياً من بصمة الجهاز (WebAuthn) ومن الرمز الشخصي.
import { DurableObject } from 'cloudflare:workers';

const MAXTRY = 3, LOCKMIN = 5, TTL = 300, ADMIN_MAX = 10;
const enc = new TextEncoder(), dec = new TextDecoder();

// ---------- أدوات ----------
const b64u = b => { let s = ''; for (const c of new Uint8Array(b)) s += String.fromCharCode(c); return btoa(s).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, ''); };
const unb = s => { s = String(s || '').replace(/-/g, '+').replace(/_/g, '/'); while (s.length % 4) s += '='; const r = atob(s); const u = new Uint8Array(r.length); for (let i = 0; i < r.length; i++) u[i] = r.charCodeAt(i); return u; };
const cat = (...a) => { const o = new Uint8Array(a.reduce((n, x) => n + x.length, 0)); let p = 0; for (const x of a) { o.set(x, p); p += x.length; } return o; };
const sha = async b => new Uint8Array(await crypto.subtle.digest('SHA-256', typeof b === 'string' ? enc.encode(b) : b));
const eq = (a, b) => { if (a.length !== b.length) return false; let d = 0; for (let i = 0; i < a.length; i++) d |= a[i] ^ b[i]; return d === 0; };
const hex2 = h => Uint8Array.from(h.match(/../g).map(x => parseInt(x, 16)));
const latin = t => String(t || '').replace(/[٠-٩]/g, c => String.fromCharCode(c.charCodeAt(0) - 1632)).trim();
const pinOk = p => /^\d{4,8}$/.test(String(p || ''));
const okKey = k => /^[A-Za-z0-9_]{1,40}$/.test(String(k || ''));
const okRep = r => typeof r === 'string' && r.length > 0 && r.length <= 80;

// الرمز 4-8 أرقام: الحماية الفعلية هي القفل بعد 3 محاولات، لذلك تكفي تكرارات معتدلة (وتبقى ضمن حدود وقت المعالجة)
async function pbkdf2(secret, salt) {
  const k = await crypto.subtle.importKey('raw', enc.encode(String(secret)), 'PBKDF2', false, ['deriveBits']);
  return new Uint8Array(await crypto.subtle.deriveBits({ name: 'PBKDF2', hash: 'SHA-256', salt, iterations: 20000 }, k, 256));
}

// ---------- CBOR مصغّر ----------
function cbor(buf, o = 0) {
  const dv = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  const ib = buf[o++], mt = ib >> 5, ai = ib & 31; let n = ai;
  if (ai === 24) n = buf[o++]; else if (ai === 25) { n = dv.getUint16(o); o += 2; } else if (ai === 26) { n = dv.getUint32(o); o += 4; } else if (ai > 26) throw new Error('cbor');
  if (mt === 0) return [n, o];
  if (mt === 1) return [-1 - n, o];
  if (mt === 2) return [buf.subarray(o, o + n), o + n];
  if (mt === 3) return [dec.decode(buf.subarray(o, o + n)), o + n];
  if (mt === 4) { const a = []; for (let i = 0; i < n; i++) { const [v, p] = cbor(buf, o); a.push(v); o = p; } return [a, o]; }
  if (mt === 5) { const m = new Map(); for (let i = 0; i < n; i++) { const [k, p] = cbor(buf, o); const [v, q] = cbor(buf, p); m.set(k, v); o = q; } return [m, o]; }
  if (mt === 7) return [ai === 20 ? false : ai === 21 ? true : null, o];
  throw new Error('cbor');
}
const u32 = (b, o) => new DataView(b.buffer, b.byteOffset, b.byteLength).getUint32(o);
const u16 = (b, o) => new DataView(b.buffer, b.byteOffset, b.byteLength).getUint16(o);

function coseToKey(m) {
  const kty = m.get(1), alg = m.get(3);
  if (kty === 2 && alg === -7) return { alg, jwk: { kty: 'EC', crv: 'P-256', x: b64u(m.get(-2)), y: b64u(m.get(-3)) } };
  if (kty === 3 && alg === -257) return { alg, jwk: { kty: 'RSA', n: b64u(m.get(-1)), e: b64u(m.get(-2)), alg: 'RS256', ext: true } };
  throw new Error('خوارزمية غير مدعومة');
}
function derToRaw(der) {   // توقيع ES256 من DER إلى r||s
  const rd = p => { const len = der[p + 1]; let v = der.subarray(p + 2, p + 2 + len); while (v.length > 32 && v[0] === 0) v = v.subarray(1); const out = new Uint8Array(32); out.set(v, 32 - v.length); return [out, p + 2 + len]; };
  const [r, p] = rd(2), [s] = rd(p); return cat(r, s);
}
async function verifySig(u, data, sig) {
  if (u.alg === -7) {
    const k = await crypto.subtle.importKey('jwk', u.jwk, { name: 'ECDSA', namedCurve: 'P-256' }, false, ['verify']);
    return crypto.subtle.verify({ name: 'ECDSA', hash: 'SHA-256' }, k, derToRaw(sig), data);
  }
  const k = await crypto.subtle.importKey('jwk', u.jwk, { name: 'RSASSA-PKCS1-v1_5', hash: 'SHA-256' }, false, ['verify']);
  return crypto.subtle.verify('RSASSA-PKCS1-v1_5', k, sig, data);
}
function checkClient(cdB64, type, challenge, origin) {
  const cd = JSON.parse(dec.decode(unb(cdB64)));
  if (cd.type !== type) throw new Error('نوع الطلب غير صحيح');
  if (cd.challenge !== challenge) throw new Error('التحدّي غير مطابق');
  if (cd.origin !== origin) throw new Error('مصدر الصفحة غير مطابق');
}
function nowTZ(tz) {
  const p = Object.fromEntries(new Intl.DateTimeFormat('en-GB', { timeZone: tz, year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', hour12: false }).formatToParts(new Date()).map(x => [x.type, x.value]));
  return { date: p.year + '/' + p.month + '/' + p.day, time: (p.hour === '24' ? '00' : p.hour) + ':' + p.minute };
}

// ---------- التخزين: كائن واحد دائم (Durable Object) بقاعدة SQLite. كل عملية تخزين متزامنة فهي ذرّية ----------
export class Store extends DurableObject {
  constructor(ctx, env) {
    super(ctx, env);
    this.sql = ctx.storage.sql;
    this.sql.exec('CREATE TABLE IF NOT EXISTS kv (k TEXT PRIMARY KEY, v TEXT NOT NULL, exp INTEGER)');
  }
  get(k) { const r = this.sql.exec('SELECT v, exp FROM kv WHERE k = ?', k).toArray()[0]; if (!r || (r.exp && r.exp < Date.now())) return null; return JSON.parse(r.v); }
  put(k, v, ttl) {
    const now = Date.now();
    if (ttl) this.sql.exec('DELETE FROM kv WHERE exp IS NOT NULL AND exp < ?', now);   // تنظيف المنتهي
    this.sql.exec('INSERT OR REPLACE INTO kv (k, v, exp) VALUES (?, ?, ?)', k, JSON.stringify(v), ttl ? now + ttl * 1000 : null);
  }
  del(k) { this.sql.exec('DELETE FROM kv WHERE k = ?', k); }
  take(k) { const v = this.get(k); this.del(k); return v; }   // قراءة وحذف ذرّياً: التحدّي يُستعمل مرة واحدة
  list(prefix) { return this.sql.exec('SELECT v FROM kv WHERE k >= ? AND k < ?', prefix, prefix + '￿').toArray().map(r => JSON.parse(r.v)); }
  delApprovalsOf(key) { this.sql.exec("DELETE FROM kv WHERE k >= 'appr:' AND k < 'appr;' AND substr(k, -(length(?) + 1)) = '#' || ?", key, key); }
  // حجز محاولة قبل التحقق (ذرّي): المحاولات المتوازية لا تتجاوز حد القفل
  reserve(k, max, lockMs) {
    const now = Date.now(); let l = this.get(k) || { n: 0, until: 0 };
    if (l.until > now) return { ok: false, left: Math.ceil((l.until - now) / 60000) };
    l = { n: (l.n || 0) + 1, until: 0 };
    if (l.n > max) { this.put(k, { n: 0, until: now + lockMs }, 3600); return { ok: false, left: Math.ceil(lockMs / 60000) }; }
    this.put(k, l, 3600); return { ok: true, n: l.n };
  }
  lockNow(k, lockMs) { this.put(k, { n: 0, until: Date.now() + lockMs }, 3600); }
  release(k) { this.del(k); }
  lockLeft(k) { const l = this.get(k), now = Date.now(); return (l && l.until > now) ? Math.ceil((l.until - now) / 60000) : 0; }
  // تشفير الرمز يجري داخل الكائن الدائم (حدود وقت معالجة أوسع من الخادم الأمامي)
  async hashSecret(secret) { const salt = crypto.getRandomValues(new Uint8Array(16)); return { salt: b64u(salt), hash: b64u(await pbkdf2(secret, salt)) }; }
  async sameSecret(secret, rec) { return eq(await pbkdf2(secret, unb(rec.salt)), unb(rec.hash)); }
}

// ---------- الرمز الشخصي والقفل ----------
async function checkPin(S, key, u, pin) {   // يعيد null عند النجاح أو رسالة الخطأ
  if (!pinOk(pin)) return 'أدخل الرمز الشخصي (4 إلى 8 أرقام).';
  const r = await S.reserve('lock:' + key, MAXTRY, LOCKMIN * 60000);
  if (!r.ok) return 'الاعتماد مقفل لهذا المسؤول بسبب محاولات خاطئة. أعد المحاولة بعد ' + r.left + ' دقيقة.';
  if (await S.sameSecret(pin, u.pin)) { await S.release('lock:' + key); return null; }
  if (r.n >= MAXTRY) { await S.lockNow('lock:' + key, LOCKMIN * 60000); return 'الرمز غير صحيح. تم قفل الاعتماد لهذا المسؤول ' + LOCKMIN + ' دقائق.'; }
  return 'الرمز الشخصي غير صحيح. المحاولات المتبقية: ' + (MAXTRY - r.n) + '.';
}
async function adminOk(c, code) {   // رمز المشرف: محاولات محدودة لكل عنوان، وتُصفَّر عند النجاح
  if (!c.env.ADMIN_CODE || !code) return false;
  const r = await c.S.reserve('adm:' + c.ip, ADMIN_MAX, LOCKMIN * 60000); if (!r.ok) return false;
  const ok = eq(await sha(String(c.env.ADMIN_CODE)), await sha(latin(code)));
  if (ok) await c.S.release('adm:' + c.ip);
  return ok;
}

// ---------- المسارات ----------
const routes = {
  'GET /': async () => ({ ok: true, msg: 'خادم اعتماد متابعة الكاميرات يعمل.' }),
  'GET /api/ping': async () => ({ ok: true }),

  'GET /api/approvals': async c => {
    const rep = c.url.searchParams.get('report') || '';
    if (!okRep(rep)) return { ok: false, msg: 'تقرير غير صالح' };
    return { ok: true, list: await c.S.list('appr:' + rep + '#') };
  },

  // التسجيل الأول يتطلب رمز المشرف؛ إعادة التسجيل تتطلب الرمز الحالي أو رمز المشرف
  'POST /api/reg/begin': async (c, b) => {
    if (!okKey(b.key)) return { ok: false, msg: 'مسؤول غير صالح' };
    const name = String(b.name || '').trim().slice(0, 80), role = String(b.role || '').slice(0, 120);
    if (!name) return { ok: false, msg: 'اكتب اسم المسؤول أولاً.' };
    if (!pinOk(latin(b.pinNew))) return { ok: false, msg: 'اكتب رمزاً جديداً من 4 إلى 8 أرقام.' };
    const u = await c.S.get('user:' + b.key);
    let authorised = false;
    if (b.adminCode) authorised = await adminOk(c, b.adminCode);
    if (!authorised && u && b.pin) { const e = await checkPin(c.S, b.key, u, latin(b.pin)); if (e) return { ok: false, msg: e }; authorised = true; }
    if (!authorised) return { ok: false, msg: b.adminCode ? 'رمز المشرف غير صحيح (أو محاولات كثيرة، أعد المحاولة بعد قليل).' : (u ? 'أدخل الرمز الشخصي الحالي أو رمز المشرف لإعادة التسجيل.' : 'التسجيل الأول يتطلب رمز المشرف.') };
    const challenge = b64u(crypto.getRandomValues(new Uint8Array(32))), userId = b64u(crypto.getRandomValues(new Uint8Array(16)));
    await c.S.put('reg:' + b.key + ':' + challenge, { key: b.key, name, role, challenge, origin: c.origin, rpId: c.rpId, pin: await c.S.hashSecret(latin(b.pinNew)) }, TTL);
    return { ok: true, challenge, userId, rpId: c.rpId, token: challenge };
  },
  'POST /api/reg/finish': async (c, b) => {
    if (!okKey(b.key)) return { ok: false, msg: 'مسؤول غير صالح' };
    const p = await c.S.take('reg:' + b.key + ':' + b.token); if (!p) return { ok: false, msg: 'انتهت مهلة الطلب. أعد المحاولة.' };
    try {
      checkClient(b.clientDataJSON, 'webauthn.create', p.challenge, p.origin);
      const [att] = cbor(unb(b.attestationObject)), ad = att.get('authData');
      if (!eq(ad.subarray(0, 32), await sha(p.rpId))) throw new Error('نطاق الموقع غير مطابق');
      const fl = ad[32]; if (!(fl & 1) || !(fl & 4) || !(fl & 64)) throw new Error('لم يتم التحقق بالبصمة');
      let o = 37 + 16; const idLen = u16(ad, o); o += 2; const credId = ad.subarray(o, o + idLen); o += idLen;
      const [cose] = cbor(ad, o), k = coseToKey(cose);
      await c.S.put('user:' + p.key, { name: p.name, role: p.role, credId: b64u(credId), alg: k.alg, jwk: k.jwk, signCount: u32(ad, 33), pin: p.pin });
      await c.S.delApprovalsOf(p.key);        // اعتماد قديم ببصمة سابقة لا يبقى صالحاً
      await c.S.release('lock:' + p.key);
      return { ok: true, msg: 'تم تسجيل بصمة ورمز ' + p.name + '. يمكنه الآن الاعتماد.' };
    } catch (e) { return { ok: false, msg: 'فشل التسجيل: ' + e.message }; }
  },

  'POST /api/pin/change': async (c, b) => {
    if (!okKey(b.key)) return { ok: false, msg: 'مسؤول غير صالح' };
    const u = await c.S.get('user:' + b.key); if (!u) return { ok: false, msg: 'سجّل بصمة ورمز هذا المسؤول أولاً.' };
    if (!pinOk(latin(b.pinNew))) return { ok: false, msg: 'اكتب رمزاً جديداً من 4 إلى 8 أرقام.' };
    const e = await checkPin(c.S, b.key, u, latin(b.pin)); if (e) return { ok: false, msg: e };
    u.pin = await c.S.hashSecret(latin(b.pinNew)); await c.S.put('user:' + b.key, u);
    return { ok: true, msg: 'تم تغيير الرمز الشخصي لـ ' + u.name + '.' };
  },

  // الخطوة 1 للاعتماد: تحدٍّ مرتبط بمحتوى التقرير
  'POST /api/approve/begin': async (c, b) => {
    if (!okKey(b.key)) return { ok: false, msg: 'مسؤول غير صالح' };
    const u = await c.S.get('user:' + b.key);
    if (!u) return { ok: false, msg: 'سجّل بصمة ورمز هذا المسؤول على الخادم أولاً (الزر 1).' };
    if (!okRep(b.report) || !/^[0-9a-f]{64}$/.test(String(b.stateHash || ''))) return { ok: false, msg: 'بيانات التقرير غير صالحة.' };
    const left = await c.S.lockLeft('lock:' + b.key); if (left) return { ok: false, msg: 'الاعتماد مقفل لهذا المسؤول. أعد المحاولة بعد ' + left + ' دقيقة.' };
    const nonce = crypto.getRandomValues(new Uint8Array(32)), challenge = b64u(await sha(cat(nonce, hex2(b.stateHash))));
    await c.S.put('ap:' + b.key + ':' + b64u(nonce), { key: b.key, report: b.report, stateHash: b.stateHash, challenge, origin: c.origin, rpId: c.rpId }, TTL);
    return { ok: true, nonce: b64u(nonce), credId: u.credId, rpId: c.rpId };
  },
  // الخطوة 2: التحقق من توقيع البصمة ثم الرمز الشخصي
  'POST /api/approve/finish': async (c, b) => {
    if (!okKey(b.key)) return { ok: false, msg: 'مسؤول غير صالح' };
    const p = await c.S.take('ap:' + b.key + ':' + b.nonce), u = await c.S.get('user:' + b.key);
    if (!p || !u) return { ok: false, msg: 'انتهت مهلة الطلب. أعد المحاولة.' };
    try {
      if (b.credId !== u.credId) throw new Error('البصمة غير مسجّلة لهذا المسؤول');
      checkClient(b.clientDataJSON, 'webauthn.get', p.challenge, p.origin);
      const ad = unb(b.authenticatorData);
      if (!eq(ad.subarray(0, 32), await sha(p.rpId))) throw new Error('نطاق الموقع غير مطابق');
      if (!(ad[32] & 1) || !(ad[32] & 4)) throw new Error('لم يتم التحقق بالبصمة');
      if (!(await verifySig(u, cat(ad, await sha(unb(b.clientDataJSON))), unb(b.signature)))) throw new Error('توقيع البصمة غير صحيح');
      const sc = u32(ad, 33); if (sc && u.signCount && sc <= u.signCount) throw new Error('عدّاد التوقيع غير منطقي (احتمال نسخ المفتاح)');
      if (sc) { u.signCount = sc; await c.S.put('user:' + b.key, u); }
    } catch (e) { return { ok: false, msg: 'لم يتم الاعتماد: ' + e.message }; }
    const err = await checkPin(c.S, b.key, u, latin(b.pin)); if (err) return { ok: false, msg: err };
    const t = nowTZ(c.env.TZ_NAME || 'Asia/Baghdad');
    await c.S.put('appr:' + p.report + '#' + p.key, { key: p.key, role: u.role, name: u.name, hash: p.stateHash, date: t.date, time: t.time, cred: u.credId.slice(0, 8) });
    return { ok: true, msg: 'تم اعتماد التقرير من ' + u.name + ' بتاريخ ' + t.date + ' الساعة ' + t.time + '.' };
  },

  'POST /api/approve/clear': async (c, b) => {
    if (!okKey(b.key) || !okRep(b.report)) return { ok: false, msg: 'طلب غير صالح' };
    const u = await c.S.get('user:' + b.key); if (!u) return { ok: false, msg: 'لا يوجد اعتماد لهذا المسؤول.' };
    const e = await checkPin(c.S, b.key, u, latin(b.pin)); if (e) return { ok: false, msg: e };
    await c.S.del('appr:' + b.report + '#' + b.key); return { ok: true, msg: 'أُلغي اعتماد ' + u.name + '.' };
  }
};

export default {
  async fetch(req, env) {
    let origin; try { origin = new URL(env.ORIGIN).origin; } catch (e) { return new Response('ORIGIN is not configured', { status: 500 }); }
    const cors = { 'Access-Control-Allow-Origin': origin, 'Vary': 'Origin', 'Access-Control-Allow-Methods': 'GET, POST, OPTIONS', 'Access-Control-Allow-Headers': 'Content-Type', 'Access-Control-Max-Age': '86400' };
    const json = (o, code = 200) => new Response(JSON.stringify(o), { status: code, headers: { ...cors, 'Content-Type': 'application/json', 'Cache-Control': 'no-store' } });
    if (req.method === 'OPTIONS') return new Response(null, { status: 204, headers: cors });
    const url = new URL(req.url), h = routes[req.method + ' ' + url.pathname];
    if (!h) return json({ ok: false, msg: 'غير موجود' }, 404);
    try {
      let body = {};
      if (req.method === 'POST') { const t = await req.text(); if (t.length > 100000) return json({ ok: false, msg: 'طلب كبير' }, 413); try { body = t ? JSON.parse(t) : {}; } catch (e) { return json({ ok: false, msg: 'طلب غير صالح' }, 400); } }
      const S = env.STORE.get(env.STORE.idFromName('main'));
      return json(await h({ S, env, url, origin, rpId: new URL(origin).hostname, ip: req.headers.get('CF-Connecting-IP') || 'x' }, body));
    } catch (e) { console.error(e); return json({ ok: false, msg: 'خطأ في الخادم' }, 500); }
  }
};
