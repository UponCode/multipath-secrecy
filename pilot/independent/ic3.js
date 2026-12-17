'use strict';
// IC-PILOT-3/-4/-5/-6 endpoint for cross-implementation checks.
// Usage: node ic3.js vectors [3|4|5|6] | serve | selftest

const crypto = require('crypto');
const fs = require('fs');
const path = require('path');
const readline = require('readline');

const B = 1024;
const NAME_MAX = 2 ** 31;

// ---------- section 14: profiles ----------
const PROFILES = { 3: { N: 3, t: 8 }, 4: { N: 2, t: 8 }, 5: { N: 3, t: 16 }, 6: { N: 2, t: 16 } };
const GEOMETRY = {};
function geometry(code) {
  if (GEOMETRY[code]) return GEOMETRY[code];
  const p = PROFILES[code];
  if (!p) throw new Error('profile');
  const { N, t } = p;
  const R = B + 4 * t;
  const g = { code, N, t, R, chunk: B + t, dataKeyLen: B + t, roundKeyLen: R + t };
  g.seed = g.dataKeyLen + g.roundKeyLen + 8 * t;
  g.entropy = N * R + (N - 1) * t;
  g.roundFrame = 4 + R + t;
  g.conf = 4 + t;
  g.dataFrame = 4 + B + t;
  // 13.1: c = ceil(S / B); g the smallest number of parts with g*L >= 27 + S,
  // L = c*B - S - (g + 1)*t.
  g.c = Math.ceil(g.seed / B);
  for (let parts = 1; ; parts++) {
    const L = g.c * B - g.seed - (parts + 1) * t;
    if (L <= 0) throw new Error('no receipt layout');
    if (parts * L >= 27 + g.seed) { g.parts = parts; g.L = L; break; }
  }
  g.receiptLen = g.parts * t;
  GEOMETRY[code] = g;
  return g;
}

// Profile-3 sizes, kept under their old names.
const G3 = geometry(3);
const R = G3.R; // 1056
const ROUND_FRAME = G3.roundFrame; // 1068
const SEED_LEN = G3.seed; // 2160
const ENTROPY_LEN = G3.entropy; // 3184

// ---------- byte helpers ----------
function xor(...bufs) {
  const n = bufs[0].length;
  const out = Buffer.alloc(n);
  for (const b of bufs) {
    if (b.length !== n) throw new Error('xor length');
    for (let i = 0; i < n; i++) out[i] ^= b[i];
  }
  return out;
}
function u32(n) { const b = Buffer.alloc(4); b.writeUInt32BE(n >>> 0); return b; }
function validName(i) { return Number.isInteger(i) && i >= 8 && i < NAME_MAX; }
function ctEq(a, b) { return a.length === b.length && crypto.timingSafeEqual(a, b); }
function isZero(buf) { for (const x of buf) if (x !== 0) return false; return true; }

// ---------- sections 4 and 14: hash T ----------
// Key of L + t bytes, pad of t bytes. Tag bit p (p = 0 .. 8t-1) = parity of
// sum_j M_j AND K_{p+j}, j = 0..8L-1 (bits numbered from MSB).
function T(key, msg, pad) {
  const L = msg.length;
  const t = pad.length;
  if (key.length !== L + t) throw new Error('T length');
  const tag = Buffer.alloc(t);
  for (let p = 0; p < 8 * t; p++) {
    const q = p >> 3, r = p & 7;
    let acc = 0;
    for (let b = 0; b < L; b++) {
      const w = r === 0 ? key[b + q] : ((key[b + q] << r) | (key[b + q + 1] >> (8 - r))) & 0xff;
      acc ^= msg[b] & w;
    }
    acc ^= acc >> 4; acc ^= acc >> 2; acc ^= acc >> 1;
    if (acc & 1) tag[q] |= 0x80 >> r;
  }
  return xor(tag, pad);
}

// ---------- section 13.1: control blocks ----------
const CTL = Buffer.from('IC-CTL', 'latin1'); // 49 43 2D 43 54 4C
const CTL_VERSION = 2;
const ROLE_CODE = { alice: 1, bob: 2 };
const P_TICKET = 5, P_RECEIPT = 6, P_GRANT = 7;
function isControl(block) { return block.length >= 6 && block.subarray(0, 6).equals(CTL); }
function ctlBlock(purpose, fields) {
  const head = Buffer.concat([CTL, Buffer.from([CTL_VERSION, purpose]), ...fields]);
  if (head.length > B) throw new Error('control block too long');
  return Buffer.concat([head, Buffer.alloc(B - head.length)]);
}
function namesBytes(names) { return Buffer.concat(names.map(u32)); }

// Section 13.1: identifier of a whole data key, new label = SHA-256(ids joined by LF)[0..8].
function keyIdentifier(label, n) { return label.toString('hex') + '-' + n.toString(16).padStart(8, '0'); }
function nextLabel(label, names) {
  const text = names.map(n => keyIdentifier(label, n)).join('\n');
  return crypto.createHash('sha256').update(Buffer.from(text, 'latin1')).digest().subarray(0, 8);
}
// Section 13: identifier of key p cut from data key n.
function supplyIdentifier(label, n, p) {
  return label.toString('hex') + '-' + n.toString(16).padStart(8, '0') + '-' + p.toString(16).padStart(2, '0');
}
const SUPPLY_ID = /^([0-9a-f]{16})-([0-9a-f]{8})-([0-9a-f]{2})$/;

// Section 13.1 "The cut": pads in name order -> input (S) | K (L + t) | masks (g * t).
function rolloverCut(g, pads) {
  const all = Buffer.concat(pads);
  if (all.length !== g.c * B) throw new Error('cut length');
  const input = Buffer.from(all.subarray(0, g.seed));
  const K = Buffer.from(all.subarray(g.seed, g.seed + g.L + g.t));
  const masks = [];
  const base = g.seed + g.L + g.t;
  for (let j = 0; j < g.parts; j++) masks.push(Buffer.from(all.subarray(base + j * g.t, base + (j + 1) * g.t)));
  return { input, K, masks };
}
// Receipt text (purpose 6), cut into g parts of L bytes; receipt = T(K, R_j, M_j) for all j.
function receiptOf(g, input, oldLabel, newLabel, K, masks, issuer = 'alice', taker = 'bob') {
  const head = Buffer.concat([CTL, Buffer.from([CTL_VERSION, P_RECEIPT, g.code, ROLE_CODE[issuer], ROLE_CODE[taker]]),
    oldLabel, newLabel, input]);
  const text = Buffer.concat([head, Buffer.alloc(g.parts * g.L - head.length)]);
  const tags = [];
  for (let j = 0; j < g.parts; j++) tags.push(T(K, text.subarray(j * g.L, (j + 1) * g.L), masks[j]));
  return Buffer.concat(tags);
}

// ---------- device: one session store ----------
class Device {
  constructor(role, seed, mode, profile = 3, label = Buffer.alloc(8)) {
    if (role !== 'alice' && role !== 'bob') throw new Error('role');
    if (mode !== 'parity' && mode !== 'alice-to-bob') throw new Error('mode');
    const g = geometry(profile);
    if (!Buffer.isBuffer(seed) || seed.length !== g.seed) throw new Error('seed');
    if (!Buffer.isBuffer(label) || label.length !== 8) throw new Error('label');
    this.g = g;
    this.role = role;
    this.mode = mode;
    this.label = Buffer.from(label);
    this.closed = false; // 13.1: closed by a rollover
    this.dataKey = Buffer.from(seed.subarray(0, g.dataKeyLen));
    this.roundKey = Buffer.from(seed.subarray(g.dataKeyLen, g.dataKeyLen + g.roundKeyLen));
    this.masks = new Map(); // durable: name -> t-byte round mask
    this.keys = new Map(); // durable: name -> (B + t)-byte chunk, whole and unused
    this.waits = new Map(); // volatile: name -> fields of raw
    this.pending = []; // Alice, 13: cut keys not yet handed out {n, p, key, grant}
    this.cutKeys = new Map(); // Bob, 13: "n:p" -> 32-byte key cut by an accepted grant
    this.transition = null; // 13.1: the one transition of this session
    const mbase = g.dataKeyLen + g.roundKeyLen;
    for (let k = 0; k < 8; k++) this.masks.set(8 + k, Buffer.from(seed.subarray(mbase + g.t * k, mbase + g.t * (k + 1))));
  }

  senderOf(n) {
    if (this.mode === 'alice-to-bob') return 'alice';
    return n % 2 === 0 ? 'alice' : 'bob';
  }

  fields(raw) {
    const { t } = this.g;
    const c = B + t;
    return {
      chunk: Buffer.from(raw.subarray(0, c)),
      ack: Buffer.from(raw.subarray(c, c + t)),
      m0: Buffer.from(raw.subarray(c + t, c + 2 * t)),
      m1: Buffer.from(raw.subarray(c + 2 * t, c + 3 * t)),
    };
  }

  // 5.1 / 14 -> array of N frames, or null on refusal
  start(i, entropy) {
    const { N, R: Rg, t } = this.g;
    if (this.closed) return null;
    if (this.role !== 'alice') return null; // only Alice is a round sender
    if (!validName(i)) return null;
    if (!this.masks.has(i)) return null;
    if (!Buffer.isBuffer(entropy) || entropy.length !== this.g.entropy) throw new Error('entropy');
    const pad = this.masks.get(i);
    this.masks.delete(i); // durable deletion before any frame leaves
    const raw = entropy.subarray(0, Rg);
    const vals = [], tags = [];
    for (let k = 0; k < N - 1; k++) vals.push(entropy.subarray(Rg * (k + 1), Rg * (k + 2)));
    for (let k = 0; k < N - 1; k++) tags.push(entropy.subarray(N * Rg + t * k, N * Rg + t * (k + 1)));
    const tag = T(this.roundKey, raw, pad);
    vals.push(xor(raw, ...vals));
    tags.push(xor(tag, ...tags));
    const name = u32(i);
    this.waits.set(i, this.fields(raw));
    return vals.map((v, k) => Buffer.concat([name, v, tags[k]]));
  }

  // 5.2 / 14 -> {format:true} | {ack:null} | {ack:Buffer}
  receiveRound(frames) {
    const { N, R: Rg } = this.g;
    if (!Array.isArray(frames) || frames.length !== N) return { format: true };
    for (const f of frames) if (!Buffer.isBuffer(f) || f.length !== this.g.roundFrame) return { format: true };
    const i = frames[0].readUInt32BE(0);
    if (frames.some(f => f.readUInt32BE(0) !== i) || !validName(i)) return { format: true };
    if (this.closed) return { ack: null };
    if (this.role !== 'bob') return { ack: null };
    if (!this.masks.has(i)) return { ack: null };
    const pad = this.masks.get(i);
    this.masks.delete(i);
    const raw = xor(...frames.map(f => f.subarray(4, 4 + Rg)));
    const tagp = xor(...frames.map(f => f.subarray(4 + Rg, this.g.roundFrame)));
    if (!ctEq(T(this.roundKey, raw, pad), tagp)) return { ack: null };
    const fl = this.fields(raw);
    this.keys.set(i, fl.chunk);
    this.masks.set(2 * i, fl.m0);
    this.masks.set(2 * i + 1, fl.m1);
    return { ack: Buffer.concat([u32(i), fl.ack]) };
  }

  // 5.3 -> true if keys/masks were stored
  confirm(frame) {
    if (this.closed) return false;
    if (this.role !== 'alice') return false;
    if (!Buffer.isBuffer(frame) || frame.length !== this.g.conf) return false;
    const i = frame.readUInt32BE(0);
    if (i < 8) return false; // format error: name >= 8 required
    const echo = frame.subarray(4, this.g.conf);
    const w = this.waits.get(i);
    if (!w) return false;
    this.waits.delete(i);
    if (!ctEq(echo, w.ack)) return false;
    this.keys.set(i, w.chunk);
    this.masks.set(2 * i, w.m0);
    this.masks.set(2 * i + 1, w.m1);
    return true;
  }

  // 6: seal any block under the whole key n (internal; control blocks go only through here).
  _seal(n, block) {
    const chunk = this.keys.get(n);
    if (!chunk) return null;
    this.keys.delete(n); // durable deletion before the frame leaves
    const cipher = xor(block, chunk.subarray(0, B));
    const tag = T(this.dataKey, cipher, chunk.subarray(B, B + this.g.t));
    return Buffer.concat([u32(n), cipher, tag]);
  }

  // 6: check a data frame; the key is deleted first. -> null (no key) | {n, block: Buffer|null}
  _open(frame) {
    const n = frame.readUInt32BE(0);
    const chunk = this.keys.get(n);
    if (!chunk) return null;
    this.keys.delete(n);
    const cipher = frame.subarray(4, 4 + B);
    const tag = frame.subarray(4 + B, this.g.dataFrame);
    if (!ctEq(T(this.dataKey, cipher, chunk.subarray(B, B + this.g.t)), tag)) return { n, block: null };
    return { n, block: xor(cipher, chunk.subarray(0, B)) };
  }

  // 6 -> {error} | {frame:null} | {frame:Buffer}
  sendData(n, x) {
    if (!Number.isInteger(n) || n < 8 || n > 0xffffffff) return { error: 'reserved or malformed name' };
    // Section 6: the format checks come first, the data key is looked up only after them.
    if (this.senderOf(n) !== this.role) return { error: 'not sender' };
    if (!Buffer.isBuffer(x) || x.length !== B) return { error: 'format' };
    if (isControl(x)) return { error: 'control block' }; // rule 7
    if (n >= NAME_MAX) return { frame: null }; // no data key exists under it
    if (this.closed) return { error: 'session closed' };
    return { frame: this._seal(n, x) };
  }

  // 6 -> {error} | {message:null} | {message:Buffer}
  receiveData(frame) {
    if (!Buffer.isBuffer(frame) || frame.length !== this.g.dataFrame) return { error: 'format' };
    const n = frame.readUInt32BE(0);
    if (n < 8) return { error: 'reserved name' };
    if (this.senderOf(n) === this.role) return { error: 'not receiver' }; // format check first
    if (n >= NAME_MAX) return { message: null }; // no data key exists under it: ignored (section 6)
    if (this.closed) return { error: 'session closed' };
    const r = this._open(frame);
    if (!r || !r.block || isControl(r.block)) return { message: null }; // rule 7
    return { message: r.block };
  }

  maskNames() { return [...this.masks.keys()].sort((a, b) => a - b); }
  keyNames() { return [...this.keys.keys()].sort((a, b) => a - b); }

  // ---------- section 13: key supply ----------
  // -> {error} | {keys: [{key_ID, key}], grants: [Buffer]}
  issueKeys(k) {
    if (this.mode !== 'alice-to-bob') return { error: 'key supply needs mode alice-to-bob' };
    if (!Number.isInteger(k) || k < 0) return { error: 'format' };
    if (this.role !== 'alice') return { keys: [], grants: [] };
    // A request that still lacks keys after a grant of 250 names makes the next grant.
    while (!this.closed && this.pending.length < k) {
      const need = Math.min(Math.ceil((k - this.pending.length) / 32), 250);
      const whole = this.keyNames();
      if (whole.length < 2) break; // a key cannot carry a grant for itself
      {
        const named = whole.length >= need + 1 ? whole.slice(0, need) : whole.slice(0, whole.length - 1);
        const carrier = whole.length >= need + 1 ? whole[need] : whole[whole.length - 1];
        const block = ctlBlock(P_GRANT, [Buffer.from([this.g.code, ROLE_CODE.alice]), this.label,
          Buffer.from([named.length]), namesBytes(named)]);
        const chunks = named.map(n => this.keys.get(n));
        const grant = this._seal(carrier, block);
        named.forEach((n, j) => {
          this.keys.delete(n); // the data-tag mask is discarded with the chunk
          for (let p = 0; p < 32; p++) {
            this.pending.push({ n, p, key: Buffer.from(chunks[j].subarray(32 * p, 32 * p + 32)), grant });
          }
        });
        this.pending.sort((a, b) => a.n - b.n || a.p - b.p);
      }
    }
    const out = this.pending.splice(0, k); // deleted in the step that returns them
    const grants = [];
    for (const e of out) if (!grants.includes(e.grant)) grants.push(e.grant);
    return {
      keys: out.map(e => ({ key_ID: supplyIdentifier(this.label, e.n, e.p), key: e.key })),
      grants,
    };
  }

  // 13 Fetching, the grant part. -> true if the grant was accepted.
  _checkGrant(frame) {
    const n = frame.readUInt32BE(0);
    // No whole key under the name (unknown, spent, >= 2^31, or a name he sends under): skipped.
    if (!validName(n) || this.senderOf(n) === this.role || !this.keys.has(n)) return false;
    const r = this._open(frame); // carrying key deleted whatever the result
    if (!r || !r.block) return false;
    const blk = r.block;
    if (!isControl(blk) || blk[6] !== CTL_VERSION || blk[7] !== P_GRANT) return false;
    if (blk[8] !== this.g.code || blk[9] !== ROLE_CODE.alice) return false;
    if (!blk.subarray(10, 18).equals(this.label)) return false;
    const k = blk[18];
    if (k < 1 || k > 250) return false;
    const names = [];
    for (let j = 0; j < k; j++) names.push(blk.readUInt32BE(19 + 4 * j));
    for (let j = 0; j < k; j++) {
      if (!validName(names[j]) || this.senderOf(names[j]) === this.role) return false;
      if (j > 0 && names[j] <= names[j - 1]) return false;
    }
    if (!isZero(blk.subarray(19 + 4 * k))) return false;
    for (const m of names) {
      const chunk = this.keys.get(m);
      if (!chunk) continue; // only keys he holds whole are cut
      this.keys.delete(m);
      for (let p = 0; p < 32; p++) this.cutKeys.set(`${m}:${p}`, Buffer.from(chunk.subarray(32 * p, 32 * p + 32)));
    }
    return true;
  }

  // 13 Fetching, the identifier part: a key leaves once; nothing is cut here.
  takeCut(id) {
    if (typeof id !== 'string') return null;
    const m = SUPPLY_ID.exec(id);
    if (!m || m[1] !== this.label.toString('hex')) return null;
    const ref = `${parseInt(m[2], 16)}:${parseInt(m[3], 16)}`;
    const key = this.cutKeys.get(ref);
    if (!key) return null;
    this.cutKeys.delete(ref);
    return key;
  }

  // -> {error} | {keys: [Buffer|null]}
  fetchKeys(ids, grants) {
    if (this.mode !== 'alice-to-bob') return { error: 'key supply needs mode alice-to-bob' };
    if (!Array.isArray(ids) || !Array.isArray(grants)) return { error: 'format' };
    if (ids.some(x => typeof x !== 'string')) return { error: 'format' };
    if (grants.some(f => !Buffer.isBuffer(f) || f.length !== this.g.dataFrame)) return { error: 'grant length' };
    if (grants.some(f => f.readUInt32BE(0) < 8)) return { error: 'grant under a reserved name' }; // section 6
    if (this.role !== 'bob') return { keys: ids.map(() => null) };
    if (!this.closed) for (const f of grants) this._checkGrant(f);
    return { keys: ids.map(id => this.takeCut(id)) };
  }

  // ---------- section 13.1: rollover ----------
  _rolloverAllowed(role) {
    if (this.mode !== 'alice-to-bob') return 'rollover needs mode alice-to-bob';
    if (this.role !== role) return 'wrong role';
    return null;
  }

  // Alice. -> {error} | {ticket:null} | {ticket, newLabel}
  handOver() {
    const err = this._rolloverAllowed('alice');
    if (err) return { error: err };
    const tr = this.transition;
    if (tr) {
      if (tr.store.state === 'abandoned') return { error: 'new store given up; a new pair is needed' };
      return { ticket: tr.ticketFrame, newLabel: tr.newLabel };
    }
    if (this.closed) return { error: 'session closed' };
    const g = this.g;
    const whole = this.keyNames();
    if (whole.length < g.c + 1) return { ticket: null }; // nothing is taken
    const named = whole.slice(0, g.c);
    const carrier = whole[g.c];
    const newLabel = nextLabel(this.label, named);
    const block = ctlBlock(P_TICKET, [Buffer.from([g.code, ROLE_CODE.alice]), this.label, newLabel,
      Buffer.from([g.c]), namesBytes(named)]);
    const cut = rolloverCut(g, named.map(n => this.keys.get(n).subarray(0, B)));
    // The new store, waiting for the receipt (written before the old store's step).
    const store = {
      dev: new Device('alice', cut.input, this.mode, g.code, newLabel),
      input: cut.input, K: cut.K, masks: cut.masks, oldLabel: Buffer.from(this.label),
      checksLeft: 8, state: 'waiting',
    };
    // One step of the old store: delete the c + 1 keys, record the transition, close.
    const ticketFrame = this._seal(carrier, block);
    for (const n of named) this.keys.delete(n);
    this.transition = { named, carrier, newLabel, ticketBlock: block, ticketFrame, store };
    this.closed = true;
    return { ticket: ticketFrame, newLabel };
  }

  // Alice, "rollover --again". -> {error} | {ticket:null} | {ticket}
  handOverAgain() {
    const err = this._rolloverAllowed('alice');
    if (err) return { error: err };
    const tr = this.transition;
    if (!tr) return { error: 'no hand-over yet' };
    if (tr.store.state === 'opened') return { error: 'new store has opened' };
    if (tr.store.state === 'abandoned') return { error: 'new store given up; a new pair is needed' };
    const whole = this.keyNames();
    if (whole.length === 0) return { ticket: null }; // nothing spent
    const frame = this._seal(whole[0], tr.ticketBlock);
    tr.ticketFrame = frame;
    return { ticket: frame };
  }

  // Alice's waiting new store, "Opening". -> {error} | {opened:true, dev} | {opened:false, checksLeft}
  openWithReceipt(receipt, oldLabel) {
    const tr = this.transition;
    if (this.role !== 'alice' || !tr || tr.store.state !== 'waiting') return { error: 'no session waits' };
    const st = tr.store;
    const g = this.g;
    if (!Buffer.isBuffer(receipt) || receipt.length !== g.receiptLen) return { error: 'receipt length' };
    if (!Buffer.isBuffer(oldLabel) || !oldLabel.equals(st.oldLabel)) return { error: 'another old session' };
    const want = receiptOf(g, st.input, st.oldLabel, tr.newLabel, st.K, st.masks);
    if (ctEq(want, receipt)) {
      st.K = null; st.masks = null; st.input = null;
      st.state = 'opened';
      return { opened: true, dev: st.dev };
    }
    st.checksLeft -= 1;
    if (st.checksLeft === 0) {
      st.state = 'abandoned';
      st.dev = null; st.K = null; st.masks = null; st.input = null;
    }
    return { opened: false, checksLeft: st.checksLeft };
  }

  // Bob, "Taking". -> {error} | {receipt:null, final} | {receipt, newLabel, dev}
  takeOver(frame) {
    const err = this._rolloverAllowed('bob');
    if (err) return { error: err };
    const tr = this.transition;
    if (tr) return { receipt: tr.receipt, newLabel: tr.newLabel, dev: tr.dev }; // checks nothing
    const g = this.g;
    if (!Buffer.isBuffer(frame) || frame.length !== g.dataFrame) return { error: 'ticket length' };
    const n0 = frame.readUInt32BE(0);
    if (n0 < 8) return { error: 'ticket under a reserved name' }; // format error, section 6
    if (validName(n0) && this.senderOf(n0) === this.role) return { error: 'ticket under a name Bob sends under' };
    if (this.closed) return { error: 'session closed' };
    // No key under the name (unknown, >= 2^31, or spent): refused as a ticket, nothing spent.
    if (!validName(n0) || !this.keys.has(n0)) return { receipt: null, final: false };
    const r = this._open(frame); // deletes his copy of the carrying key
    if (!r || !r.block) return { receipt: null, final: false };
    const blk = r.block;
    const refuse = { receipt: null, final: false };
    if (!isControl(blk) || blk[6] !== CTL_VERSION || blk[7] !== P_TICKET) return refuse;
    if (blk[8] !== g.code || blk[9] !== ROLE_CODE.alice) return refuse;
    if (!blk.subarray(10, 18).equals(this.label)) return refuse;
    const newLabel = Buffer.from(blk.subarray(18, 26));
    if (blk[26] !== g.c) return refuse;
    const named = [];
    for (let j = 0; j < g.c; j++) named.push(blk.readUInt32BE(27 + 4 * j));
    for (let j = 0; j < g.c; j++) {
      if (!validName(named[j]) || this.senderOf(named[j]) === this.role) return refuse;
      if (j > 0 && named[j] <= named[j - 1]) return refuse;
    }
    if (!nextLabel(this.label, named).equals(newLabel)) return refuse;
    if (!isZero(blk.subarray(27 + 4 * g.c))) return refuse;
    if (named.some(n => !this.keys.has(n))) return { receipt: null, final: true };
    const cut = rolloverCut(g, named.map(n => this.keys.get(n).subarray(0, B)));
    const receipt = receiptOf(g, cut.input, this.label, newLabel, cut.K, cut.masks);
    const dev = new Device('bob', cut.input, this.mode, g.code, newLabel); // open at once
    for (const n of named) this.keys.delete(n);
    this.transition = { receipt, newLabel, dev };
    this.closed = true;
    return { receipt, newLabel, dev };
  }
}

// ---------- sections 9 and 14: vectors ----------
function s(i) { return (37 + 73 * i + 19 * Math.floor(i / 7) + Math.floor(i / 251)) % 256; }
function stream(a, b) { const out = Buffer.alloc(b - a + 1); for (let i = a; i <= b; i++) out[i - a] = s(i); return out; }

const VECTOR_SPEC = {
  3: { seed: [0, 2159], rounds: [
    { name: 8, ent: [10000, 13183], msg: [13168, 14191] },
    { name: 17, ent: [20000, 23183], msg: [23168, 24191] }] },
  4: { seed: [0, 2159], rounds: [
    { name: 8, ent: [10000, 12119], msg: [12112, 13135] },
    { name: 17, ent: [20000, 22119], msg: [22112, 23135] }] },
  5: { seed: [0, 2271], rounds: [
    { name: 8, ent: [10000, 13295], msg: [13264, 14287] },
    { name: 17, ent: [20000, 23295], msg: [23264, 24287] }] },
  6: { seed: [0, 2271], rounds: [
    { name: 8, ent: [10000, 12191], msg: [12176, 13199] },
    { name: 17, ent: [20000, 22191], msg: [22176, 23199] }] },
};

function buildVectors(profile = 3) {
  const vs = VECTOR_SPEC[profile];
  const seed = stream(...vs.seed);
  const alice = new Device('alice', seed, 'parity', profile);
  const bob = new Device('bob', seed, 'parity', profile);
  const rounds = [];
  for (const r of vs.rounds) {
    const frames = alice.start(r.name, stream(...r.ent));
    if (!frames) throw new Error('start refused');
    const res = bob.receiveRound(frames);
    if (!res.ack) throw new Error('round rejected');
    if (!alice.confirm(res.ack)) throw new Error('confirm failed');
    const msg = stream(...r.msg);
    const sender = alice.senderOf(r.name) === 'alice' ? alice : bob;
    const receiver = sender === alice ? bob : alice;
    const sd = sender.sendData(r.name, msg);
    if (!sd.frame) throw new Error('send failed');
    const rd = receiver.receiveData(sd.frame);
    if (!rd.message || !rd.message.equals(msg)) throw new Error('data check failed');
    rounds.push({
      ack: res.ack.toString('hex'),
      children: [u32(2 * r.name).toString('hex'), u32(2 * r.name + 1).toString('hex')],
      data: sd.frame.toString('hex'),
      direction: sender === alice ? 'alice-to-bob' : 'bob-to-alice',
      header: '',
      id: u32(r.name).toString('hex'),
      plaintext: msg.toString('hex'),
      shares: frames.map(f => f.toString('hex')),
    });
  }
  return { profile: `IC-PILOT-${profile}`, rounds };
}
function vectors(arg) {
  const profile = arg === undefined ? 3 : Number(arg);
  if (!VECTOR_SPEC[profile]) { process.stderr.write('profile must be 3, 4, 5 or 6\n'); process.exit(2); }
  process.stdout.write(JSON.stringify(buildVectors(profile)) + '\n');
}

// ---------- serve (section 11) ----------
const HEX = /^(?:[0-9a-fA-F]{2})*$/;
function hex(v) {
  if (typeof v !== 'string' || !HEX.test(v)) throw new FormatError();
  return Buffer.from(v, 'hex');
}
class FormatError extends Error {}

// Process state: `dev` is the one session the process answers for (section 11).
function newState() { return { dev: null }; }

function handle(state, req) {
  if (req === null || typeof req !== 'object') return { error: 'format' };
  if (req.op === 'provision') {
    const profile = req.profile === undefined ? 3 : req.profile;
    if (!PROFILES[profile] || !Number.isInteger(profile)) return { error: 'format' };
    const g = geometry(profile);
    const seed = hex(req.seed);
    if (seed.length !== g.seed) return { error: 'format' };
    if (req.role !== 'alice' && req.role !== 'bob') return { error: 'format' };
    if (req.mode !== 'parity' && req.mode !== 'alice-to-bob') return { error: 'format' };
    const label = req.session === undefined ? Buffer.alloc(8) : hex(req.session);
    if (label.length !== 8) return { error: 'format' };
    state.dev = new Device(req.role, seed, req.mode, profile, label);
    return { ok: true };
  }
  const d = state.dev;
  if (!d) return { error: 'not provisioned' };
  const g = d.g;
  const ROUND_OPS = ['start', 'receive_round', 'confirm', 'send_data', 'receive_data'];
  if (ROUND_OPS.includes(req.op) && d.closed) return { error: 'session closed' };
  switch (req.op) {
    case 'start': {
      if (!Number.isInteger(req.name)) return { error: 'format' };
      const ent = hex(req.entropy);
      if (ent.length !== g.entropy) return { error: 'format' };
      const fr = d.start(req.name, ent);
      return { frames: fr ? fr.map(f => f.toString('hex')) : null };
    }
    case 'receive_round': {
      if (!Array.isArray(req.frames)) return { error: 'format' };
      const res = d.receiveRound(req.frames.map(hex));
      if (res.format) return { error: 'format' };
      return { ack: res.ack ? res.ack.toString('hex') : null };
    }
    case 'confirm':
      return { issued: d.confirm(hex(req.frame)) };
    case 'send_data': {
      if (!Number.isInteger(req.name)) return { error: 'format' };
      const r = d.sendData(req.name, hex(req.message));
      if (r.error) return r;
      return { frame: r.frame ? r.frame.toString('hex') : null };
    }
    case 'receive_data': {
      const r = d.receiveData(hex(req.frame));
      if (r.error) return r;
      return { message: r.message ? r.message.toString('hex') : null };
    }
    case 'masks': return { masks: d.maskNames() };
    case 'keys': return { keys: d.keyNames() };
    case 'session': return { session: d.label.toString('hex'), state: d.closed ? 'closed' : 'open' };
    case 'issue_keys': {
      const r = d.issueKeys(req.count);
      if (r.error) return r;
      return {
        keys: r.keys.map(e => ({ key_ID: e.key_ID, key: e.key.toString('hex') })),
        grants: r.grants.map(f => f.toString('hex')),
      };
    }
    case 'fetch_keys': {
      if (!Array.isArray(req.ids) || !Array.isArray(req.grants)) return { error: 'format' };
      const r = d.fetchKeys(req.ids, req.grants.map(hex));
      if (r.error) return r;
      return { keys: r.keys.map(k => (k ? k.toString('hex') : null)) };
    }
    case 'hand_over': {
      const r = d.handOver();
      if (r.error) return r;
      if (!r.ticket) return { ticket: null };
      return { ticket: r.ticket.toString('hex'), new_session: r.newLabel.toString('hex') };
    }
    case 'hand_over_again': {
      const r = d.handOverAgain();
      if (r.error) return r;
      return { ticket: r.ticket ? r.ticket.toString('hex') : null };
    }
    case 'take_over': {
      const ticket = hex(req.ticket);
      // After a take-over the process answers for the new session only: a later take_over
      // is a ticket of the new session (section 11).
      const r = d.takeOver(ticket);
      if (r.error) return r;
      if (!r.receipt) return { receipt: null, final: r.final };
      state.dev = r.dev;
      return { receipt: r.receipt.toString('hex'), new_session: r.newLabel.toString('hex') };
    }
    case 'open': {
      const receipt = hex(req.receipt);
      const old = hex(req.old_session);
      const r = d.openWithReceipt(receipt, old);
      if (r.error) return r;
      if (r.opened) { state.dev = r.dev; return { opened: true }; }
      return { opened: false, checks_left: r.checksLeft };
    }
    default: return { error: 'unknown op' };
  }
}

function serve() {
  const state = newState();
  const rl = readline.createInterface({ input: process.stdin, crlfDelay: Infinity });
  rl.on('line', line => {
    if (line.trim() === '') return;
    let resp;
    try {
      resp = handle(state, JSON.parse(line));
    } catch (e) {
      resp = { error: 'format' };
    }
    process.stdout.write(JSON.stringify(resp) + '\n');
  });
}

// ---------- selftest ----------
function selftest() {
  let failed = 0, passed = 0;
  const check = (label, cond) => {
    console.log(`${cond ? 'PASS' : 'FAIL'} ${label}`);
    if (cond) passed++; else failed++;
  };
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const snap = d => JSON.stringify([d.maskNames(), d.keyNames(), [...d.waits.keys()], d.closed,
    d.pending.length, [...d.cutKeys.keys()]]);

  // ----- rounds and data frames, per profile (sections 5, 6, 9, 14) -----
  for (const prof of [3, 4, 5, 6]) {
    const g = geometry(prof);
    const P = prof === 3 ? '' : `[IC-PILOT-${prof}] `;
    const seed = crypto.randomBytes(g.seed);
    const pair = () => [new Device('alice', seed, 'parity', prof), new Device('bob', seed, 'parity', prof)];
    const ent = () => crypto.randomBytes(g.entropy);

    // Happy path: round 8, data under 8, round 17, data from Bob under 17.
    {
      const [a, b] = pair();
      const fr = a.start(8, ent());
      check(`${P}start yields ${g.N} route frames of ${g.roundFrame} bytes`,
        fr.length === g.N && fr.every(f => f.length === g.roundFrame));
      const r = b.receiveRound(fr);
      const ok1 = r.ack && r.ack.length === g.conf && a.confirm(r.ack) && same(a.maskNames(), b.maskNames()) &&
        same(a.maskNames(), [9, 10, 11, 12, 13, 14, 15, 16, 17]) && same(a.keyNames(), [8]) && same(b.keyNames(), [8]);
      check(`${P}round 8 completes; both hold masks 9..17 and key 8`, !!ok1);
      const msg = crypto.randomBytes(B);
      const sd = a.sendData(8, msg);
      const rd = b.receiveData(sd.frame);
      check(`${P}data frame under 8 (Alice->Bob) decrypts; keys consumed`,
        !!(sd.frame.length === g.dataFrame && rd.message && rd.message.equals(msg) && a.keys.size === 0 && b.keys.size === 0));
      check(`${P}second send under 8 yields no frame`, a.sendData(8, msg).frame === null);
      const fr2 = a.start(17, ent());
      const r2 = b.receiveRound(fr2);
      const ok2 = r2.ack && a.confirm(r2.ack) && same(a.keyNames(), [17]) && same(b.keyNames(), [17]) &&
        a.masks.has(34) && a.masks.has(35) && b.masks.has(34) && b.masks.has(35) && !a.masks.has(17) && !b.masks.has(17);
      check(`${P}round 17 completes; both hold key 17 and masks 34, 35`, !!ok2);
      const msg2 = crypto.randomBytes(B);
      check(`${P}Alice may not send under odd name 17 (parity)`, !!a.sendData(17, msg2).error);
      const sd2 = b.sendData(17, msg2);
      const rd2 = a.receiveData(sd2.frame);
      check(`${P}data frame under 17 (Bob->Alice) decrypts`, !!(rd2.message && rd2.message.equals(msg2)));
    }

    // Flipped bit in each route frame, value part and tag part.
    for (let route = 0; route < g.N; route++) {
      for (const part of ['value', 'tag']) {
        const [a, b] = pair();
        const fr = a.start(8, ent());
        const pos = part === 'value' ? 4 + crypto.randomInt(g.R) : 4 + g.R + crypto.randomInt(g.t);
        fr[route][pos] ^= 1 << crypto.randomInt(8);
        const r = b.receiveRound(fr);
        check(`${P}flipped bit in route ${route} ${part} part: rejected, Bob's mask 8 spent, no key`,
          r.ack === null && !b.masks.has(8) && b.keys.size === 0 && !b.masks.has(16) && !b.masks.has(17));
      }
    }

    // Second delivery of the same round is answered by nothing.
    {
      const [a, b] = pair();
      const fr = a.start(8, ent());
      const first = b.receiveRound(fr);
      const before = snap(b);
      check(`${P}second delivery of round 8 answered by nothing, Bob unchanged`,
        !!first.ack && b.receiveRound(fr).ack === null && snap(b) === before);
    }

    // Data frame with a flipped bit: rejected, key consumed.
    {
      const [a, b] = pair();
      const r = b.receiveRound(a.start(8, ent())); a.confirm(r.ack);
      const f = a.sendData(8, crypto.randomBytes(B)).frame;
      f[100] ^= 0x10;
      check(`${P}tampered data frame rejected and key consumed`, b.receiveData(f).message === null && !b.keys.has(8));
    }

    // Rule 7: a control block is not sent as data, and not returned when checked.
    {
      const [a, b] = pair();
      const r = b.receiveRound(a.start(8, ent())); a.confirm(r.ack);
      const ctl = ctlBlock(P_GRANT, [Buffer.from([1, 2, 3])]);
      const before = snap(a);
      check(`${P}send_data refuses a block beginning IC-CTL and spends nothing`,
        !!a.sendData(8, ctl).error && snap(a) === before);
      const f = a._seal(8, ctl);
      check(`${P}a checked frame holding a control block is not returned, key spent`,
        b.receiveData(f).message === null && !b.keys.has(8));
    }

    // Section 6: reserved names (below 8) are format errors; names from 2^31 have no data key.
    {
      const [a, b] = pair();
      const r = b.receiveRound(a.start(8, ent())); a.confirm(r.ack);
      const ba = snap(a), bb = snap(b);
      const msg = crypto.randomBytes(B);
      const frameUnder = n => Buffer.concat([u32(n), crypto.randomBytes(B + g.t)]);
      check(`${P}send_data under a reserved name (0, 7) is an error, nothing spent`,
        !!a.sendData(0, msg).error && !!a.sendData(7, msg).error && snap(a) === ba);
      check(`${P}send_data under 2^31 and 2^31+8 (even, Alice sends) gives no frame, nothing spent`,
        a.sendData(2 ** 31, msg).frame === null && a.sendData(2 ** 31 + 8, msg).frame === null && snap(a) === ba);
      check(`${P}parity: Alice asked to send under 2^31+9 and 2^32-1 (odd, she receives) is an error`,
        !!a.sendData(2 ** 31 + 9, msg).error && !!a.sendData(0xffffffff, msg).error && snap(a) === ba);
      check(`${P}send_data under 2^31+8 with a block beginning IC-CTL is still an error`,
        !!a.sendData(2 ** 31 + 8, ctlBlock(P_GRANT, [])).error && snap(a) === ba);
      check(`${P}receive_data of a frame under a reserved name (0, 7) is an error, nothing spent`,
        !!b.receiveData(frameUnder(0)).error && !!b.receiveData(frameUnder(7)).error && snap(b) === bb);
      check(`${P}parity: Bob given a frame under 2^31+8 (Alice sends) returns no message, nothing spent`,
        b.receiveData(frameUnder(2 ** 31 + 8)).message === null && b.receiveData(frameUnder(2 ** 31)).message === null &&
        snap(b) === bb);
      check(`${P}parity: Bob given a frame under 2^31+9 and 2^32-1 (he sends) is an error`,
        !!b.receiveData(frameUnder(2 ** 31 + 9)).error && !!b.receiveData(frameUnder(0xffffffff)).error && snap(b) === bb);
      if (prof === 3) {
        const st = newState();
        handle(st, { op: 'provision', role: 'alice', seed: seed.toString('hex'), mode: 'parity' });
        const m = msg.toString('hex');
        const ans = [5, 2 ** 31, 2 ** 32, -1, 8.5, '9'].map(n => handle(st, { op: 'send_data', name: n, message: m }));
        check('line protocol send_data: 5 error, 2^31 frame null, 2^32 / -1 / 8.5 / "9" malformed',
          !!ans[0].error && same(ans[1], { frame: null }) && ans.slice(2).every(x => !!x.error));
      }
    }

    // Refused starts change nothing.
    {
      const [a] = pair();
      const before = snap(a);
      const r1 = a.start(16, ent()); // no mask yet
      const r2 = a.start(7, ent()); // reserved name
      const r3 = a.start(2 ** 31, ent()); // out of range
      check(`${P}start under name without mask / out of range refused, state unchanged`,
        r1 === null && r2 === null && r3 === null && snap(a) === before);
      check(`${P}no wait after refused start: confirmation for 16 is ignored`,
        a.confirm(Buffer.concat([u32(16), Buffer.alloc(g.t)])) === false && snap(a) === before);
    }

    // Second confirmation for the same round is ignored.
    {
      const [a, b] = pair();
      const r = b.receiveRound(a.start(8, ent()));
      const first = a.confirm(r.ack);
      const after = snap(a);
      const keyBefore = Buffer.from(a.keys.get(8));
      const wrong = Buffer.from(r.ack); wrong[g.conf - 1] ^= 1;
      const second = a.confirm(r.ack);
      const third = a.confirm(wrong);
      check(`${P}second (and third) confirmation for round 8 ignored`,
        first === true && second === false && third === false && snap(a) === after && a.keys.get(8).equals(keyBefore));
    }

    // Wrong confirmation string closes the wait, yields no key.
    {
      const [a, b] = pair();
      const r = b.receiveRound(a.start(8, ent()));
      const wrong = Buffer.from(r.ack); wrong[4] ^= 0x80;
      const res1 = a.confirm(wrong);
      const res2 = a.confirm(r.ack); // correct one now arrives too late
      check(`${P}wrong confirmation string closes the wait; no key, no child masks; later correct one ignored`,
        res1 === false && res2 === false && a.waits.size === 0 && !a.keys.has(8) && !a.masks.has(16) && !a.masks.has(17));
    }

    // Format errors change nothing at Bob.
    {
      const [a, b] = pair();
      const fr = a.start(8, ent());
      const before = snap(b);
      const short = fr.slice(); short[g.N - 1] = fr[g.N - 1].subarray(0, g.roundFrame - 1);
      const mixed = fr.slice(); mixed[g.N - 1] = Buffer.concat([u32(9), fr[g.N - 1].subarray(4)]);
      const fewer = fr.slice(0, g.N - 1);
      check(`${P}format errors (short frame, mixed names, too few frames) change nothing at Bob`,
        !!b.receiveRound(short).format && !!b.receiveRound(mixed).format && !!b.receiveRound(fewer).format &&
        snap(b) === before);
      check(`${P}after format errors the genuine round still succeeds`, !!b.receiveRound(fr).ack);
    }

    // Vectors of this profile reproduce the stored file.
    {
      let stored = null;
      try { stored = JSON.parse(fs.readFileSync(path.join(__dirname, '..', `vectors-${prof}.json`), 'utf8')); } catch (e) { /* missing */ }
      check(`${P}vectors equal vectors-${prof}.json`, stored !== null && same(buildVectors(prof), stored));
    }
  }

  // ----- section 13.1 reference vectors (computed by Lean) -----
  let rv = null;
  try { rv = JSON.parse(fs.readFileSync(path.join(__dirname, '..', 'vectors-rollover.json'), 'utf8')); } catch (e) { /* missing */ }
  check('vectors-rollover.json is readable', rv !== null);
  if (rv) {
    for (const lay of ['layout3', 'layout5', 'layout6']) {
      const v = rv[lay];
      const prof = Number(v.profile.replace('IC-PILOT-', ''));
      const g = geometry(prof);
      const pads = v.pads.map(h => Buffer.from(h, 'hex'));
      const cut = rolloverCut(g, pads);
      const dataKey = cut.input.subarray(0, g.dataKeyLen);
      const roundKey = cut.input.subarray(g.dataKeyLen, g.dataKeyLen + g.roundKeyLen);
      const mbase = g.dataKeyLen + g.roundKeyLen;
      const masks = [];
      for (let k = 0; k < 8; k++) masks.push(cut.input.subarray(mbase + g.t * k, mbase + g.t * (k + 1)).toString('hex'));
      check(`${lay}: g = ${v.receipt_parts}, L = ${v.receipt_part_bytes}`, g.parts === v.receipt_parts && g.L === v.receipt_part_bytes);
      check(`${lay}: the eight root masks of the cut input`, same(masks, v.masks));
      const z = Buffer.alloc(g.t);
      check(`${lay}: data tag under the cut data-hash key`,
        T(dataKey, Buffer.from(v.message, 'hex'), z).toString('hex') === v.data_tag);
      check(`${lay}: round tag under the cut round-hash key`,
        T(roundKey, Buffer.from(v.raw, 'hex'), z).toString('hex') === v.round_tag);
      const rec = receiptOf(g, cut.input, Buffer.from(v.old_session, 'hex'), Buffer.from(v.new_session, 'hex'), cut.K, cut.masks);
      check(`${lay}: receipt`, rec.toString('hex') === v.receipt);
      if (prof === 3) {
        const g4 = geometry(4);
        const cut4 = rolloverCut(g4, pads);
        const rec4 = receiptOf(g4, cut4.input, Buffer.from(v.old_session, 'hex'), Buffer.from(v.new_session, 'hex'), cut4.K, cut4.masks);
        check('layout3: IC-PILOT-4 cuts the same bytes; its receipt differs (profile code)',
          cut4.input.equals(cut.input) && cut4.K.equals(cut.K) && g4.parts === g.parts && g4.L === g.L && !rec4.equals(rec));
      }
    }
    // rule: which keys the hand-over names and which carries the ticket.
    rv.rule.forEach((run, idx) => {
      const g = geometry(3);
      const seed = crypto.randomBytes(g.seed);
      const label = crypto.randomBytes(8);
      const a = new Device('alice', seed, 'alice-to-bob', 3, label);
      const b = new Device('bob', seed, 'alice-to-bob', 3, label);
      let ok = true;
      for (const n of run.rounds) {
        const fr = a.start(n, crypto.randomBytes(g.entropy));
        const r = fr && b.receiveRound(fr);
        if (!r || !r.ack) { ok = false; break; }
        if (run.confirmed.includes(n)) ok = a.confirm(r.ack) && ok;
      }
      const h = ok ? a.handOver() : {};
      check(`rule run ${idx}: hand-over names ${run.named} and seals under ${run.carrier}`,
        ok && !!h.ticket && same(a.transition.named, run.named) && same([a.transition.carrier], run.carrier) &&
        h.ticket.readUInt32BE(0) === run.carrier[0]);
      const t = ok && h.ticket ? b.takeOver(h.ticket) : {};
      const o = t.receipt ? a.openWithReceipt(t.receipt, label) : {};
      check(`rule run ${idx}: Bob takes the ticket and Alice opens by his receipt`, !!(t.receipt && o.opened));
    });
  }

  // ----- line-protocol helpers -----
  const call = (st, req) => {
    try { return handle(st, JSON.parse(JSON.stringify(req))); } catch (e) { return { error: 'format' }; }
  };
  const H = b => b.toString('hex');
  const flipHex = (h, byte, bit = 1) => { const b = Buffer.from(h, 'hex'); b[byte] ^= bit; return H(b); };
  const setup = (prof, mode = 'alice-to-bob', nRounds = 8) => {
    const g = geometry(prof);
    const seed = H(crypto.randomBytes(g.seed));
    const session = H(crypto.randomBytes(8));
    const A = newState(), Bs = newState();
    call(A, { op: 'provision', role: 'alice', seed, mode, profile: prof, session });
    call(Bs, { op: 'provision', role: 'bob', seed, mode, profile: prof, session });
    for (let n = 8; n < 8 + nRounds; n++) roundVia(A, Bs, n, g);
    return { g, A, Bs, session };
  };
  const roundVia = (A, Bs, n, g) => {
    const fr = call(A, { op: 'start', name: n, entropy: H(crypto.randomBytes(g.entropy)) });
    const r = call(Bs, { op: 'receive_round', frames: fr.frames });
    return call(A, { op: 'confirm', frame: r.ack }).issued === true;
  };
  const dataVia = (A, Bs, n) => {
    const msg = H(crypto.randomBytes(B));
    const f = call(A, { op: 'send_data', name: n, message: msg });
    return !!f.frame && call(Bs, { op: 'receive_data', frame: f.frame }).message === msg;
  };

  // ----- section 13: key supply between two devices -----
  for (const prof of [3, 4, 5, 6]) {
    const P = `[IC-PILOT-${prof}] `;
    const { g, A, Bs, session } = setup(prof);
    const a = () => A.dev, b = () => Bs.dev;
    const i1 = call(A, { op: 'issue_keys', count: 40 });
    const idsOk = i1.keys.length === 40 && i1.grants.length === 1 &&
      i1.keys[0].key_ID === `${session}-00000008-00` && i1.keys[39].key_ID === `${session}-00000009-07`;
    check(`${P}issue_keys 40: keys 8/00..9/07, one grant; carrier 10 spent; Alice whole keys 11..15`,
      idsOk && same(a().keyNames(), [11, 12, 13, 14, 15]) && a().pending.length === 24 &&
      Buffer.from(i1.grants[0], 'hex').readUInt32BE(0) === 10 && Buffer.from(i1.grants[0], 'hex').length === g.dataFrame);
    // A changed identifier, before any grant: nothing returned, nothing cut.
    {
      const before = snap(b());
      const bad = [`${session}-0000000d-00`, i1.keys[0].key_ID.replace(/-00$/, '-20'),
        i1.keys[0].key_ID.replace(/^./, c => (c === '0' ? '1' : '0'))];
      const r = call(Bs, { op: 'fetch_keys', ids: bad, grants: [] });
      check(`${P}changed identifiers (whole key 13, p = 32, other label) return nothing and cut nothing`,
        same(r.keys, [null, null, null]) && snap(b()) === before && b().keys.has(13));
    }
    // Identifiers of no key: wrong case, wrong digit counts, p above 31 (section 13).
    {
      const before = snap(b());
      const id = i1.keys[0].key_ID;
      const parts = id.split('-');
      const bad = [id.toUpperCase(), `${parts[0]}-${parts[1]}-0`, `${parts[0]}-${parts[1]}-000`,
        `${parts[0]}-0${parts[1]}-00`, `${parts[0]}-${parts[1].slice(1)}-00`, `${parts[0]}-${parts[1]}-ff`,
        `${parts[0]}-${parts[1]}-00 `, `${parts[0]}${parts[1]}00`];
      const r = call(Bs, { op: 'fetch_keys', ids: bad, grants: [] });
      check(`${P}identifiers of any other form, or with p above 31, are identifiers of no key`,
        r.keys.length === bad.length && r.keys.every(k => k === null) && snap(b()) === before);
    }
    // A grant under a name with no whole key at Bob is skipped and spends nothing (section 13).
    {
      const before = snap(b());
      const under = n => H(Buffer.concat([u32(n), Buffer.from(i1.grants[0], 'hex').subarray(4)]));
      const r = call(Bs, { op: 'fetch_keys', ids: [i1.keys[0].key_ID], grants: [99, 2 ** 31, 0xffffffff].map(under) });
      check(`${P}grants under unknown names (99, 2^31, 2^32-1) are skipped and spend nothing`,
        same(r.keys, [null]) && snap(b()) === before);
      const r5 = call(Bs, { op: 'fetch_keys', ids: [i1.keys[0].key_ID], grants: [under(5), i1.grants[0]] });
      check(`${P}a grant under the reserved name 5 makes the request a format error; nothing changes`,
        !!r5.error && snap(b()) === before);
    }
    // A grant of the wrong length is a malformed request.
    {
      const before = snap(b());
      const r = call(Bs, { op: 'fetch_keys', ids: [i1.keys[0].key_ID], grants: [i1.grants[0].slice(2)] });
      check(`${P}grant of the wrong length: error, nothing changes`, !!r.error && snap(b()) === before);
    }
    const f1 = call(Bs, { op: 'fetch_keys', ids: i1.keys.map(k => k.key_ID), grants: i1.grants });
    check(`${P}Bob fetches the 40 keys, equal to Alice's; his keys 8, 9 cut, carrier 10 spent`,
      same(f1.keys, i1.keys.map(k => k.key)) && same(b().keyNames(), [11, 12, 13, 14, 15]));
    const f1b = call(Bs, { op: 'fetch_keys', ids: i1.keys.map(k => k.key_ID), grants: i1.grants });
    check(`${P}a key leaves Bob's store once: same identifiers and grant again return nothing`,
      f1b.keys.every(k => k === null) && same(b().keyNames(), [11, 12, 13, 14, 15]));
    const i2 = call(A, { op: 'issue_keys', count: 30 });
    check(`${P}issue_keys 30: the 24 left of key 9, then 6 of key 11 (carrier 12), both grants once`,
      i2.keys.length === 30 && i2.keys[0].key_ID === `${session}-00000009-08` &&
      i2.keys[24].key_ID === `${session}-0000000b-00` && i2.grants.length === 2 && i2.grants[0] === i1.grants[0] &&
      same(a().keyNames(), [13, 14, 15]));
    const allIds = [...i1.keys, ...i2.keys].map(k => k.key_ID);
    check(`${P}a key leaves Alice's store once: no identifier repeats`, new Set(allIds).size === allIds.length);
    const f2 = call(Bs, { op: 'fetch_keys', ids: i2.keys.map(k => k.key_ID), grants: i2.grants });
    check(`${P}Bob fetches the 30; the old grant changes nothing`,
      same(f2.keys, i2.keys.map(k => k.key)) && same(b().keyNames(), [13, 14, 15]));
    // A changed grant spends only its carrying key.
    const i3 = call(A, { op: 'issue_keys', count: 26 + 1 }); // 26 left of key 11, then key 13 cut, 14 carries
    const newGrant = i3.grants[i3.grants.length - 1];
    const carrier3 = Buffer.from(newGrant, 'hex').readUInt32BE(0);
    const ids3 = i3.keys.map(k => k.key_ID);
    const f3 = call(Bs, { op: 'fetch_keys', ids: ids3.slice(26), grants: [flipHex(newGrant, 50)] });
    check(`${P}a changed grant spends only its carrying key (${carrier3}); the named key stays whole`,
      carrier3 === 14 && same(f3.keys, [null]) && same(b().keyNames(), [13, 15]));
    const f3b = call(Bs, { op: 'fetch_keys', ids: ids3.slice(26), grants: [newGrant] });
    check(`${P}the genuine grant after its carrier was spent changes nothing`,
      same(f3b.keys, [null]) && same(b().keyNames(), [13, 15]));
    // Bob is not an issuer; Alice holding one whole key cuts nothing.
    check(`${P}issue_keys asked of Bob returns no keys`, same(call(Bs, { op: 'issue_keys', count: 5 }), { keys: [], grants: [] }));
    {
      const before = snap(a());
      const r = call(A, { op: 'issue_keys', count: 64 });
      check(`${P}with one whole key left Alice cuts nothing; returns what was cut before`,
        r.keys.length === 31 && r.grants.length === 1 && same(a().keyNames(), [15]) && a().pending.length === 0 &&
        JSON.parse(before)[1].length === 1);
    }
    // Outside alice-to-bob both requests are malformed.
    {
      const { A: A2, Bs: B2 } = setup(prof, 'parity', 2);
      check(`${P}issue_keys and fetch_keys are malformed in mode parity`,
        !!call(A2, { op: 'issue_keys', count: 1 }).error && !!call(B2, { op: 'fetch_keys', ids: [], grants: [] }).error);
    }
  }

  // ----- section 13: a request for more than 8,000 keys makes a second grant -----
  {
    const g = geometry(3);
    const seed = crypto.randomBytes(g.seed);
    const label = crypto.randomBytes(8);
    const a = new Device('alice', seed, 'alice-to-bob', 3, label);
    const b = new Device('bob', seed, 'alice-to-bob', 3, label);
    for (let n = 8; n < 8 + 260; n++) { const r = b.receiveRound(a.start(n, crypto.randomBytes(g.entropy))); a.confirm(r.ack); }
    const r = a.issueKeys(8100); // 254 data keys: a grant of 250 names (carrier 258), then one of 4 (carrier 263)
    const gn = r.grants.map(f => f.readUInt32BE(0));
    check('issue_keys 8100: two grants in one answer (carriers 258 and 263), 8100 keys, whole keys 264..267 left',
      r.keys.length === 8100 && same(gn, [258, 263]) && same(a.keyNames(), [264, 265, 266, 267]) && a.pending.length === 28);
    const f = b.fetchKeys(r.keys.map(e => e.key_ID), r.grants);
    check('Bob fetches all 8100 keys from the two grants, equal to Alice\'s',
      f.keys.every((k, j) => k && k.equals(r.keys[j].key)) && same(b.keyNames(), [264, 265, 266, 267]));
  }

  // ----- section 13.1: full rollover per profile, then a round and data in the new session -----
  for (const prof of [3, 4, 5, 6]) {
    const P = `[IC-PILOT-${prof}] `;
    const { g, A, Bs, session } = setup(prof);
    const oldA = A.dev;
    const h = call(A, { op: 'hand_over' });
    check(`${P}hand_over: ticket of ${g.dataFrame} bytes under key 11, Alice's old session closed`,
      !!h.ticket && h.ticket.length === 2 * g.dataFrame && Buffer.from(h.ticket, 'hex').readUInt32BE(0) === 11 &&
      same(call(A, { op: 'session' }), { session, state: 'closed' }) && same(oldA.keyNames(), [12, 13, 14, 15]));
    check(`${P}hand_over again returns the same ticket`, same(call(A, { op: 'hand_over' }), h));
    check(`${P}round and data steps in the closed session are errors`,
      !!call(A, { op: 'start', name: 16, entropy: H(crypto.randomBytes(g.entropy)) }).error &&
      !!call(A, { op: 'send_data', name: 12, message: H(crypto.randomBytes(B)) }).error &&
      same(oldA.keyNames(), [12, 13, 14, 15]));
    const oldB = Bs.dev;
    const t = call(Bs, { op: 'take_over', ticket: h.ticket });
    check(`${P}take_over: receipt of ${g.receiptLen} bytes, same new label, Bob's new session open`,
      !!t.receipt && t.receipt.length === 2 * g.receiptLen && t.new_session === h.new_session &&
      same(call(Bs, { op: 'session' }), { session: h.new_session, state: 'open' }) &&
      same(call(Bs, { op: 'masks' }).masks, [8, 9, 10, 11, 12, 13, 14, 15]) && same(call(Bs, { op: 'keys' }).keys, []));
    const expectedLabel = nextLabel(Buffer.from(session, 'hex'), [8, 9, 10]).toString('hex');
    check(`${P}new label is SHA-256 of the identifiers of keys 8, 9, 10`, h.new_session === expectedLabel);
    {
      const again = oldB.takeOver(Buffer.from(h.ticket, 'hex'));
      check(`${P}Bob's old store, given any ticket after its transition, returns the same receipt`,
        !!again.receipt && H(again.receipt) === t.receipt && oldB.closed);
    }
    {
      const before = snap(Bs.dev);
      check(`${P}take_over asked again is a ticket of the new session: no key 11 there, refused, nothing spent`,
        same(call(Bs, { op: 'take_over', ticket: h.ticket }), { receipt: null, final: false }) && snap(Bs.dev) === before);
    }
    const o = call(A, { op: 'open', receipt: t.receipt, old_session: session });
    check(`${P}open with Bob's receipt opens Alice's new session`,
      same(o, { opened: true }) && same(call(A, { op: 'session' }), { session: h.new_session, state: 'open' }));
    check(`${P}both new sessions hold the same input`,
      A.dev.dataKey.equals(Bs.dev.dataKey) && A.dev.roundKey.equals(Bs.dev.roundKey) &&
      same([...A.dev.masks.values()].map(H), [...Bs.dev.masks.values()].map(H)));
    check(`${P}a round and a data frame in the new session`, roundVia(A, Bs, 8, g) && dataVia(A, Bs, 8));
    check(`${P}open and hand_over_again after the opening are errors`,
      !!call(A, { op: 'open', receipt: t.receipt, old_session: session }).error && !!call(A, { op: 'hand_over_again' }).error);
    // Chained rollover: the new session rolls over again on both sides (item: section 11).
    for (let n = 9; n < 16; n++) roundVia(A, Bs, n, g);
    {
      const beforeB = snap(Bs.dev);
      const stale = call(Bs, { op: 'take_over', ticket: h.ticket }); // first-session ticket, carrier 11
      check(`${P}a ticket of the earlier session is a wrong-tag frame in the later one: refused, spends key 11 only`,
        same(stale, { receipt: null, final: false }) && !Bs.dev.keys.has(11) &&
        same(Bs.dev.keyNames(), JSON.parse(beforeB)[1].filter(n => n !== 11)));
      const h2 = call(A, { op: 'hand_over' });
      check(`${P}second hand_over in the new session names 9, 10, 11 (Alice still holds 11) and seals under 12`,
        !!h2.ticket && Buffer.from(h2.ticket, 'hex').readUInt32BE(0) === 12 &&
        h2.new_session === H(nextLabel(Buffer.from(h.new_session, 'hex'), [9, 10, 11])));
      const t2 = call(Bs, { op: 'take_over', ticket: h2.ticket });
      check(`${P}Bob refuses it as final (he lost key 11 to the stale ticket)`, same(t2, { receipt: null, final: true }));
    }
    {
      // A clean chain: third session from the second, through both processes.
      const { A: A3, Bs: B3, session: s3 } = setup(prof);
      const ha = call(A3, { op: 'hand_over' });
      const ta = call(B3, { op: 'take_over', ticket: ha.ticket });
      call(A3, { op: 'open', receipt: ta.receipt, old_session: s3 });
      for (let n = 8; n < 16; n++) roundVia(A3, B3, n, g);
      const hb = call(A3, { op: 'hand_over' });
      const tb = call(B3, { op: 'take_over', ticket: hb.ticket });
      const ob = call(A3, { op: 'open', receipt: tb.receipt, old_session: ha.new_session });
      check(`${P}chained rollover: Bob takes the ticket of the second session, Alice opens the third`,
        !!tb.receipt && tb.receipt !== ta.receipt && tb.new_session === hb.new_session && same(ob, { opened: true }) &&
        same(call(B3, { op: 'session' }), { session: hb.new_session, state: 'open' }) &&
        roundVia(A3, B3, 8, g) && dataVia(A3, B3, 8));
    }
  }

  // ----- section 13.1: the worked example of the new label -----
  check('new label of a1a2a3a4a5a6a7a8 with names 8, 9, 10 is b8d645b55bfd4067',
    H(nextLabel(Buffer.from('a1a2a3a4a5a6a7a8', 'hex'), [8, 9, 10])) === 'b8d645b55bfd4067');

  // ----- section 13.1: refusals -----
  for (const prof of [3, 4, 5, 6]) {
    const P = `[IC-PILOT-${prof}] `;
    // Wrong role, wrong mode, nothing to wait for, too few keys.
    {
      const { A, Bs } = setup(prof, 'alice-to-bob', 3);
      const ba = snap(A.dev), bb = snap(Bs.dev);
      check(`${P}hand_over with c keys only: ticket null, nothing spent`,
        same(call(A, { op: 'hand_over' }), { ticket: null }) && snap(A.dev) === ba);
      check(`${P}hand_over of Bob, take_over of Alice, hand_over_again before hand_over, open with nothing waiting: errors`,
        !!call(Bs, { op: 'hand_over' }).error && !!call(A, { op: 'take_over', ticket: '00'.repeat(geometry(prof).dataFrame) }).error &&
        !!call(A, { op: 'hand_over_again' }).error &&
        !!call(A, { op: 'open', receipt: '00'.repeat(geometry(prof).receiptLen), old_session: '00'.repeat(8) }).error &&
        snap(A.dev) === ba && snap(Bs.dev) === bb);
      const { A: A2, Bs: B2 } = setup(prof, 'parity', 5);
      check(`${P}hand_over and take_over are errors in mode parity`,
        !!call(A2, { op: 'hand_over' }).error && !!call(B2, { op: 'take_over', ticket: '00'.repeat(geometry(prof).dataFrame) }).error);
    }
    // Changed ticket; ticket sealed again and then taken.
    {
      const { g, A, Bs, session } = setup(prof);
      const h = call(A, { op: 'hand_over' });
      const beforeShort = snap(Bs.dev);
      check(`${P}ticket of the wrong length: error, nothing changes`,
        !!call(Bs, { op: 'take_over', ticket: h.ticket.slice(2) }).error && snap(Bs.dev) === beforeShort);
      {
        const before = snap(Bs.dev);
        const under = n => H(Buffer.concat([u32(n), Buffer.from(h.ticket, 'hex').subarray(4)]));
        const rs = [77, 2 ** 31, 0xffffffff].map(n => call(Bs, { op: 'take_over', ticket: under(n) }));
        check(`${P}a ticket under an unknown name (77, 2^31, 2^32-1) is refused as a ticket and spends nothing`,
          rs.every(r => same(r, { receipt: null, final: false })) && snap(Bs.dev) === before);
        const rr = [0, 5, 7].map(n => call(Bs, { op: 'take_over', ticket: under(n) }));
        check(`${P}a ticket under a reserved name (0, 5, 7) is a format error and changes nothing`,
          rr.every(r => !!r.error) && snap(Bs.dev) === before);
      }
      const r1 = call(Bs, { op: 'take_over', ticket: flipHex(h.ticket, 300) });
      check(`${P}changed ticket refused (final false); only the carrying key 11 spent; Bob stays open`,
        same(r1, { receipt: null, final: false }) && same(Bs.dev.keyNames(), [8, 9, 10, 12, 13, 14, 15]) &&
        same(call(Bs, { op: 'session' }), { session, state: 'open' }));
      const r1b = call(Bs, { op: 'take_over', ticket: h.ticket });
      check(`${P}the genuine ticket after its carrier was spent is refused, nothing more spent`,
        same(r1b, { receipt: null, final: false }) && same(Bs.dev.keyNames(), [8, 9, 10, 12, 13, 14, 15]));
      const h2 = call(A, { op: 'hand_over_again' });
      check(`${P}hand_over_again seals the same ticket under key 12`,
        !!h2.ticket && Buffer.from(h2.ticket, 'hex').readUInt32BE(0) === 12 && same(A.dev.keyNames(), [13, 14, 15]) &&
        same(call(A, { op: 'hand_over' }), { ticket: h2.ticket, new_session: h.new_session }));
      const t2 = call(Bs, { op: 'take_over', ticket: h2.ticket });
      check(`${P}the ticket sealed again is taken`, !!t2.receipt && t2.new_session === h.new_session);
      // Wrong receipt, receipt of another length, another old session.
      const w1 = call(A, { op: 'open', receipt: flipHex(t2.receipt, 0), old_session: session });
      check(`${P}a changed receipt uses one check`, same(w1, { opened: false, checks_left: 7 }));
      check(`${P}a receipt of another length is malformed and uses no check`,
        !!call(A, { op: 'open', receipt: t2.receipt + '00', old_session: session }).error &&
        !!call(A, { op: 'open', receipt: t2.receipt.slice(2), old_session: session }).error);
      check(`${P}a receipt for another old session is malformed and uses no check`,
        !!call(A, { op: 'open', receipt: t2.receipt, old_session: flipHex(session, 0) }).error);
      const w2 = call(A, { op: 'open', receipt: flipHex(t2.receipt, g.receiptLen - 1, 0x80), old_session: session });
      check(`${P}checks left counts only wrong receipts`, same(w2, { opened: false, checks_left: 6 }));
      check(`${P}the right receipt then opens`, same(call(A, { op: 'open', receipt: t2.receipt, old_session: session }), { opened: true }) &&
        roundVia(A, Bs, 8, g) && dataVia(A, Bs, 8));
    }
    // A ticket that names a key Bob lacks.
    {
      const { g, A, Bs, session } = setup(prof);
      // A frame under the named key 9 delivered to Bob first spends his copy.
      const junk = Buffer.concat([u32(9), crypto.randomBytes(B + g.t)]);
      call(Bs, { op: 'receive_data', frame: H(junk) });
      const h = call(A, { op: 'hand_over' });
      const r = call(Bs, { op: 'take_over', ticket: h.ticket });
      check(`${P}a ticket naming a key Bob lacks: refused, final true, only the carrier spent, Bob open`,
        same(r, { receipt: null, final: true }) && same(Bs.dev.keyNames(), [8, 10, 12, 13, 14, 15]) &&
        same(call(Bs, { op: 'session' }), { session, state: 'open' }));
      const h2 = call(A, { op: 'hand_over_again' });
      check(`${P}the same ticket sealed again is refused as final too`,
        same(call(Bs, { op: 'take_over', ticket: h2.ticket }), { receipt: null, final: true }));
    }
    // Eight wrong receipts give the new session up.
    {
      const { g, A, Bs, session } = setup(prof);
      const h = call(A, { op: 'hand_over' });
      const t = call(Bs, { op: 'take_over', ticket: h.ticket });
      const lefts = [];
      for (let k = 0; k < 8; k++) lefts.push(call(A, { op: 'open', receipt: flipHex(t.receipt, k), old_session: session }).checks_left);
      check(`${P}eight wrong receipts: checks left 7..0`, same(lefts, [7, 6, 5, 4, 3, 2, 1, 0]));
      check(`${P}after the eighth, open (even the right receipt), hand_over and hand_over_again are errors`,
        !!call(A, { op: 'open', receipt: t.receipt, old_session: session }).error &&
        !!call(A, { op: 'hand_over_again' }).error && !!call(A, { op: 'hand_over' }).error &&
        same(call(A, { op: 'session' }), { session, state: 'closed' }) && g.receiptLen > 0);
    }
  }

  console.log(failed === 0 ? `ALL PASS (${passed})` : `${failed} FAILED, ${passed} passed`);
  process.exit(failed === 0 ? 0 : 1);
}

// ---------- main ----------
if (require.main === module) {
  const cmd = process.argv[2];
  if (cmd === 'vectors') vectors(process.argv[3]);
  else if (cmd === 'serve') serve();
  else if (cmd === 'selftest') selftest();
  else { process.stderr.write('usage: node ic3.js vectors [3|4|5|6] | serve | selftest\n'); process.exit(2); }
}

module.exports = { T, Device, geometry, handle, newState, rolloverCut, receiptOf };
