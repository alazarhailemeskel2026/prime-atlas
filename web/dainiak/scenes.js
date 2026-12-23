// Prime Atlas · Dainiak’s conjecture · the pictures of the proof
// Every light is computed from the construction in the paper. Nothing is drawn by hand.
import {CAPACITY, clamp, lerp, smooth} from '../world/engine.js';
import * as M from '../world/math.js';
import * as F from '../world/forms.js';
import {Graph, Scene, FOV, fit} from '../world/scenes.js';

const {COUNT, fmt} = M, {C, Cloud, Strokes} = F, TAU = Math.PI * 2, {sin, cos, sqrt, min, max, floor, log10, exp, abs} = Math;
const mix = (a, b, t) => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t], frac = x => x - floor(x), GOLDEN = .6180339887498949, SILVER = .7548776662466927;
const ball = m => { const y = 1 - 2 * frac(m * GOLDEN + .31), a = TAU * frac(m * SILVER), r = sqrt(max(0, 1 - y * y)); return [r * cos(a), y, r * sin(a)]; };       // even directions on a sphere

// ==== The graph itself: the opening, the workbench and “one side decides everything”.
export class Net extends Graph {
  build() { this.light = [1, 1, 1]; this.want = [1, 1, 1]; this.over = -1; super.build(); }
  make() { super.make(); this.g.ring = this.light; }
  number(n) { this.n = n; if (this.options.target) return; super.number(n); if (this.act && this.act.variant !== 'open') this.pick(this.part(.618)); }   // a graph you built yourself stays
  at(p, variant) {
    this.p = p; const top = variant === 'side', k = this.g.G.k; this.want = top ? [1.35, .9, .5] : [1, 1, 1];
    if (variant === 'open') { if (this.options.target) this.aim(null); super.at(p); }
    // Ten different sets, one after another. The bottom ring waits a moment, then follows.
    else if (top && this.scrub !== false) { const i = BigInt(min(9, floor(p * 10))), r = 1n + (i * (k * 618033988749895n / 1000000000000000n) + k / 3n) % k; if (r !== this.rank) { this.g.wait = .55; this.pick(r); } }
  }
  // Switch one vertex of the workbench. Returns how many upright pairs changed.
  toggle(v) { const {G} = this.g, was = this.g.chosen, n = G.n; this.pick(G.flip(this.rank, v % n)); let moved = 0; for (let i = 0; i < n; i++) if (was[i] !== this.g.chosen[i]) moved++; return moved; }
  // The vertex under the pointer, or the one named in the panel, lights its edges.
  hot(i) { this.hover(i < 0 ? -1 : this.vertex(i)); }
  hover(v) { this.over = v; }
  step(dt, now) {
    const g = this.g, to = this.over >= 0 ? 1 : 0; if (now) g.wait = 0; let busy = super.step(dt, now);
    for (let i = 0; i < 3; i++) { const d = this.want[i] - this.light[i]; if (abs(d) > .003) { this.light[i] += d * (now ? 1 : 1 - exp(-dt * 5)); this.dirty = busy = true; } }
    if (to) g.near = this.over; const d = to - g.dim; if (abs(d) > .004) { g.dim += d * (now ? 1 : 1 - exp(-dt * 10)); this.dirty = busy = true; } else if (d) { g.dim = to; if (!to) g.near = -1; this.dirty = true; }
    return busy;
  }
  pose(p, v, variant) {
    if (variant === 'lab') return {yaw: .9 + p * .35, pitch: .3, dist: fit(1.12, .98, v), fov: FOV};
    if (variant === 'side') return {yaw: 1.25 + p * .7, pitch: lerp(.52, .34, smooth(p)), dist: fit(1.12, 1.02, v), ty: .04, fov: FOV};
    return {yaw: .25 + p * .65, pitch: .3 - p * .04, dist: fit(1.16, 1.0, v), fov: FOV};
  }
}

// ==== Powers of two: fourteen separate edges give 2^14 sets. One end of each edge is chosen, like a binary digit.
export const DIGITS = 14;
export class Edges extends Graph {
  get lines() { return 'edges'; }
  graph() { return F.graph(M.separate(DIGITS), 1, {ball: 1.7, place: (i, n, top) => { const u = 1 - 2 * i / (n - 1); return [1.42 * u, top ? .86 : -.62, -.34 * u * u]; }}); }
  number(n) { this.n = n; this.at(this.p); }
  // The digits of your number are set one after another, from the left.
  at(p) { this.p = p; if (this.scrub === false) return; let v = 0; for (let j = 0; j < DIGITS; j++) if (p > .08 + .045 * (DIGITS - 1 - j)) v |= this.n & 1 << j; this.pick(v + 1); }
  get spelled() { return this.set - 1; }
  toggle(v) { this.scrub = false; this.pick(this.g.G.flip(this.rank, v % DIGITS)); }
  tags() { const {place, chosen} = this.g; return Array.from({length: DIGITS}, (_, j) => { const one = chosen[DIGITS + j], [x, , z] = place[j]; return {key: 'd' + j, cls: 'tick digit' + (one ? ' gold' : ''), text: one ? '1' : '0', at: [x, -.93, z]}; }); }
  tell(i) { const {kind, hot} = this.g; return i < 0 || kind[i] > 1 ? '' : kind[i] ? `The edge for ${fmt(2 ** hot[i])}. Every set takes exactly one of its ends.` : `Digit for ${fmt(2 ** (hot[i] % DIGITS))}. Select it to switch ends.`; }
  pose(p, v) { return {yaw: lerp(-.32, .16, smooth(p)), pitch: lerp(.18, .08, p), dist: fit(1.56, 1.12, v), ty: -.02, fov: FOV}; }
  look() { return {...super.look(), blur: 2.4}; }
}
// ==== Doubling and adding one (Lemma 3). Every light is one ideal of the order built so far.
// Each new isolated point splits all of them in two. A new greatest point adds the full set once more, in gold.
export class Tree extends Scene {
  build() { this.count = CAPACITY; this.adopt(new Cloud()); this.number(this.n); }
  number(n) {
    this.n = n; const h = floor(Math.log2(n)), cloud = this.cloud, lines = new Strokes(), low = -.98, step = h ? 1.92 / h : 0, q = .485; let at = 0, prev = [{x: 0, z: 0}], full = 0, points = 0, left = 0, right = 0;
    this.h = h; this.rows = [{count: 1, bit: 1, y: low}]; const row = this.row = new Uint8Array(CAPACITY).fill(99), glow = this.glow = new Float32Array(CAPACITY), tone = i => mix(C.sky, C.teal, h ? i / h : 1);
    const put = (d, i, gold) => { const last = i === h; row[at] = i; glow[at] = gold ? 1.5 : last ? .95 : .5; cloud.put(at++, d.x, low + i * step, d.z, gold || !i ? .018 : last ? .0125 : .008, gold ? C.gold : tone(i), 0); };
    put(prev[0], 0, false); let s = .5;
    for (let i = 1; i <= h; i++) {
      const next = [], along = i % 2 ? 'x' : 'z', c = tone(i), y0 = low + (i - 1) * step, y1 = low + i * step, thin = prev.length < 600; points++;
      for (let k = 0; k < prev.length; k++) for (const w of [-1, 1]) { const d = {...prev[k]}, top = k === full && w > 0; d[along] += w * s; next.push(d); left = min(left, d.x); right = max(right, d.x); if (thin) lines.seg([prev[k].x, y0, prev[k].z], [d.x, y1, d.z], top ? C.gold : c, (top ? .8 : .42) / (1 + prev.length / 130), top ? 1.6 : 1, i / h); }
      full = full * 2 + 1; const bit = n >> (h - i) & 1;
      if (bit) { points++; const f = next[full], g = {x: f.x + s * .9, z: f.z + s * .9}; right = max(right, g.x); lines.seg([f.x, y1, f.z], [g.x, y1, g.z], C.gold, .9, 1.6, i / h); full = next.length; next.push(g); }
      next.forEach((d, k) => put(d, i, bit && k === full)); this.rows.push({count: next.length, bit, y: y1}); prev = next; if (i % 2 === 0) s *= q;
    }
    if (this.rows.at(-1).count !== n) throw Error('Check failed: leaves of the tree');
    this.points = points; this.used = at; this.mid = (left + right) / 2; this.half = max(.6, (right - left) / 2); for (; at < CAPACITY; at++) cloud.put(at, 0, 0, 0, 0, C.dim, 0);
    this.world.setLines('tree', lines.data); this.shown = -1; this.send(1, 128); this.at(this.p);
  }
  get front() { return clamp(.06 + this.p * 1.25, 0, 1) * this.h; }
  get level() { return Math.round(this.front); }                              // the last complete row
  at(p) { this.p = p; const f = this.front; if (f === this.shown || !this.row) return; this.shown = f; const K = this.cloud.col; for (let i = 0; i < this.used; i++) K[i * 4 + 3] = min(255, this.glow[i] * 63.75 * smooth(f - this.row[i] + 1)); this.send(2, 128); }
  tags() { const i = this.level, r = this.rows[i]; return [{key: 'top', cls: 'tick grown' + (i === this.h ? ' you' : r.bit && i ? ' gold' : ''), text: fmt(r.count), at: [this.mid, r.y + .15, 0]}]; }
  pose(p, v) { const e = smooth(p); return {yaw: lerp(.3, .04, e), pitch: lerp(.1, .42, e), dist: fit(this.half * 1.42 + .1, 1.24, v), tx: this.mid, ty: .02, fov: FOV}; }
  look() { return {lines: [{name: 'tree', alpha: 1, draw: this.h ? this.front / this.h : 1, step: 1 / max(1, this.h)}], blur: 2.2, glow: .2, gain: 1.1, fog: .16, mark: -1}; }
  tell(i) { if (i < 0 || i >= this.used) return ''; const k = this.row[i]; return k ? `One of ${fmt(this.rows[k].count)} ideals after ${k + 1} digits` : 'The only ideal of the empty order'; }
}

// ==== The square (Lemma 2) for W = 4. Sixteen switches, one for each entry of the binary matrix.
// An entry decides which of two controls the data point of its row lies under. Turning it on adds that power of two to the number of ideals, modulo 65,536.
const W = 4, SIDE = .4, X = j => (j - 1.5) * SIDE * 1.08, Z = t => (1.5 - t) * SIDE * 1.08, FULL = 65536n;
export class Square extends Scene {
  build() {
    this.rows = [0, 0, 0, 0]; this.level = new Float32Array(16); this.zero = M.core([0, 0, 0, 0]); this.near = -1; this.adopt(new Cloud()); const L = new Strokes();
    // Points 0 to 7,167 run along the sixteen relations, the next 7,680 make the switches, the rest the points of the order.
    this.part = new Uint8Array(COUNT); this.own = new Uint8Array(COUNT); this.lane = new Float32Array(COUNT); this.dir = Array.from({length: COUNT}, (_, m) => ball(m));
    this.ends = [...Array.from({length: W}, (_, t) => [-1.12, -.3, Z(t), C.teal]), ...Array.from({length: 2 * W}, (_, i) => [X(i >> 1), i & 1 ? .62 : .12, -1.12, C.teal])];
    for (let m = 0; m < COUNT; m++) { if (m < 7168) { this.own[m] = m % 16; this.lane[m] = (floor(m / 16) + frac(m * GOLDEN)) / 448; } else if (m < 14848) { this.part[m] = 1; this.own[m] = m % 16; this.lane[m] = frac(m * SILVER); } else { this.part[m] = 2; this.own[m] = m % this.ends.length; this.lane[m] = frac(m * SILVER); } }
    for (let t = 0; t < W; t++) L.seg([-1.12, -.3, Z(t)], [X(3) + .3, -.12, Z(t)], C.dim, .5, 1); for (let j = 0; j < W; j++) L.seg([X(j), -.12, Z(0) + .3], [X(j), -.12, -.9], C.dim, .5, 1);
    this.world.setLines('square', L.data); this.clock = 0; this.write(0, true);
  }
  get bits() { return this.rows.reduce((s, r, t) => s | r << W * t, 0); }
  // The number of ideals and its remainder, counted afresh each time.
  tally() { if (this.known !== this.bits) { this.known = this.bits; this.ideals = M.core(this.rows); this.rest = Number(this.ideals % FULL); if ((this.zero + BigInt(this.bits)) % FULL !== BigInt(this.rest)) throw Error('Check failed: Lemma 2'); } return this; }
  write(bits, now) { this.rows = this.rows.map((_, t) => bits >> W * t & 15); if (now) for (let i = 0; i < 16; i++) this.level[i] = bits >> i & 1; this.dirty = true; }
  flip(i) { this.scrub = false; this.write(this.bits ^ 1 << i); }
  // The switches that make the count end in v, modulo 65,536.
  spell(v) { return Number(((BigInt(v) - this.zero) % FULL + FULL) % FULL); }
  at(p) { this.p = p; if (this.scrub === false) return; const all = this.spell(this.n), on = Array.from({length: 16}, (_, i) => i).filter(i => all >> i & 1); this.write(on.slice(0, floor(clamp((p - .1) / .62, 0, 1) * on.length)).reduce((s, i) => s | 1 << i, 0)); }
  number(n) { this.n = n; this.at(this.p); }
  step(dt, now) { let busy = false; const b = this.bits; for (let i = 0; i < 16; i++) { const d = (b >> i & 1) - this.level[i]; if (abs(d) > .004) { this.level[i] += d * (now ? 1 : 1 - exp(-dt * 9)); this.dirty = busy = true; } else this.level[i] = b >> i & 1; } return busy; }
  frame(time, dt) { this.clock += dt; this.dirty = true; return true; }
  // From the data point of row t along the row, round the crossing, and up to one of the two controls of column j.
  wire(i, u) {
    const t = i >> 2, j = i & 3, e = this.level[i], x = X(j), z = Z(t), off = (j - 1.5) * .018, end = lerp(.62, .12, e);
    if (u < .42) { const w = u / .42; return [lerp(-1.12, x, w), lerp(-.3, -.02, smooth(w)) + off, z + off]; }
    const w = (u - .42) / .58; return [x + off, lerp(-.02, end, w * w * (3 - 2 * w)) + off, lerp(z, -1.12, w)];
  }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, t = this.clock;
    for (let m = 0; m < COUNT; m++) {
      const o = m * 4, i = this.own[m], d = this.dir[m]; let p, c, g, s;
      if (!this.part[m]) { const e = this.level[i], u = frac(this.lane[m] + t * .035); p = this.wire(i, u); c = mix(C.sky, C.gold, e); g = lerp(.3, .85, e) * (.35 + .65 * sin(Math.PI * min(1, u * 1.02))); s = .0058; }
      else if (this.part[m] === 1) { const e = this.level[i], r = lerp(.05, .092, e) * (.55 + .45 * this.lane[m]) * (i === this.near ? 1.22 : 1), a = t * .5 + this.lane[m] * 6, cs = cos(a), sn = sin(a); p = [X(i & 3) + (d[0] * cs - d[2] * sn) * r, -.02 + d[1] * r, Z(i >> 2) + (d[0] * sn + d[2] * cs) * r]; c = mix(C.blue, C.gold, e); g = lerp(.4, 1.25, e); s = lerp(.0066, .0088, e); }
      else { const q = this.ends[i], r = .05 * (.5 + .5 * this.lane[m]); p = [q[0] + d[0] * r, q[1] + d[1] * r, q[2] + d[2] * r]; c = q[3]; g = .8; s = .0078; }
      P[o] = p[0]; P[o + 1] = p[1]; P[o + 2] = p[2]; P[o + 3] = s; K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, g * 63.75);
    }
    this.send();
  }
  switchAt(i) { return i >= 7168 && i < 14848 ? this.own[i] : -1; }
  hot(i) { const s = i < 0 ? -1 : this.switchAt(i); if (s !== this.near) { this.near = s; this.dirty = true; } }
  tags() { return Array.from({length: 16}, (_, i) => ({key: 's' + i, cls: 'under small' + (this.rows[i >> 2] >> (i & 3) & 1 ? ' gold' : ''), text: fmt(2 ** i), at: [X(i & 3), -.13, Z(i >> 2)]})); }
  tell(i) {
    if (i < 0) return ''; const s = this.own[i], on = this.rows[s >> 2] >> (s & 3) & 1;
    if (this.part[i] < 2) return this.part[i] ? `Switch for ${fmt(2 ** s)}, ${on ? 'on' : 'off'}` : `From the switch for ${fmt(2 ** s)} to its ${on ? 'lower' : 'upper'} control`;
    return s < W ? `Row ${s + 1}, with the switches for ${fmt(2 ** (4 * s))} to ${fmt(2 ** (4 * s + 3))}` : `${s - W & 1 ? 'Upper' : 'Lower'} control of column ${(s - W >> 1) + 1}`;
  }
  pose(p, v) { return {yaw: lerp(.52, .3, smooth(p)), pitch: lerp(.62, .78, p), dist: fit(1.3, 1.16, v), tx: -.08, ty: .02, tz: -.12, fov: FOV}; }
  look() { return {lines: [{name: 'square', alpha: 1}], blur: 2.4, glow: .19, mark: -1}; }
}

// ==== The two bounds of Theorem 1 divided by 2 log₂ k. Along the axis log₂ k grows from 4 to 1,000,000.
// For every k with y = ⌊log₂ k⌋ the minimum divided by 2 log₂ k lies between 1, the gold tube, and upper(y), the teal horn.
const FROM = log10(4), TO = 6, DEEP = 1.5, UNIT = .17, NEAR = 1, FAR = 5.55;
export const upper = y => (2 * y + 32 * floor(sqrt(y)) + 28) / (2 * y);
export class Horn extends Scene {
  build() {
    const out = new Cloud(), L = new Strokes(), wall = 10400, ring = (y, r, c, a) => { const z = this.z(y); L.path(Array.from({length: 96}, (_, i) => [r * UNIT * cos(TAU * i / 96), r * UNIT * sin(TAU * i / 96), z]), c, a, 1.2, true); };
    for (let m = 0; m < COUNT; m++) {
      const horn = m < wall, i = horn ? m : m - wall, all = horn ? wall : COUNT - wall, u = (i + .5) / all, s = lerp(FROM, TO, horn ? sqrt(u) * .55 + u * .45 : u), y = floor(10 ** s), a = TAU * frac(i * GOLDEN), r = (horn ? upper(y) : 1) * UNIT, q = (s - FROM) / (TO - FROM);
      out.put(m, r * cos(a), r * sin(a), this.z(y), horn ? lerp(.0125, .0062, q) : .0058, horn ? mix(C.sky, C.teal, q) : C.gold, horn ? .62 : .7);
    }
    this.adopt(out.fold()); this.wall = wall; for (const y of [10, 100, 1000, 10000, 100000, 1000000]) { ring(y, upper(y), C.teal, .55); ring(y, 1, C.gold, .8); }
    this.world.setLines('horn', L.data); this.number(this.n);
  }
  z(y) { return -(log10(y) - FROM) * DEEP; }
  // The graph built for your number, between the two walls.
  number(n) {
    const o = n * 4, {pos, col} = this.cloud; this.n = n; if (this.old) { pos.set(this.old.pos, this.old.at); col.set(this.old.col, this.old.at); } this.old = {at: o, pos: pos.slice(o, o + 4), col: col.slice(o, o + 4)}; this.mine = null;
    if (n > 15) { const y = Math.log2(n), v = 2 * M.dainiak(n).n, r = v / (2 * y); this.mine = {y, v, r, at: [-r * UNIT * .8, r * UNIT * .6, this.z(y)]}; this.cloud.put(n, ...this.mine.at, .013, C.white, 1); } this.send(3);
  }
  get y() { return 10 ** lerp(NEAR, FAR, smooth((this.p - .3) / .66)); }                      // log₂ k where the camera is
  pose(p, v) {
    const turn = smooth((p - .2) / .32), fly = smooth((p - .3) / .66), far = fit(3.3, 1.75, v);        // first the whole horn from the side, then into it
    return {yaw: lerp(1.1, .012, turn), pitch: lerp(.22, .008, turn), dist: lerp(far, 1.35, fly), tz: lerp(-3.1, this.z(this.y), fly), fov: lerp(FOV, .78, fly), sx: lerp(v.sx, v.sx * .9, fly)};
  }
  look(p) { return {lines: [{name: 'horn', alpha: 1}], fog: .13, blur: 1.6, glow: .2, gain: 1.15, shadeText: lerp(.7, 1.24, smooth((p - .5) / .4)), mark: this.mine ? this.n : -1, markGrow: 3.6}; }
  tags(p) {
    const RINGS = [10, 100, 1000, 10000, 100000, 1000000], few = this.act?.view.tall, name = y => 'log<sub>2</sub> <i>k</i> = ' + fmt(y), tag = (y, i) => ({key: 'y' + y, cls: 'tick teal', html: i ? fmt(y) : name(y), at: [0, upper(y) * UNIT + .1, this.z(y)]});
    if (p > .34) { const eye = this.z(this.y) + 1.35, next = RINGS.find(y => this.z(y) < eye - .75); return next ? [{...tag(next), cls: 'tick plate', html: name(next)}] : []; }
    const out = (few ? [10, 100, 1000, 1000000] : RINGS).map(tag); if (this.mine) out.push({key: 'you', cls: 'you', text: fmt(this.n), at: this.mine.at}); return out; }
  tell(i) {
    if (i < 0) return ''; if (i === this.n && this.mine) return `The graph built for ${fmt(this.n)}: ${this.mine.v} vertices, ${this.mine.r.toFixed(2)} times 2 log₂ k`;
    const y = Math.round(10 ** (FROM - this.cloud.pos[i * 4 + 2] / DEEP)); return i < this.wall ? `log₂ k = ${fmt(y)}: at most ${(Math.ceil(upper(y) * 1000 - 1e-9) / 1000).toFixed(3)} times 2 log₂ k` : 'Never fewer than 2 log₂ k vertices';
  }
}