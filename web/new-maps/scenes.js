// Prime Atlas · One more prime · the pictures
// Every light is one of the 12,957 sets of four primes in sets.json, or one remainder, cell or line counted from them. Nothing is drawn by hand.
import {clamp, lerp, smooth} from '../world/engine.js';
import * as M from '../world/math.js';
import {C, Cloud, Strokes, hex} from '../world/forms.js';
import {Scene, FOV, fit, product} from '../world/scenes.js';
import {motion} from '../world/stage.js';

const {COUNT, fmt, gcd} = M, TAU = Math.PI * 2, {sin, cos, sqrt, min, max, floor, abs, exp, log, cbrt} = Math;
const mix = (a, b, t) => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t], frac = x => x - floor(x), GOLDEN = .6180339887498949;
const calm = ms => motion.reduced ? 0 : ms;
const range = n => Array.from({length: n}, (_, i) => i);
export const GREY = hex('#6f8fb4');                                          // stopped by 5 or 7
// Direction number k. However many there are, they spread evenly over the sphere.
const ball = k => { const y = 1 - 2 * frac((k + .5) * .7548776662466927), a = TAU * frac((k + .5) * .5698402909980532), r = sqrt(max(0, 1 - y * y)); return [r * cos(a), y, r * sin(a)]; };
const between = (p, q, t) => { const out = {}; for (const k in p) out[k] = k === 'dist' ? exp(lerp(log(p.dist), log(q.dist), t)) : lerp(p[k], q[k] ?? 0, t); return out; };

// ==== The data
export const LIMIT = 100000000, OFFSETS = [0, 58, 64, 70, 82], FOUR = [0, 64, 70, 82];
export const allowed = (m, offs) => range(m).filter(x => offs.every(h => gcd(x + h, m) === 1));
export const STRANDS = allowed(210, FOUR), OPEN = allowed(210, OFFSETS);                       // the eight remainders, and the three that stay open
export const AXES = [[210, 11, 13].map(m => allowed(m, OFFSETS)), [210, 11, 13].map(m => allowed(m, FOUR))];   // as on the old page: 0 five primes, 1 four primes
// Primes up to 10,000: enough to factor every number up to 100,000,082.
export const SMALL = (() => { const s = new Uint8Array(10001), out = []; for (let i = 2; i <= 10000; i++) if (!s[i]) { out.push(i); for (let j = i * i; j <= 10000; j += i) s[j] = 1; } return out; })();
export const least = n => { for (const q of SMALL) { if (q * q > n) return 0; if (n % q === 0) return q; } return 0; };      // 0 when n is prime
export const isPrime = n => n > 1 && least(n) === 0;
export const FILTERS = [f => true, f => f === 0, f => f === 0 || f > 7, f => f === 0 || f > 11, f => f === 0 || f > 13, f => f === 5 || f === 7];
export const D = {N: 0};

// The page rebuilds every p from the steps and checks the least factor of every p + 58 before it shows anything.
export function read(data) {
  if (data?.limit !== LIMIT || String(data.offsets) !== String(OFFSETS) || !Array.isArray(data.step) || !Array.isArray(data.least) || data.step.length !== data.count || data.least.length !== data.count) throw Error('Unexpected set data');
  const N = data.count, p = new Int32Array(N), f = new Uint16Array(N), j = new Uint8Array(N), m11 = new Uint8Array(N), m13 = new Uint8Array(N); let at = 0, five = 0;
  for (let i = 0; i < N; i++) {
    const s = data.step[i], q = data.least[i]; if (!Number.isSafeInteger(s) || s <= 0 || !Number.isInteger(q) || q < 0) throw Error('Unexpected step');
    at += s; const r = STRANDS.indexOf(at % 210); if (at <= 7 || at > LIMIT || r < 0) throw Error('Unexpected start ' + at);
    if (least(at + 58) !== q) throw Error('Wrong factor at ' + at);
    p[i] = at; f[i] = q; j[i] = r; m11[i] = at % 11; m13[i] = at % 13; if (!q) five++;
  }
  if (five !== data.five || p[N - 1] !== data.last) throw Error('Counts do not match');
  Object.assign(D, {N, p, f, j, m11, m13, five, home: new Float32Array(N * 3)});
  for (let i = 0; i < N; i++) strandAt(i, D.home, i * 3);
}
export const setOf = n => n >= 1 && n <= D.N ? n - 1 : -1;
// The first set with a start of at least p.
export const after = p => { let lo = 0, hi = D.N; while (lo < hi) { const m = (lo + hi) >> 1; if (D.p[m] < p) lo = m + 1; else hi = m; } return lo; };
export const indexOf = p => { const i = after(p); return i < D.N && D.p[i] === p ? i : -1; };
export const at58 = i => D.f[i] ? `${fmt(D.p[i] + 58)} = ${product(D.p[i] + 58)}` : `${fmt(D.p[i] + 58)}, prime`;

// ==== Eight strands. Height is p, the angle at a given height separates the remainders modulo 210, the small spread within a strand is p modulo 11.
const HIGH = 2.06, TWIST = 1.5 * Math.PI, RAD = 1.1, OUT = .075;
export function strandAt(i, out, o) {
  const t = D.p[i] / LIMIT, a = t * TWIST + TAU * D.j[i] / 8, r = RAD * (1 + (D.m11[i] - 5) * .0095 + (D.f[i] ? 0 : OUT));
  out[o] = sin(a) * r; out[o + 1] = (t - .5) * HIGH; out[o + 2] = cos(a) * r;
}
const strandTop = j => { const a = TWIST + TAU * j / 8, r = RAD * 1.16; return [sin(a) * r, HIGH / 2 + (j % 2 ? .2 : .1), cos(a) * r]; };      // neighbors at two heights, so their numbers never sit on each other
const home = i => [D.home[i * 3], D.home[i * 3 + 1], D.home[i * 3 + 2]];
const guides = (world, name, which = () => true) => {
  const s = new Strokes(); for (let j = 0; j < 8; j++) if (which(j)) s.path(range(161).map(k => { const t = k / 160, a = t * TWIST + TAU * j / 8; return [sin(a) * RAD, (t - .5) * HIGH, cos(a) * RAD]; }), OPEN.includes(STRANDS[j]) ? C.teal : C.sky, .1, 1);
  world.setLines(name, s.data);
};

export class Strands extends Scene {
  build() { this.adopt(new Cloud()); this.filter = 0; this.limit = LIMIT; this.sel = -1; this.lab = false; this.key = ''; this.lit = ''; }
  number(n) { this.n = n; }
  at(p, variant) { this.p = p; this.lab = variant === 'lab'; this.paint(0); }
  // The workbench: which sets are shown, up to which p, and the one that is selected.
  choose({filter = this.filter, limit = this.limit, sel = this.sel}, ms = 360) { this.filter = filter; this.limit = limit; this.sel = sel; this.paint(calm(ms)); }
  shown(i) { return !this.lab || D.p[i] <= this.limit && FILTERS[this.filter](D.f[i]); }
  paint(ms) {
    const key = this.lab ? `${this.filter}/${this.limit}/${this.sel}` : 'open'; if (key === this.key) return; this.key = key;
    this.repaint(() => this.write(), this.lab ? ms : 0);
    const strands = new Set(); for (let i = 0; i < D.N; i++) if (this.shown(i)) strands.add(D.j[i]); const lit = [...strands].join(); if (lit !== this.lit) { this.lit = lit; guides(this.world, 'more-strands', j => strands.has(j)); }
  }
  write() {
    const {pos: P, col: K} = this.cloud, H = D.home, lab = this.lab;
    for (let i = 0; i < D.N; i++) {
      const o = i * 4, q = D.f[i], five = !q, on = this.shown(i), chosen = lab && i === this.sel, blocked = lab && q > 0 && q <= 7, c = five ? C.gold : blocked ? GREY : C.teal;
      P[o] = H[i * 3]; P[o + 1] = H[i * 3 + 1]; P[o + 2] = H[i * 3 + 2]; P[o + 3] = on ? chosen ? .026 : five ? .0108 : .0074 : 0;
      K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = on ? min(255, (chosen ? 2.8 : five ? 1.25 : blocked ? .5 : .62) * 63.75) : 0;
    }
  }
  pose(p, v, variant) {
    const all = fit(1.56, 1.68, v);
    if (variant === 'lab') return {yaw: .55, pitch: .2, dist: all, ty: .04, fov: FOV};
    const e = smooth(p); return {yaw: lerp(-.25, .25, e), pitch: lerp(.3, .17, e), dist: all, ty: .04, fov: FOV};
  }
  look() { return {fog: .3, blur: 2.6, glow: .18, gain: 1.08, mark: setOf(this.n), markGrow: 2.6, lines: [{name: 'more-strands', alpha: 1}]}; }
  tags() {
    const out = [], few = this.act?.view.tall, me = setOf(this.n), lab = this.lab;
    STRANDS.forEach((r, j) => { if ((!few || OPEN.includes(r)) && (!lab || this.lit.split(',').includes(String(j)))) out.push({key: 's' + j, cls: 'tick' + (OPEN.includes(r) ? ' gold' : ''), text: String(r), at: strandTop(j)}); });
    if (me >= 0 && this.shown(me)) out.push({key: 'you', cls: 'you', text: fmt(this.n), at: home(me)});
    if (lab && this.sel >= 0 && this.sel !== me && this.shown(this.sel)) out.push({key: 'sel', cls: D.f[this.sel] ? 'teal' : 'gold', text: fmt(D.p[this.sel]), at: home(this.sel)});
    return out;
  }
  tell(i) { return i < 0 || i >= D.N ? '' : `Set ${fmt(i + 1)} · p = ${fmt(D.p[i])} · at +58: ${at58(i)}`; }
}

// ==== What stands in the way. Each set falls into the column of the least prime factor of p + 58. Five-prime sets stay.
// Columns stand on a logarithmic axis of primes. Sixteen lights make one layer, so a column's height is its exact count.
// Where columns of large primes would overlap, the later one steps back into a second or third row.
const FLOOR = -1.36, ROWZ = 1.42, SP = .0148, TILE = 4, LAYER = .0042, FOOT = TILE * SP + .012, LANE = FOOT, AXB = .42;
export const WAVES = [[.04, .3], [.3, .44], [.44, .54], [.54, .63], [.63, .84]], FALL = .06;
export const waveOf = q => q === 5 ? 0 : q === 7 ? 1 : q === 11 ? 2 : q === 13 ? 3 : 4;
export class Sieve extends Scene {
  build() {
    this.adopt(new Cloud()); const N = D.N, count = new Map();
    for (let i = 0; i < N; i++) if (D.f[i]) count.set(D.f[i], (count.get(D.f[i]) ?? 0) + 1);
    const top = max(...count.keys());
    // If q divides p + 58, then p leaves −58 and p + 64, p + 70, p + 82 leave 6, 12 and 24 when divided by q.
    // So a q that divides 58, 6, 12 or 24 (that is 2, 3 or 29) would divide one of the four primes, and can never be the least factor.
    this.never = SMALL.filter(q => q <= top && [58, 6, 12, 24].some(v => v % q === 0)); for (const q of this.never) if (count.get(q)) throw Error('Check failed: impossible factor');
    const qs = [...new Set([...count.keys(), ...this.never])].sort((a, b) => a - b), mid = (log(qs[0]) + log(qs.at(-1))) / 2, ends = [];
    this.cols = qs.map(q => { const x = AXB * (log(q) - mid); let lane = 0; while (ends[lane] !== undefined && x - ends[lane] < FOOT) lane++; ends[lane] = x; return {q, n: count.get(q) ?? 0, x, z: ROWZ - lane * LANE, lane}; });
    this.top = top; const col = new Map(this.cols.map((c, k) => [c.q, c])), used = new Map(), size = [0, 0, 0, 0, 0], seen = [0, 0, 0, 0, 0];
    this.to = new Float32Array(N * 3); this.wave = new Int8Array(N).fill(-1); this.rank = new Float32Array(N);
    for (let i = 0; i < N; i++) if (D.f[i]) size[waveOf(D.f[i])]++;
    for (let i = 0; i < N; i++) {
      const q = D.f[i]; if (!q) continue; const w = waveOf(q), c = col.get(q), k = used.get(q) ?? 0; used.set(q, k + 1);
      this.wave[i] = w; this.rank[i] = seen[w]++ / max(1, size[w] - 1); const t = k % (TILE * TILE), layer = floor(k / (TILE * TILE)), mid = (TILE - 1) / 2;
      this.to[i * 3] = c.x + (t % TILE - mid) * SP; this.to[i * 3 + 1] = FLOOR + (layer + .5) * LAYER; this.to[i * 3 + 2] = c.z + (floor(t / TILE) - mid) * SP;
    }
    this.size = size; this.dirty = true;
    const s = new Strokes(), x0 = this.cols[0].x - .08, x1 = this.cols.at(-1).x + .08, h = FOOT / 2 + .004;
    s.seg([x0, FLOOR, ROWZ + h + .02], [x1, FLOOR, ROWZ + h + .02], C.sky, .28, 1);
    for (const q of this.never) { const c = col.get(q), y = FLOOR + .002; s.path([[c.x - h, y, c.z - h], [c.x + h, y, c.z - h], [c.x + h, y, c.z + h], [c.x - h, y, c.z + h]], C.sky, .55, 1, true); }
    this.world.setLines('more-floor', s.data); guides(this.world, 'more-guides');
  }
  number(n) { this.n = n; this.dirty = true; }
  at(p) { if (p !== this.p) this.dirty = true; this.p = p; }
  fall(i) { const w = this.wave[i]; if (w < 0) return 0; const [a, b] = WAVES[w], start = a + (b - a - FALL) * this.rank[i]; return clamp((this.p - start) / FALL, 0, 1); }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, H = D.home, T = this.to;
    for (let i = 0; i < D.N; i++) {
      const o = i * 4, h = i * 3, w = this.wave[i]; let x = H[h], y = H[h + 1], z = H[h + 2], c = C.teal, g = .62, size = .0074;
      if (w < 0) { c = C.gold; g = 1.25; size = .0108; }
      else { const u = this.fall(i); if (u > 0) { const e = u * u * (3 - 2 * u), end = w < 2 ? GREY : C.teal; x = lerp(x, T[h], e); z = lerp(z, T[h + 2], e); y = lerp(y, T[h + 1], u * u); c = mix(C.teal, end, e); g = lerp(.62, w < 2 ? .3 : .5, e) + .5 * u * (1 - u); size = lerp(.0074, .0066, e); } }
      P[o] = x; P[o + 1] = y; P[o + 2] = z; P[o + 3] = size; K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, g * 63.75);
    }
    this.send(3, 64);
  }
  // How many columns have landed completely: the readout moves one rung at a time.
  get done() { return WAVES.findLastIndex(([, b]) => this.p >= b) + 1; }
  pose(p, v) {
    const a = {yaw: .25, pitch: .17, dist: fit(1.56, 1.68, v), tx: 0, ty: .04, tz: 0};
    const b = v.tall ? {yaw: -.3, pitch: .34, dist: fit(2.25, 1.6, v), tx: .4, ty: -.42, tz: .3} : {yaw: -.4, pitch: .3, dist: fit(2.1, 1.86, v), tx: .55, ty: -.48, tz: .25};
    return {...between(a, b, smooth((p - .02) / .4)), fov: FOV};
  }
  look() { return {fog: .22, blur: 2.4, glow: .19, gain: 1.08, mark: setOf(this.n), markGrow: 2.6, lines: [{name: 'more-floor', alpha: 1}, {name: 'more-guides', alpha: .6}]}; }
  tags() {
    const out = [], few = this.act?.view.tall, show = few ? [5, 7, 29] : [2, 3, 5, 7, 11, 13, 29], me = setOf(this.n);
    for (const c of this.cols) if (show.includes(c.q) || c.q === this.top && !few) { const lit = !c.n || this.p > WAVES[waveOf(c.q)][0]; if (lit) out.push({key: 'q' + c.q, cls: 'tick under' + (c.n ? '' : ' small'), text: fmt(c.q), at: [c.x, FLOOR - .02, c.z + FOOT]}); }
    for (const c of this.cols.slice(0, 5)) if (c.n > 1000 && this.p > WAVES[waveOf(c.q)][1] - .01) out.push({key: 'n' + c.q, cls: 'grown grey', text: fmt(c.n), at: [c.x, FLOOR + (ceilLayers(c.n) + 2) * LAYER + .03, c.z]});
    if (me >= 0) { const P = this.cloud.pos, o = me * 4; out.push({key: 'you', cls: 'you', text: fmt(this.n), at: [P[o], P[o + 1], P[o + 2]]}); }
    return out;
  }
  tell(i) { if (i < 0 || i >= D.N) return ''; return D.f[i] ? `Set ${fmt(i + 1)} · p + 58 = ${fmt(D.p[i] + 58)} · least factor ${fmt(D.f[i])}` : `Set ${fmt(i + 1)} · p + 58 = ${fmt(D.p[i] + 58)} is prime`; }
}
const ceilLayers = n => Math.ceil(n / (TILE * TILE));

// ==== The clock of 210 remainders. The sets stand on their own remainder, low p at the foot. The places that four primes cannot use go dark one prime at a time.
const RING = 1.14, CY = -.36, CH = .78, SMALLQ = [2, 3, 5, 7];
export const CLOCK = [[.07, .2], [.21, .34], [.35, .47], [.48, .58], [.66, .8]];
const spot = (r, rad = RING, y = CY) => { const a = TAU * r / 210; return [sin(a) * rad, y, -cos(a) * rad]; };
export const killer = r => SMALLQ.find(q => FOUR.some(h => (r + h) % q === 0)) ?? 0;
export const blockedBy = r => [5, 7].filter(q => (r + 58) % q === 0);
export class Clock extends Scene {
  build() {
    this.adopt(new Cloud()); const N = D.N; this.towers = new Float32Array(N * 3); this.dirty = true;
    for (let i = 0; i < N; i++) { const r = D.p[i] % 210, t = D.p[i] / LIMIT, rad = RING * (1 + (D.m11[i] - 5) * .009 + (D.f[i] ? 0 : .05)), [x, , z] = spot(r, rad); this.towers.set([x, CY + .035 + t * CH, z], i * 3); }
    this.kill = range(210).map(killer); this.left = 210; this.shut = Uint8Array.from(STRANDS, r => blockedBy(r).length ? 1 : 0);
    if (range(210).filter(r => !this.kill[r]).join() !== STRANDS.join()) throw Error('Check failed: eight remainders');
    const s = new Strokes(); s.path(range(210).map(r => spot(r, RING, CY - .004)), C.sky, .22, 1, true); for (let r = 0; r < 210; r += 30) s.seg(spot(r, RING * 1.035, CY - .004), spot(r, RING * 1.075, CY - .004), C.sky, .45, 1); this.world.setLines('more-ring', s.data);
  }
  number(n) { this.n = n; this.dirty = true; }
  at(p) { if (p !== this.p) this.dirty = true; this.p = p; }
  // 0 while a place is open, 1 once its prime has gone round. The sweep runs clockwise from 0.
  gone(r) { const q = this.kill[r]; if (!q) return 0; const [a, b] = CLOCK[SMALLQ.indexOf(q)]; return clamp((this.p - a - (b - a - .035) * r / 209) / .035, 0, 1); }
  get dark() { return smooth((this.p - CLOCK[4][0]) / (CLOCK[4][1] - CLOCK[4][0])); }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, T = this.towers, dark = this.dark; let left = 0;
    for (let i = 0; i < D.N; i++) {
      const o = i * 4, q = D.f[i], five = !q, shut = this.shut[D.j[i]] ? dark : 0, c = five ? C.gold : mix(C.teal, GREY, shut);
      P[o] = T[i * 3]; P[o + 1] = T[i * 3 + 1]; P[o + 2] = T[i * 3 + 2]; P[o + 3] = five ? .0105 : .0072; K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, (five ? 1.25 + .35 * dark : lerp(.62, .2, shut)) * 63.75);
    }
    for (let r = 0; r < 210; r++) {
      const u = this.gone(r), o = (D.N + r) * 4, open = !this.kill[r], shut = open && blockedBy(r).length ? dark : 0, c = open ? (shut ? mix(C.teal, GREY, shut) : C.teal) : mix(C.aqua, GREY, smooth(u * 2));
      if (u < 1) left++; const [x, y, z] = spot(r); P[o] = x; P[o + 1] = y; P[o + 2] = z; P[o + 3] = open ? .026 : lerp(.017, .011, u); K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, (open ? 1.5 - shut : lerp(.95, .07, u) + 1.6 * u * (1 - u)) * 63.75);
    }
    this.left = left; this.send(3, 64);
  }
  // The rung of the ladder that scrolling has reached: 210, 105, 35, 14, 8, then 3.
  get rung() { return CLOCK.findLastIndex(([, b]) => this.p >= b) + 1; }
  pose(p, v) { const e = smooth(p); return {yaw: lerp(-.32, .18, e), pitch: lerp(.62, .86, smooth(p * 1.4)), dist: fit(1.5, 1.42, v), ty: lerp(.02, -.04, e), fov: FOV}; }
  look() { return {fog: .2, blur: 2.4, glow: .19, gain: 1.08, mark: setOf(this.n), markGrow: 2.6, lines: [{name: 'more-ring', alpha: 1}]}; }
  tags() {
    const out = [], few = this.act?.view.tall, dark = this.dark;
    out.push({key: 'left', cls: 'grown' + (dark > .5 ? ' gold' : ' teal'), text: fmt(dark > .5 ? OPEN.length : this.left), at: [0, CY + .02, 0]});
    for (const r of STRANDS) {
      const b = blockedBy(r), tall = CY + CH + .13, [x, , z] = spot(r, RING * (few ? 1.02 : 1.08), tall);
      if (dark > .4) out.push({key: 't' + r, cls: b.length ? 'tick' : 'gold', text: few ? (b.length ? '÷ ' + b.join(', ') : String(r + 58)) : `${r + 58}${b.length ? ' = ' + product(r + 58) : ''}`, at: [x, tall, z]});
      if (!few) out.push({key: 'r' + r, cls: 'tick small soft', text: String(r), at: spot(r, RING * 1.2, CY - .02)});
    }
    return out;
  }
  tell(i) {
    if (i < 0) return ''; if (i < D.N) return `Set ${fmt(i + 1)} · p = ${fmt(D.p[i])} · remainder ${D.p[i] % 210}`;
    const r = i - D.N; if (r >= 210) return ''; const q = this.kill[r];
    if (q) { const h = FOUR.find(h => (r + h) % q === 0); return `Remainder ${r} · ${h ? `${r} + ${h} = ${r + h}` : r} is a multiple of ${q}`; }
    const b = blockedBy(r); return `Remainder ${r} · one of the eight · ${r} + 58 = ${r + 58}${b.length ? ' = ' + product(r + 58) : ' is prime'}`;
  }
}

// ==== The lattice of remainders modulo 210, 11 and 13. One ball for each class modulo 30,030, one light for each set in it.
const SX = .3, SY = .27, SZ = .245, BALL = .07;
const crt = (r, b, c) => { for (let x = r; x < 30030; x += 210) if (x % 11 === b && x % 13 === c) return x; return -1; };
// The 504 cells that four primes allow, in the order of the three axes. Each knows its sets and its five-prime sets, in order of p.
export const CELLS = {list: null, byKey: null, of: null, last: null};
export function cells() {
  if (CELLS.list) return CELLS; const [R, B, Cc] = AXES[1], list = [];
  for (let a = 0; a < R.length; a++) for (let b = 0; b < B.length; b++) for (let c = 0; c < Cc.length; c++)
    list.push({a, b, c, key: crt(R[a], B[b], Cc[c]), mod: [R[a], B[b], Cc[c]], at: [(a - (R.length - 1) / 2) * SX, (b - (B.length - 1) / 2) * SY, (c - (Cc.length - 1) / 2) * SZ], sets: [], fives: [], five: OPEN.includes(R[a]) && AXES[0][1].includes(B[b]) && AXES[0][2].includes(Cc[c])});
  const byKey = new Map(list.map((c, k) => [c.key, k])), of = new Uint16Array(D.N);
  for (let i = 0; i < D.N; i++) { const k = byKey.get(D.p[i] % 30030); if (k === undefined) throw Error('Check failed: a set outside the 504 cells'); of[i] = k; list[k].sets.push(i); if (!D.f[i]) list[k].fives.push(i); }
  if (list.filter(c => c.five).length !== AXES[0].reduce((s, a) => s * a.length, 1)) throw Error('Check failed: five-prime cells');
  const latest = l => list.reduce((best, c, k) => l(c).length && (best < 0 || D.p[l(c)[0]] > D.p[l(list[best])[0]]) ? k : best, -1);
  return Object.assign(CELLS, {list, byKey, of, last: [latest(c => c.fives), latest(c => c.sets)]});      // the cell that fills last, five primes first as on the old page
}
// The scroll raises the limit on a logarithmic scale, from 1,000 to 100 million.
export const storyLimit = s => s > .74 ? LIMIT : Math.round(10 ** (3 + 5 * Math.max(0, s - .04) / .7));
export class Lattice extends Scene {
  build() {
    this.adopt(new Cloud()); const T = cells(); this.cells = T.list; this.cellOf = T.of; this.last = T.last; this.spot = new Float32Array(D.N * 3);
    // Within a cell the sets fill a small ball in the order of p, from the middle outward. The five-prime sets have a ball of their own.
    const fill = (list, n, out, r0) => list.forEach((i, k) => { const c = this.cells[this.cellOf[i]], d = ball(k), r = r0 * cbrt((k + .5) / n); out.set([c.at[0] + d[0] * r, c.at[1] + d[1] * r, c.at[2] + d[2] * r], i * 3); });
    const four = max(...this.cells.map(c => c.sets.length)), five = max(...this.cells.map(c => c.fives.length));      // the fullest cell sets the size of a full ball
    for (const c of this.cells) fill(c.sets, four, this.spot, BALL); this.spot5 = this.spot.slice(); for (const c of this.cells) fill(c.fives, five, this.spot5, BALL * .9);
    this.mode = {five: 0, limit: storyLimit(0), sel: -1}; this.lab = {five: 0, limit: LIMIT, sel: -1}; this.key = ''; this.frames = '';
  }
  number(n) { this.n = n; this.key = ''; }
  // The story ends where the old page began: five primes, all of them, and the class that filled last.
  at(p) { this.p = p; if (this.scrub !== false) this.mode = {five: smooth((p - .78) / .12), limit: storyLimit(p), sel: p > .93 ? this.last[0] : -1}; this.paint(0); }
  // The visitor's own choice. five: 1 shows the 144 cells of five primes.
  choose(lab, ms = 380) { this.scrub = false; this.lab = {...this.lab, ...lab}; this.mode = {...this.lab}; this.paint(calm(ms)); }
  get state() { return this.mode; }
  shownIn(c, five = this.mode.five > .5, limit = this.mode.limit) { let n = 0; for (const i of five ? c.fives : c.sets) { if (D.p[i] > limit) break; n++; } return n; }
  paint(ms) {
    const {five, limit, sel} = this.mode, key = `${five.toFixed(3)}/${limit}/${sel}/${this.n}`; if (key === this.key) return; this.key = key;
    this.repaint(() => this.write(), ms); this.frame();
  }
  write() {
    const {pos: P, col: K} = this.cloud, S = this.spot, F = this.spot5, {five, limit, sel} = this.mode, me = setOf(this.n);
    for (let i = 0; i < D.N; i++) {
      const o = i * 4, h = i * 3, on = D.p[i] <= limit, g5 = !D.f[i], k = this.cellOf[i], chosen = k === sel, c = g5 ? mix(C.teal, C.gold, five) : mix(C.teal, GREY, five);
      P[o] = lerp(S[h], F[h], five); P[o + 1] = lerp(S[h + 1], F[h + 1], five); P[o + 2] = lerp(S[h + 2], F[h + 2], five); P[o + 3] = on ? (g5 ? lerp(.0092, .0118, five) : lerp(.0092, .0072, five)) * (chosen ? 1.35 : 1) : 0;
      K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = on ? min(255, (g5 ? lerp(.85, 1.5, five) : lerp(.85, .1, five)) * (chosen ? 2 : 1) * 63.75) : 0;
      if (i === me && !on) P[o + 3] = 0;
    }
  }
  // The cells that still wait for their first set, for the current kind and limit.
  empty(five = this.mode.five > .5, limit = this.mode.limit) { return this.cells.flatMap((c, k) => { const l = five ? c.fives : c.sets; return (five ? c.five : true) && !(l.length && D.p[l[0]] <= limit) ? [k] : []; }); }
  // Empty cells stay as faint frames. The last few are brighter, and the selected cell has a bright one.
  frame() {
    const five = this.mode.five > .5, {limit, sel} = this.mode, wait = this.empty(five, limit), key = `${five}/${wait.length}/${sel}`; if (key === this.frames) return; this.frames = key;
    const s = new Strokes(), h = BALL * 1.05, few = wait.length <= 8;
    for (const k of new Set([...wait, ...(sel >= 0 ? [sel] : [])])) {
      const [x, y, z] = this.cells[k].at, v = n => [x + (n & 1 ? h : -h), y + (n & 2 ? h : -h), z + (n & 4 ? h : -h)], col = k === sel ? (five ? C.gold : C.aqua) : C.sky, alpha = k === sel ? .85 : few ? .6 : .13;
      for (let n = 0; n < 8; n++) for (const b of [1, 2, 4]) if (!(n & b)) s.seg(v(n), v(n | b), col, alpha, k === sel || few ? 1.5 : 1);
    }
    this.wait = wait; this.world.setLines('more-cells', s.data);
  }
  pose(p, v) { const e = smooth(p); return {yaw: lerp(.5, .86, e), pitch: lerp(.4, .3, e), dist: fit(1.6, 1.36, v), ty: lerp(-.02, v.tall ? -.1 : -.26, e), fov: FOV}; }
  look() { const me = setOf(this.n); return {fog: .26, blur: 2.4, glow: .19, gain: 1.1, mark: me >= 0 && D.p[me] <= this.mode.limit ? me : -1, markGrow: 2.6, lines: [{name: 'more-cells', alpha: this.act?.view.tall ? .7 : 1}]}; }
  tags() {
    const out = [], few = this.act?.view.tall, [R] = AXES[1], {sel, limit} = this.mode, five = this.mode.five > .5, front = (AXES[1][2].length - 1) / 2 * SZ + .16, low = -(AXES[1][1].length - 1) / 2 * SY - .14;
    if (!few) R.forEach((r, a) => out.push({key: 'x' + a, cls: 'tick' + (five && OPEN.includes(r) ? ' gold' : ''), text: String(r), at: [(a - (R.length - 1) / 2) * SX, low, front]}));
    out.push({key: 'ax', cls: 'tick small', text: 'p modulo 210', at: [0, low - (innerWidth < 1200 ? .25 : .13), front]});
    if (!few) { out.push({key: 'ay', cls: 'tick small', text: 'modulo 11', at: [-(R.length - 1) / 2 * SX - .2, 0, front]}, {key: 'az', cls: 'tick small', text: 'modulo 13', at: [(R.length - 1) / 2 * SX + .14, low, 0]}); }
    if (sel >= 0) { const c = this.cells[sel]; out.push({key: 'sel', cls: five ? 'gold' : 'teal', text: fmt(c.key), at: [c.at[0], c.at[1] + BALL + .05, c.at[2]]}); }
    if (this.wait && this.wait.length <= 3) for (const k of this.wait) if (k !== sel) { const c = this.cells[k]; out.push({key: 'w' + k, cls: 'tick', text: fmt(c.key), at: [c.at[0], c.at[1] + BALL + .05, c.at[2]]}); }
    const me = setOf(this.n); if (me >= 0 && D.p[me] <= limit) { const P = this.cloud.pos, o = me * 4; out.push({key: 'you', cls: 'you', text: fmt(this.n), at: [P[o], P[o + 1], P[o + 2]]}); }
    return out;
  }
  tell(i) { if (i < 0 || i >= D.N) return ''; const c = this.cells[this.cellOf[i]], five = this.mode.five > .5, n = this.shownIn(c, five); return `Cell ${fmt(c.key)} · ${AXES[1][0][c.a]} · ${AXES[1][1][c.b]} · ${AXES[1][2][c.c]} · ${fmt(n)} ${n === 1 ? 'group' : 'groups'}${five ? ' of five' : ''}`; }
}

// ==== Prime tags: a separate, constructed test of the same offsets. Four columns, 32,768 rows.
// Exact tables from the old page. A 1 in an off-code marks an available cell. Distinct prime divisors are assigned to whole lines in ascending order.
export const ROWS = 32768, COLUMNS = [58, 64, 70, 82];
let tagPrimes = null;
export function primesFrom(lo = 10000000, want = 12288) {
  if (tagPrimes) return tagPrimes; const hi = lo + 250000, bad = new Uint8Array(hi - lo), out = [];
  for (const q of SMALL) { if (q * q >= hi) break; for (let j = Math.ceil(lo / q) * q - lo; j < bad.length; j += q) bad[j] = 1; }
  for (let i = 0; i < bad.length && out.length < want; i++) if (!bad[i]) out.push(i + lo);
  return tagPrimes = out;
}
export function packing(f) {
  const boundaryB = f === 3, boundaryA = f === 2, old = f === 1, size = boundaryB ? 1024 : 4096;
  const codes = old ? [4, 5, 2, 3, 1, 6, 0, 7] : boundaryB ? [5, 4, 1, 7, 21, 20, 22, 16, 10, 12, 14, 15, 26, 28, 25, 24, 18, 19, 17, 23, 2, 3, 6, 0, 29, 27, 30, 31, 13, 11, 9, 8] : [1, 5, 2, 6, 0, 3, 4, 7];
  const regular = old ? [[1, 3, 7], [3, 2, 0], [7, 5, 1]] : boundaryB ? [0, 2, 3, 4, 24, 25, 27, 28, 29, 30].map(x => [x, x ^ 8, x ^ 24]) : [[0, 2, 6], [1, 3, 7], [7, 5, 1]];
  const out = [], qs = primesFrom(), wrong = new Uint8Array(ROWS); let errors = 0, leaks = 0;
  for (let i = 0; i < size; i++) {
    const sw = boundaryA && i % 4 === 3;
    for (let t = 0; t < codes.length; t++) { const v = codes[t] ^ (sw ? 7 : 0), row = t * size + i, c = (row >> 13 ^ row >> 14) & 1; if (+((1 - (v & 1)) + ((v >> 1) & 1) + (1 - ((v >> 2) & 1)) >= 2) !== c) { errors++; wrong[row] = 1; } }
    for (const base of sw ? [[6, 4, 0]] : regular) { const [x, y, z] = base.map(t => t * size + i), extra = x + x - y, leak = extra >= 0 && extra < ROWS; if (leak) leaks++; out.push({id: out.length, x, y, z, extra, leak, q: qs[out.length], i, sw}); }
  }
  return {f, size, errors, leaks, lines: out, wrong};
}
const PACKS = []; export const pack = f => PACKS[f] ??= packing(f);
export const NAMES = ['Protect 58 · full packing', 'Without 58 · full packing', 'Boundary A · 8,192 errors', 'Boundary B · 12,288 errors'];
// Which lines are drawn: showN layers spread over the depth, as on the old page.
export const sample = (P, showN) => { const ids = new Set(); for (let j = 0; j < showN; j++) { const i = 4 * floor((j + .5) * P.size / (4 * showN)) + (j % 4); for (const a of P.lines) if (a.i === i) ids.add(a.id); } return ids; };
const GX = h => (h - 70) * 1.36 / 12, GY = r => (r / (ROWS - 1) - .5) * 1.72, GZ = (i, size) => (i / (size - 1) - .5) * 1.45, HALF = .74;
const rowAt = (a, h) => a.x + (a.y - a.x) * (h - 64) / 6;
const tone = a => a.leak ? C.orange : a.sw ? C.sky : a.y > a.x ? C.teal : C.violet;
// Where a line leaves the grid on its way from 64 toward 58, or 58 itself when it stays inside.
const exit = a => a.leak ? 58 : 64 - 6 * (a.y > a.x ? a.x : ROWS - 1 - a.x) / abs(a.y - a.x);
export const STRIP = 128;                                                  // the vote, one light for every 256 rows
export class Grid extends Scene {
  build() {
    this.adopt(new Cloud()); this.packs = [0, 1, 2, 3].map(pack); this.lab = {f: 0, showN: 32, sel: 0}; this.mode = {f: 0, k: 0, front: 82, showN: 32, sel: -1}; this.key = ''; this.drawn = '';
    this.u = Float32Array.from({length: 12288}, (_, i) => frac(i * GOLDEN));      // each light sits at its own place along its line
    this.miss = this.packs.map(P => Float32Array.from({length: STRIP}, (_, j) => { let n = 0; for (let r = j * 256; r < (j + 1) * 256; r++) n += P.wrong[r]; return n / 256; }));
    const s = new Strokes(); for (const c of COLUMNS) for (let t = 0; t <= 8; t++) { const y = GY(t * 4096 - (t === 8 ? 1 : 0)); s.seg([GX(c), y, -HALF], [GX(c), y, HALF], C.sky, t % 8 ? .1 : .3, 1); } this.world.setLines('more-bands', s.data);
  }
  // The story: the lines grow from column 82 through 70 to 64, then on toward 58. Then the guard column goes.
  at(p) {
    this.p = p; if (this.scrub !== false) { const front = p < .05 ? 82.6 : p < .42 ? lerp(82.6, 64, smooth((p - .05) / .37)) : lerp(64, 57.4, smooth((p - .42) / .16)), k = smooth((p - .64) / .16); this.mode = {f: 0, k, front, showN: 16, sel: k > .5 ? 1 : 0}; }
    this.paint(0);
  }
  choose(lab, ms = 420) { this.scrub = false; this.lab = {...this.lab, ...lab}; this.mode = {f: this.lab.f, k: 0, front: 57.4, showN: this.lab.showN, sel: this.lab.sel}; this.paint(calm(ms)); }
  get pack() { const {f, k} = this.mode; return this.packs[k > .5 ? 1 : f]; }
  paint(ms) { const {f, k, front, showN, sel} = this.mode, key = `${f}/${k.toFixed(3)}/${front.toFixed(3)}/${showN}/${sel}`; if (key === this.key) return; this.key = key; this.repaint(() => this.write(), ms); this.lines(); }
  write() {
    const {pos: P, col: K} = this.cloud, {f, k, front, sel} = this.mode, A = this.packs[k > 0 ? 0 : f], B = this.packs[1], n = max(A.lines.length, k > 0 ? B.lines.length : 0), e = k > 0 ? k : 0;
    for (let i = 0; i < COUNT; i++) {
      const o = i * 4;
      if (i >= 12288 && i < 12288 + STRIP) { const j = i - 12288, m = lerp(this.miss[k > 0 ? 0 : f][j], this.miss[1][j], e), c = mix(C.teal, C.orange, m); P[o] = GX(82) + .17; P[o + 1] = GY((j + .5) * 256); P[o + 2] = HALF; P[o + 3] = .0115; K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, (.55 + .7 * m) * smooth((82.6 - front) / 3) * 63.75); continue; }
      if (i >= n) { P[o + 3] = 0; K[o + 3] = 0; continue; }
      const h = 57.4 + 25.2 * this.u[i], a = A.lines[i] ?? B.lines[i], b = e ? B.lines[i] ?? a : a, line = e > .5 ? b : a, ra = rowAt(a, h), rb = rowAt(b, h), row = lerp(ra, rb, e);
      const show = clamp((h - front) / .9 + 1, 0, 1) * (i < A.lines.length || e > .5 ? 1 : 0), off = row < 0 || row > ROWS - 1, ext = h < 64, c = mix(tone(a), tone(b), e), chosen = line.id === sel;
      P[o] = GX(h); P[o + 1] = GY(row); P[o + 2] = lerp(GZ(a.i, A.size), GZ(b.i, B.size), e); P[o + 3] = show ? (chosen ? .02 : off ? .005 : .0074) : 0;
      K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, show * (chosen ? 2.6 : off ? .2 : ext && !line.leak ? .38 : .78) * 63.75);
    }
  }
  // A sample of whole lines: solid from 64 to 82, dashed toward 58 until they leave the grid. The selected line has its cells marked.
  lines() {
    const {showN, sel} = this.mode, A = this.pack, key = `${A.f}/${showN}/${sel}`; if (key === this.drawn) return; this.drawn = key;
    const s = new Strokes(), ids = sample(A, showN); if (sel >= 0 && A.lines[sel]) ids.add(sel);
    for (const id of ids) {
      const a = A.lines[id], z = GZ(a.i, A.size), c = tone(a), me = id === sel, e = exit(a);
      s.seg([GX(64), GY(a.x), z], [GX(82), GY(a.z), z], c, me ? 1 : .26, me ? 2.4 : 1);
      s.seg([GX(64), GY(a.x), z], [GX(e), GY(rowAt(a, e)), z], c, me ? .9 : a.leak ? .5 : .16, me ? 1.8 : 1, 0, 7);
      if (me) for (const [h, r] of [[64, a.x], [70, a.y], [82, a.z], ...(a.leak ? [[58, a.extra]] : [])]) { const y = GY(r), d = .028; s.path([[GX(h), y - d, z - d], [GX(h), y + d, z - d], [GX(h), y + d, z + d], [GX(h), y - d, z + d]], h === 58 ? C.orange : c, .95, 1.6, true); }
    }
    this.world.setLines('more-lines', s.data);
  }
  pose(p, v) { const e = smooth(p); return {yaw: lerp(.66, .44, e), pitch: lerp(.24, .17, e), dist: fit(1.62, 1.3, v), tx: -.04, ty: .02, fov: FOV}; }
  look() {
    const {front} = this.mode, A = this.pack, hit = A.leaks && front < 60 ? smooth((60 - front) / 2) : 0;
    return {fog: .2, blur: 2.2, glow: .18, gain: 1.05, mark: -1, lines: [{name: 'more-bands', alpha: 1}, {name: 'more-lines', alpha: 1}], planes: COLUMNS.map((c, k) => ({o: [GX(c), 0, 0], u: [0, 0, HALF], v: [0, .86, 0], color: k ? C.sky : mix(C.sky, C.orange, hit), alpha: k ? .04 : .05 + .07 * hit}))};
  }
  tags() {
    const out = [], A = this.pack, {sel, front} = this.mode, few = this.act?.view.tall, top = GY(ROWS - 1) + .1;
    COLUMNS.forEach((c, k) => out.push({key: 'c' + c, cls: 'tick' + (!k && A.leaks && front < 60 ? ' orange' : ''), text: String(c), at: [GX(c), top, HALF]}));
    if (!few && front < 80) out.push({key: 'vote', cls: 'tick small', text: 'vote', at: [GX(82) + .17, top, HALF]});
    if (A.leaks && front < 59 && !few) out.push({key: 'hit', cls: 'orange', text: `${fmt(A.leaks)} would hit 58`, at: [GX(58), GY(ROWS / 2) + .08, HALF + .1]});
    if (sel >= 0 && A.lines[sel] && front < 70) { const a = A.lines[sel]; out.push({key: 'sel', cls: 'plate', text: `q = ${fmt(a.q)}`, at: [GX(70), GY(a.y) + .06, GZ(a.i, A.size)]}); }
    return out;
  }
  tell(i) {
    const A = this.pack; if (i >= 12288 && i < 12288 + STRIP) { const j = i - 12288, m = Math.round(this.miss[A.f][j] * 256); return `Rows ${fmt(j * 256)} to ${fmt(j * 256 + 255)} · the vote is wrong on ${m} of 256`; }
    const a = A.lines[i]; if (i < 0 || !a) return ''; return `Line ${fmt(a.id)} · prime ${fmt(a.q)} · rows ${fmt(a.x)}, ${fmt(a.y)} and ${fmt(a.z)}${a.leak ? ` · would hit 58 at row ${fmt(a.extra)}` : ''}`;
  }
}
