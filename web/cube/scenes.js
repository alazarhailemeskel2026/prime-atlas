// Prime Atlas · the prime cube · its pictures
// Every light is one of the 32,768 starting primes in switches-15.json. Light m has a composite number 90 places
// later, light m + 16,384 has a prime there, and both show the same pattern of primes in between.
import {CAPACITY, clamp, lerp, smooth} from '../world/engine.js';
import * as M from '../world/math.js';
import {C, Cloud, Strokes} from '../world/forms.js';
import {Scene, FOV, fit} from '../world/scenes.js';

const {COUNT, SITES, childZ, fmt} = M, TAU = Math.PI * 2, {sin, cos, sqrt, min, max, floor, exp, abs, hypot} = Math;
const mix = (a, b, t) => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t], frac = x => x - floor(x);
const ball = m => { const y = 1 - 2 * frac(m * .6180339887498949 + .31), a = TAU * frac(m * .7548776662466927), r = sqrt(max(0, 1 - y * y)); return [r * cos(a), y, r * sin(a)]; };       // even directions on a sphere
const mid = (a, b, t) => [lerp(a[0], b[0], t), lerp(a[1], b[1], t), lerp(a[2], b[2], t)];
export const places = m => SITES.filter((_, j) => m >> j & 1);                 // the offsets that are prime

// ==== The data. starts[m] is a BigInt.
export const D = {starts: null, log: null};
export function read(data) {
  if (data.k !== 15 || data.W !== 210 || data.r !== 109 || String(data.h) !== String([0, ...SITES, 90]) || data.small.length !== CAPACITY) throw Error('Unexpected prime window data');
  D.starts = data.small.map(v => { if (!(typeof v === 'string' ? /^\d+$/.test(v) : Number.isSafeInteger(v))) throw Error('Inexact starting prime'); const p = BigInt(v); if (p % 210n !== 109n) throw Error('Unexpected residue'); return p; });
  if (new Set(D.starts).size !== CAPACITY) throw Error('Repeated starting prime');
  D.log = Float64Array.from(D.starts, p => Math.log10(Number(p)));
}

// ==== The cube in three states: 0 one light for each pattern, 1 both endings in neighboring cells, 2 the endings apart.
const S = .0535, X = new Uint8Array(COUNT), Y = new Uint8Array(COUNT), Z = new Uint8Array(COUNT), AT = new Uint16Array(COUNT);
for (let m = 0; m < COUNT; m++) { const c = M.cell(m); X[m] = c[0]; Y[m] = c[1]; Z[m] = c[2]; AT[c[0] + 32 * c[1] + 1024 * c[2]] = m; }
export const cellOf = m => [X[m], Y[m], Z[m]], patternAt = (x, y, z) => AT[x + 32 * y + 1024 * z];
const LIT = {open: .4, every: .4, split: .4, lab: .4};

export class Cube extends Scene {
  build() {
    this.count = CAPACITY; this.adopt(new Cloud()); this.sel = this.n % COUNT; this.phase = this.goal = 1; this.flat = this.flatGoal = 0; this.box = this.boxGoal = 0; this.front = this.frontGoal = 0; this.view = 2; this.layer = false;
    this.near = new Float32Array(COUNT); this.same = new Uint8Array(COUNT); this.wave(); this.dirty = true;
  }
  number(n) { this.n = n; if (this.follow !== false) this.choose(n % COUNT); this.wave(); }
  choose(m) { if (m === this.sel) return; this.sel = m; this.dirty = true; }
  // How far each cell is from yours, and in how many places from the left its pattern agrees with yours.
  wave() {
    const n = this.n % COUNT, [a, b, c] = cellOf(n); let far = 0;
    for (let m = 0; m < COUNT; m++) { const d = this.near[m] = hypot(X[m] - a, Y[m] - b, 2 * (Z[m] - c)); far = max(far, d); const diff = m ^ n; this.same[m] = diff ? 31 - Math.clz32(diff & -diff) : 14; }
    for (let m = 0; m < COUNT; m++) this.near[m] /= far; this.dirty = true;
  }
  at(p, variant) {
    this.p = p; this.boxGoal = variant === 'every' ? 1 : 0; this.flatGoal = variant === 'lab' && this.layer ? 1 : 0;
    if (variant === 'open') this.goal = 1 + smooth(p * 1.15);
    else if (variant === 'every') { this.goal = 0; this.frontGoal = clamp((p - .06) / .82, 0, 1) * 14; }
    else if (variant === 'split') this.goal = p < .5 ? clamp((p - .1) / .36, 0, 1) : 1 + smooth((p - .56) / .4);
    else if (variant === 'lab') this.goal = this.view;
    if (variant !== 'lab' && this.sel !== this.n % COUNT) this.choose(this.n % COUNT);
  }
  step(dt, now) {
    let busy = false; const go = (key, goal, speed) => { const d = goal - this[key]; if (!d) return; this[key] = now || abs(d) < .002 ? goal : this[key] + d * (1 - exp(-dt * speed)); this.dirty = busy = true; };
    go('phase', this.goal, 6.5); go('flat', this.flatGoal, 7); go('box', this.boxGoal, 7); go('front', this.frontGoal, 9); return busy;
  }
  // Height of a cell, in cells.
  height(z, end, a, b, f) {
    const low = (childZ(z, end) & 1) - .5, open = lerp(2 * (z - 7.5) + low * a, .78 * (z - 7.5) + (end - .5) * 27, b);
    return f ? lerp(open, low * a * (1 - b) + (end - .5) * 19 * b, f) : open;
  }
  // In the first half of the way your light divides first and the others follow, the nearest ones first.
  open(m) { return this.phase >= 1 ? 1 : smooth((this.phase - .62 * this.near[m]) / .38); }
  spot(m, end) { const a = this.open(m), b = clamp(this.phase - 1, 0, 1), f = Z[m] === Z[this.sel] ? this.flat : 0; return [(X[m] - 15.5) * S, this.height(Z[m], end, a, b, f) * S, (15.5 - Y[m]) * S]; }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, b = clamp(this.phase - 1, 0, 1), {flat, box, front, sel, near, same} = this, zSel = Z[sel], mine = sel === this.n % COUNT, big = 1 + .1 * front * box;
    for (let m = 0; m < COUNT; m++) {
      const a = this.open(m), x = (X[m] - 15.5) * S, z = (15.5 - Y[m]) * S, here = Z[m] === zSel, f = here ? flat : 0, keep = here ? 1 : 1 - flat, part = box ? clamp(same[m] - front + 1, 0, 1) : 1;
      for (let end = 0; end < 2; end++) {
        const o = (m + end * COUNT) * 4, chosen = m === sel; P[o] = x; P[o + 1] = this.height(Z[m], end, a, b, f) * S; P[o + 2] = z;
        let g = (end ? a : 1) * (.4 + .15 * flat) * keep, size = .0105 * (1 + .25 * f); if (box) { g *= lerp(1, lerp(.12, 1.7, part), box); size *= lerp(1, lerp(.8, big, part), box); }
        const c = end ? C.teal : C.gold; let r = lerp(C.sky[0], c[0], a), u = lerp(C.sky[1], c[1], a), v = lerp(C.sky[2], c[2], a);
        if (chosen && (end ? a > .02 : true)) { size = .03; g = 2.6 * (end ? a : 1); if (mine) [r, u, v] = C.white; }
        P[o + 3] = g > .002 ? size : 0; K[o] = r * 255; K[o + 1] = u * 255; K[o + 2] = v * 255; K[o + 3] = min(255, g * 63.75);
      }
    }
    this.send(3, 128); this.draw();
  }
  // The thread between the two endings of one pattern, the edges of the cube, and the boxes that close in on one light.
  draw() {
    const s = new Strokes(), {sel} = this, a = this.open(sel), b = clamp(this.phase - 1, 0, 1), p = this.spot(sel, 0), q = this.spot(sel, 1), out = [];
    if (a > .05 && this.box < .5) {
      const r = hypot(p[0], p[2]) || 1, reach = lerp(.12, 1.42 - r, b) * smooth(a * 2), dx = p[0] / r * reach, dz = p[2] / r * reach;
      for (let i = 0; i <= 28; i++) { const t = i / 28, w = 4 * t * (1 - t), k = w ** .6, e = mid(p, q, smooth(t)); out.push([e[0] + dx * k, e[1], e[2] + dz * k]); }
      for (let i = 0; i < 28; i++) s.seg(out[i], out[i + 1], mix(C.gold, C.teal, smooth((i / 27 - .3) / .4)), .95, 1.7, i / 28);
    }
    this.tie = out[14] ?? null; this.world.setLines('cube-thread', s.data);
    const e = new Strokes(), edge = (lo, hi, c, alpha, w = 1) => { for (let i = 0; i < 8; i++) for (const k of [1, 2, 4]) if (!(i & k)) { const v = n => [n & 1 ? hi[0] : lo[0], n & 2 ? hi[1] : lo[1], n & 4 ? hi[2] : lo[2]]; e.seg(v(i), v(i + k), c, alpha, w); } }, R = 15.5 * S, g = .55 * S;
    const y = (z, end, f = this.flat) => this.height(z, end, min(1, this.phase), b, f) * S, one = this.flat > .5, z0 = one ? Z[sel] : 0, z1 = one ? Z[sel] : 15;
    if (b > .5) for (const end of [0, 1]) edge([-R - g, y(z0, end) - g, -R - g], [R + g, y(z1, end) + g, R + g], end ? C.teal : C.gold, .34 * (b * 2 - 1));
    else edge([-R - g, min(y(z0, 0), y(z0, 1)) - g, -R - g], [R + g, max(y(z1, 0), y(z1, 1)) + g, R + g], C.sky, .3 * (1 - b * 2));
    if (this.box > .01) { const top = Math.round(this.front); for (let i = 1; i <= top; i++) { const {lo, hi} = this.bounds(i); edge(lo, hi, i === top ? C.gold : C.sky, (i === top ? .95 : i < top - 5 ? .05 : .1 + .3 * (i - top + 6) / 6) * this.box, i === top ? 1.8 : 1); } }
    this.world.setLines('cube-edges', e.data);
  }
  // The box that holds every pattern whose first i places agree with yours.
  bounds(i) {
    const cut = (v, size, d) => { const w = size >> d, lo = v & ~(w - 1); return [lo, lo + w - 1]; }, n = this.n % COUNT, x = cut(X[n], 32, Math.ceil(i / 3)), y = cut(Y[n], 32, Math.ceil((i - 1) / 3)), z = cut(Z[n], 16, Math.ceil((i - 2) / 3)), g = .5 * S;
    return {lo: [(x[0] - 15.5) * S - g, 2 * (z[0] - 7.5) * S - g * 2, (15.5 - y[1]) * S - g], hi: [(x[1] - 15.5) * S + g, 2 * (z[1] - 7.5) * S + g * 2, (15.5 - y[0]) * S + g], cells: 2 ** (14 - i)};
  }
  get level() { return Math.round(this.front); }
  pose(p, v, variant) {
    const n = this.n % COUNT, th = Math.atan2((X[n] - 15.5), (15.5 - Y[n])), all = fit(1.24, 1.26, v);
    if (variant === 'every') { const {lo, hi} = this.bounds(clamp(this.level, 0, 14)), t = smooth((p - .4) / .5) * .86; return {yaw: .5 + p * .5, pitch: lerp(.34, .26, p), dist: lerp(fit(1.24, 1.12, v), 1.02, t), tx: (lo[0] + hi[0]) / 2 * t, ty: (lo[1] + hi[1]) / 2 * t, tz: (lo[2] + hi[2]) / 2 * t, fov: FOV}; }
    if (variant === 'split') { const t = smooth((p - .3) / .55), [x, y, z] = [(X[n] - 15.5) * S, 2 * (Z[n] - 7.5) * S, (15.5 - Y[n]) * S], q = 1 - t; return {yaw: .5 + p * .45, pitch: lerp(.24, .3, t), dist: lerp(.8, all, t), tx: x * q, ty: y * q, tz: z * q, fov: FOV}; }
    if (variant === 'lab') return {yaw: .62, pitch: .26, dist: fit(1.62, 1.44, v), fov: FOV};
    return {yaw: lerp(.36, .7, smooth(p)), pitch: lerp(.42, .27, smooth(p)), dist: all, fov: FOV};
  }
  look(p, v, variant) { const close = variant === 'every' ? smooth((p - .4) / .5) : variant === 'split' ? 1 - smooth((p - .3) / .55) : 0; return {shadeText: lerp(.8, 1.24, close), fog: .55, blur: lerp(2.4, 4.5, close), glow: .17, gain: 1.12, scale: 1, mark: -1, lines: [{name: 'cube-edges', alpha: 1}, {name: 'cube-thread', alpha: 1}]}; }
  tags(p, variant) {
    const n = this.n % COUNT, name = '#' + fmt(this.sel), cls = this.sel === n ? 'you' : '';
    const over = m => { const s = this.spot(m, 0); return [s[0], s[1] + .03, s[2]]; };                    // clear of the light itself, also up close
    if (variant === 'every') { const i = this.level; if (i >= 14) return [{key: 'sel', cls: 'you', text: '#' + fmt(n), at: over(n)}]; const {lo, hi, cells} = this.bounds(i); return [{key: 'left', cls: 'grown gold', text: fmt(cells), at: [(lo[0] + hi[0]) / 2, hi[1] + .03, (lo[2] + hi[2]) / 2]}]; }
    if (variant === 'split' && this.phase < 1.05) { const a = this.spot(this.sel, 0), b = this.spot(this.sel, 1), t = a[1] > b[1] ? a : b; return [{key: 'sel', cls, text: name, at: [t[0], t[1] + .03, t[2]]}]; }
    return [{key: 'sel', cls, text: name, at: this.tie && this.phase > 1.2 ? this.tie : this.spot(this.sel, 1)}];
  }
  tell(i) { if (i < 0) return ''; const m = i % COUNT, end = i >= COUNT, one = this.phase < .5; return `#${fmt(m)} · ${M.word(m)} · ${one ? 'both endings' : end ? 'prime at +90' : 'composite at +90'}`; }
}

// ==== One pattern, twice. Two strands with a bead for each offset from 0 to 90, thirty to a turn. Bright beads are prime.
export const BEADS = 91, FACING = 30;
export class Strands extends Scene {
  build() {
    this.count = CAPACITY; this.adopt(new Cloud()); this.dir = Array.from({length: CAPACITY}, (_, m) => ball(m)); this.deep = Float32Array.from({length: CAPACITY}, (_, m) => Math.cbrt(frac(m * .5497004779 + .17)));
    this.front = this.frontGoal = 0; this.lit = new Float32Array(BEADS); this.m = this.n % COUNT; this.set();
  }
  number(n) { this.n = n; }                                                // page.js chooses the pattern: yours, or the one at the switches
  set(m = this.m) { this.m = m; const on = new Set([0, ...places(m)]); this.on = Uint8Array.from({length: BEADS}, (_, d) => +on.has(d)); this.lines = null; this.dirty = true; }
  prime(d, end) { return d === 90 ? !!end : !!this.on[d]; }
  at(p) { const was = this.back; this.p = p; if (this.scrub !== false) this.frontGoal = clamp((p - .04) / .8, 0, 1) * 90; if (this.back !== was) this.dirty = true; }
  go(d) { this.scrub = false; this.frontGoal = d; }
  get offset() { return Math.round(this.frontGoal); }
  step(dt, now) { const d = this.frontGoal - this.front; if (!d) return false; this.front = now || abs(d) < .02 ? this.frontGoal : this.front + d * (1 - exp(-dt * 9)); this.dirty = true; return true; }
  // The two strands face each other. At +90 they part.
  bead(d, end) { const last = d === 90, a = TAU * d / FACING + (end ? 0 : Math.PI), r = last ? .56 : .3; return [(d / 90 - .5) * 3 + (last ? .1 : 0), r * cos(a), r * sin(a)]; }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, each = floor(CAPACITY / (2 * BEADS)), {front} = this;
    for (let d = 0; d < BEADS; d++) for (let end = 0; end < 2; end++) {
      const c = this.bead(d, end), prime = this.prime(d, end), last = d === 90, seen = smooth(front - d + 1), past = this.gone(d), r = last ? .062 : prime ? .046 : .0135, tone = last ? (end ? C.teal : C.gold) : prime ? C.teal : C.dim, g = (prime || last ? .5 : .34) * lerp(.16, 1, seen) * (last ? 1.25 : 1) * past, size = (prime || last ? .0075 : .006);
      for (let k = 0; k < each; k++) { const m = (k * 2 + end) * BEADS + d, o = m * 4, v = this.dir[m], q = r * this.deep[m] ** 1.5; P[o] = c[0] + v[0] * q; P[o + 1] = c[1] + v[1] * q; P[o + 2] = c[2] + v[2] * q; P[o + 3] = size; K[o] = tone[0] * 255; K[o + 1] = tone[1] * 255; K[o + 2] = tone[2] * 255; K[o + 3] = min(255, g * 63.75); }
    }
    for (let m = each * 2 * BEADS; m < CAPACITY; m++) P[m * 4 + 3] = K[m * 4 + 3] = 0;
    this.send(3, 128); this.draw();
  }
  // Beads far behind the marker fade, so that they do not pass under the words. At the end all of them return.
  get back() { return this.scrub === false ? 0 : smooth((this.p - .82) / .16); }
  gone(d) { return this.act?.view.tall ? 1 : max(this.back, smooth((d - this.front + 34) / 16)); }
  draw() {
    const s = new Strokes(), f = this.front, cut = d => clamp(f - d + 1, 0, 1) * this.gone(d);
    for (let end = 0; end < 2; end++) for (let d = 0; d < 90; d++) { const a = this.bead(d, end), b = this.bead(d + 1, end), last = d === 89; s.seg(a, last ? mid(a, b, 1) : b, last ? (end ? C.teal : C.gold) : C.sky, (last ? .8 : .42) * lerp(.35, 1, clamp(f - d, 0, 1)) * this.gone(d), last ? 1.7 : 1.1); }
    for (let d = 0; d < 90; d++) { const on = this.on[d], w = cut(d); if (w > 0) s.seg(this.bead(d, 0), this.bead(d, 1), on ? C.teal : C.sky, (on ? .6 : .1) * w, on ? 1.5 : 1); }
    const d = clamp(Math.round(f), 0, 90); if (d < 90) s.seg(this.bead(d, 0), this.bead(d, 1), C.white, .95, 1.8);
    this.world.setLines('cube-strands', s.data);
  }
  pose(p, v) {
    const f = this.front / 90, {back} = this, wide = v.tall ? .62 : 1.02, close = fit(wide, .52, v), all = fit(v.tall ? .86 : 1.24, v.tall ? 1 : 1.04, v), x = (f - .5) * 3;
    return {yaw: lerp(lerp(-.42, .3, f), v.tall ? .3 : .98, back), pitch: lerp(.2, .26, back), dist: lerp(close, all, back), tx: lerp(clamp(x, -1.5 + wide * .62, 1.5 - wide * .35), v.tall ? 1.22 : .3, back), ty: (v.tall ? -.04 : -.17) * back, fov: FOV};
  }
  look() { return {fog: .3, blur: 3.2, glow: .2, gain: 1.05, mark: -1, lines: [{name: 'cube-strands', alpha: 1}]}; }
  ends() { const s = D.starts, m = this.m; return [s[m], s[m + COUNT]]; }
  tags() {
    const out = [], tall = this.act?.view.tall, f = this.front, back = this.back > .5, [p0, p1] = this.ends(), up = (d, end, h) => { const b = this.bead(d, end); return [b[0], b[1] + (b[1] < 0 ? -h : h), b[2]]; };
    if (f < 45 || (back && !tall)) out.push({key: 's1', cls: 'side0 ' + (this.bead(0, 1)[1] < 0 ? 'under' : ''), text: fmt(p1), at: up(0, 1, .05)}, {key: 's0', cls: 'side0 ' + (this.bead(0, 0)[1] < 0 ? 'under' : ''), text: fmt(p0), at: up(0, 0, .05)});
    for (const d of places(this.m)) if (d <= f + .5 && (back ? !tall || d > 60 : abs(d - f) < (tall ? 16 : 30))) { const end = this.bead(d, 1)[1] >= 0 ? 1 : 0; out.push({key: 'd' + d, cls: 'teal', text: '+' + d, at: up(d, end, .05)}); }
    if (f > 89.4) out.push({key: 'e1', cls: 'teal', text: '+90 is prime', at: up(90, 1, .07)}, {key: 'e0', cls: 'gold under', text: '+90 is composite', at: up(90, 0, .07)});
    return out;
  }
  tell(i) { if (i < 0 || i >= floor(CAPACITY / (2 * BEADS)) * 2 * BEADS) return ''; const d = i % BEADS, end = floor(i / BEADS) % 2, p = this.ends()[end] + BigInt(d); return `${fmt(p)} is ${this.prime(d, end) ? 'prime' : 'composite'}`; }
}

// ==== All 32,768 starts by size. Height is the number of primes among the 14 places, distance from the axis is log10 of the start.
const RADIUS = l => .07 + (l - 3.6) / 14.4 * 1.5, LEVEL = k => (k - 7) * .118;
export class Bowl extends Scene {
  build() {
    this.count = CAPACITY; this.adopt(new Cloud()); this.front = this.frontGoal = -1; this.turn = new Float32Array(COUNT);
    for (let m = 0; m < COUNT; m++) { let f = 0; for (let j = 0; j < 14; j++) if (m >> j & 1) f += 2 ** -(j + 1); this.turn[m] = f * TAU; }     // the pattern read as a binary fraction
    const s = new Strokes(); for (const e of [6, 9, 12, 15, 18]) { const r = RADIUS(e), y = LEVEL(14); s.path(Array.from({length: 120}, (_, i) => [r * cos(i / 120 * TAU), y, r * sin(i / 120 * TAU)]), C.sky, .2, 1, true); } s.seg([0, LEVEL(-.6), 0], [0, LEVEL(14.8), 0], C.sky, .35, 1); this.world.setLines('cube-rings', s.data); this.dirty = true;
  }
  number(n) { this.n = n; this.dirty = true; }
  at(p) { this.p = p; this.frontGoal = 4 + clamp((p - .04) / .76, 0, 1) * 10.6; }
  step(dt, now) { const d = this.frontGoal - this.front; if (!d) return false; this.front = now || abs(d) < .004 ? this.frontGoal : this.front + d * (1 - exp(-dt * 8)); this.dirty = true; return true; }
  spot(i) { const m = i % COUNT, r = RADIUS(D.log[i]), a = this.turn[m]; return [r * cos(a), LEVEL(M.pop[m]), r * sin(a)]; }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, me = this.n % COUNT, s = new Strokes();
    for (let i = 0; i < CAPACITY; i++) {
      const m = i % COUNT, k = M.pop[m], q = this.spot(i), o = i * 4, seen = smooth(this.front - k + 1), top = m === COUNT - 1, mine = m === me, c = mine ? C.white : i < COUNT ? C.gold : C.teal, few = k < 3 || k > 11 ? 1 : 0;
      const j = (frac(i * .754877666) - .5) * .05; P[o] = q[0]; P[o + 1] = q[1] + (top || mine ? 0 : j); P[o + 2] = q[2]; P[o + 3] = top || mine ? .03 : .0085 + .005 * few; K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, seen * (top || mine ? 2.6 : .46 + .3 * few) * 63.75);
    }
    for (const [m, need] of [[COUNT - 1, 14], [me, M.pop[me]]]) { const w = smooth(this.front - need + 1); if (w > .01) s.seg(this.spot(m), this.spot(m + COUNT), m === me ? C.white : C.teal, .8 * w, 1.6); }
    this.world.setLines('cube-far', s.data); this.send(3, 128);
  }
  pose(p, v) { const a = this.turn[COUNT - 1]; return {yaw: lerp(.2, .92, smooth(p)), pitch: lerp(.16, .5, smooth(p)), dist: fit(1.5, 1.16, v), ty: .02, fov: FOV}; }
  look() { return {fog: .3, blur: 2.8, glow: .19, gain: 1.1, mark: -1, lines: [{name: 'cube-rings', alpha: 1}, {name: 'cube-far', alpha: 1}]}; }
  tags() {
    const out = [], tall = this.act?.view.tall, me = this.n % COUNT; if (me !== COUNT - 1 && this.front >= M.pop[me]) { const i = D.starts[me] > D.starts[me + COUNT] ? me : me + COUNT; out.push({key: 'me', cls: 'you', text: '#' + fmt(me), at: this.spot(i)}); }
    if (this.front > 13.7) { out.push({key: 'one', cls: 'teal dark', text: '5,779', at: this.spot(COUNT * 2 - 1)}); if (!tall) out.push({key: 'far', cls: 'gold under dark', text: fmt(D.starts[COUNT - 1]), at: this.spot(COUNT - 1)}); }
    if (this.front > 13.7) for (const [e, t] of tall ? [[18, '10¹⁸']] : [[9, '10⁹'], [18, '10¹⁸']]) { const r = RADIUS(e), a = 2.2; out.push({key: 'r' + e, cls: 'tick small', text: t, at: [r * cos(a), LEVEL(14), r * sin(a)]}); }
    return out;
  }
  tell(i) { if (i < 0) return ''; const m = i % COUNT; return `${fmt(D.starts[i])} · #${fmt(m)} · ${M.pop[m]} of 14 prime · ${i < COUNT ? 'composite' : 'prime'} at +90`; }
}
