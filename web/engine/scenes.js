// Prime Atlas · Research Engine · its pictures
// Everything is computed from snapshot.json and windows.tsv, so a newer snapshot changes the pictures by itself.
import {CAPACITY, clamp, lerp, smooth} from '../world/engine.js';
import * as M from '../world/math.js';
import {C, Cloud, Strokes} from '../world/forms.js';
import {Scene, FOV, fit} from '../world/scenes.js';

const {COUNT, SITES, childZ, pop, fmt} = M, TAU = Math.PI * 2, {sin, cos, sqrt, min, max, floor, exp, abs, round} = Math;
const mix = (a, b, t) => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t], frac = x => x - floor(x), GOLDEN = .6180339887498949;
const ball = m => { const y = 1 - 2 * frac(m * GOLDEN + .31), a = TAU * frac(m * .7548776662466927), r = sqrt(max(0, 1 - y * y)); return [r * cos(a), y, r * sin(a)]; };       // even directions on a sphere
const DIR = Array.from({length: CAPACITY}, (_, m) => ball(m)), DEEP = Float32Array.from({length: CAPACITY}, (_, m) => Math.cbrt(frac(m * .5497004779 + .17)));
const minus = n => String(n).replace('-', '−');

// ==== The data. A pattern has 16 bits: +4 first, then the other offsets, +90 and +100 last. starts[w] is a BigInt, or null when it has not been observed.
export const D = {snap: null, starts: null, ends: new Uint8Array(COUNT), both: new Uint8Array(CAPACITY), classes: [0, 0, 0, 0, 0], all: -1, none: 15};     // up to 'all' primes every history has four endings, from 'none' primes on no history has
export function read(snap, table) {
  const lines = table.trim().split(/\r?\n/), starts = Array(65536).fill(null); if (lines.shift() !== 'pattern\tstarting_prime') throw Error('Unexpected table');
  for (const line of lines) { if (!/^[01]{16}\t[1-9]\d{1,18}$/.test(line)) throw Error('Unexpected row'); const [word, p] = line.split('\t'), w = parseInt([...word].reverse().join(''), 2); if (starts[w] !== null) throw Error('Repeated pattern'); starts[w] = BigInt(p); if (starts[w] % 210n !== 109n) throw Error('Unexpected residue'); }
  D.classes.fill(0); D.snap = snap; D.starts = starts;
  for (let m = 0; m < COUNT; m++) { let n = 0; for (let e = 0; e < 4; e++) if (starts[m | e << 14] !== null) n++; D.ends[m] = n; D.classes[n]++; for (const end of [0, 1]) D.both[m + end * COUNT] = +(starts[m | end << 14] !== null && starts[m | end << 14 | 32768] !== null); }
  const four = Array(15).fill(0), size = Array(15).fill(0); for (let m = 0; m < COUNT; m++) { size[pop[m]]++; if (D.ends[m] === 4) four[pop[m]]++; } D.all = -1; while (D.all < 14 && four[D.all + 1] === size[D.all + 1]) D.all++; D.none = 15; while (D.none && !four[D.none - 1]) D.none--;
  if (D.classes[0] || D.classes[1] || lines.length !== snap.windows.total || String(D.classes.slice(2)) !== String(snap.windows.classes)) throw Error('The table does not match the snapshot');
}

// ==== The histories: a cube of 32,768 lights through +90, the same cube with one light for each history, and the histories sorted by their number of primes.
const S = .0535, X = new Uint8Array(COUNT), Y = new Uint8Array(COUNT), Z = new Uint8Array(COUNT);
for (let m = 0; m < COUNT; m++) { const c = M.cell(m); X[m] = c[0]; Y[m] = c[1]; Z[m] = c[2]; }
export const cellOf = m => [X[m], Y[m], Z[m]];
const TURN = .62, ACROSS = [cos(TURN), 0, -sin(TURN)], place = (x, y) => [ACROSS[0] * x, y, ACROSS[2] * x];      // the plane that faces the camera beside the switches
const TONE = [0, 0, C.blue, C.teal, C.gold], SHINE = [0, 0, .5, .62, .9], SIZE = [0, 0, .0088, .0108, .0126], ORB = 240, LEAVES = 4;
const leaf = e => place(((e & 1) * 2 + (e >> 1) - 1.5) * .56, 1.46), node = a => place((a * 2 - 1) * .56, 1.22), ROOT = [0, 1.03, 0], STEM = .94;
const COLUMN = {wide: 9, deep: 9, gap: .0168, step: .188, rise: .037, low: -.78}, columnX = k => (k - 7) * COLUMN.step;

export class Histories extends Scene {
  build() {
    this.count = CAPACITY; this.adopt(new Cloud()); this.sel = this.n % COUNT; this.pair = this.pairGoal = 1; this.sort = this.sortGoal = 0; this.fork = this.forkGoal = 0; this.keep = [1, 1, 1, 1, 1]; this.filter = 0; this.lab = false;
    // Columns by number of primes. Within a column the histories with four endings lie at the bottom.
    this.home = new Float32Array(COUNT * 3); const {wide, deep, gap, rise, low} = COLUMN, rows = Array.from({length: 15}, () => []); for (let m = 0; m < COUNT; m++) rows[pop[m]].push(m);
    this.tops = rows.map((list, k) => { list.sort((a, b) => D.ends[b] - D.ends[a] || a - b); list.forEach((m, i) => { const q = i % (wide * deep); this.home.set([columnX(k) + (q % wide - (wide - 1) / 2) * gap, low + floor(i / (wide * deep)) * rise, (floor(q / wide) - (deep - 1) / 2) * gap], m * 3); }); return low + Math.ceil(list.length / (wide * deep)) * rise; });
    const s = new Strokes(), w = columnX(14.6), z = deep * gap / 2 + .05; s.seg([-w, low - .03, z], [w, low - .03, z], C.sky, .3, 1).seg([-w, low - .03, -z], [w, low - .03, -z], C.sky, .15, 1); for (let k = 0; k < 15; k++) s.seg([columnX(k), low - .03, z], [columnX(k), low - .06, z], C.sky, .5, 1);
    const reach = (a, b, c) => { if (a > b) return; const y = low - .235, l = columnX(a) - .07, r = columnX(b) + .07; s.seg([l, y, z], [r, y, z], c, .95, 1.6).seg([l, y, z], [l, y + .03, z], c, .95, 1.6).seg([r, y, z], [r, y + .03, z], c, .95, 1.6); }; reach(0, D.all, C.gold); reach(D.none, 14, C.blue); this.world.setLines('engine-base', s.data);
    const e = new Strokes(), H = 16 * S, v = n => [n & 1 ? H : -H, n & 2 ? H : -H, n & 4 ? H : -H]; for (let i = 0; i < 8; i++) for (const k of [1, 2, 4]) if (!(i & k)) e.seg(v(i), v(i + k), C.sky, .3, 1); this.world.setLines('engine-box', e.data);
    this.dirty = true;
  }
  number(n) { this.n = n; if (this.follow !== false) this.choose(n % COUNT); this.dirty = true; }
  choose(m) { if (m === this.sel) return; this.sel = m; this.dirty = true; }
  at(p, variant) {
    this.p = p; this.lab = variant === 'lab'; this.pairGoal = variant === 'open' ? 1 : 0; this.sortGoal = variant === 'few' ? clamp((p - .04) / .72, 0, 1) : 0;
    if (!this.lab && this.sel !== this.n % COUNT) this.choose(this.n % COUNT);
  }
  step(dt, now) {
    let busy = false; const go = (o, key, goal, speed) => { const d = goal - o[key]; if (!d) return; o[key] = now || abs(d) < .003 ? goal : o[key] + d * (1 - exp(-dt * speed)); this.dirty = busy = true; };
    go(this, 'pair', this.pairGoal, 7); go(this, 'sort', this.sortGoal, 7); go(this, 'fork', this.lab && this.pair < .1 && this.sort < .02 ? 1 : 0, 6); for (let c = 2; c < 5; c++) go(this.keep, c, !this.lab || !this.filter || this.filter === c ? 1 : 0, 8); return busy;
  }
  cube(m, end) { return [(X[m] - 15.5) * S, (2 * (Z[m] - 7.5) + ((childZ(Z[m], end) & 1) - .5) * this.pair) * S, (15.5 - Y[m]) * S]; }
  // The histories with few primes leave the cube first.
  gone(m) { return smooth(this.sort * 1.7 - .7 * pop[m] / 14); }
  spot(m, end = 0) { const a = this.cube(m, end), t = this.sort ? this.gone(m) : 0; if (!t) return a; const o = m * 3, h = this.home, lift = .16 * sin(Math.PI * t); return [lerp(a[0], h[o], t), lerp(a[1], h[o + 1], t) + lift, lerp(a[2], h[o + 2], t)]; }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, {pair, sel, keep, fork} = this, mine = this.n % COUNT, orbs = fork > .01 ? ORB * LEAVES : 0;
    for (let m = 0; m < COUNT; m++) {
      const c = D.ends[m], k = keep[c], q = this.spot(m, 0);
      for (let end = 0; end < 2; end++) {
        const i = m + end * COUNT, o = i * 4, chosen = m === sel; if (end && m < orbs) continue;
        const b = D.both[i]; let g = lerp(SHINE[c] * lerp(.05, 1, k), b ? .85 : .27, pair), size = lerp(SIZE[c] * lerp(.7, 1, k), b ? .0116 : .0088, pair), t = mix(TONE[c], b ? C.gold : C.sky, pair);
        if (end) { if (pair < .02) { P[o + 3] = K[o + 3] = 0; continue; } const w = this.spot(m, 1); P[o] = w[0]; P[o + 1] = w[1]; P[o + 2] = w[2]; g *= min(1, pair * 1.6); }
        else { P[o] = q[0]; P[o + 1] = q[1]; P[o + 2] = q[2]; }
        if (chosen) { size = .03; g = 2.4 * (end ? pair : 1); if (m === mine) t = C.white; }
        P[o + 3] = size; K[o] = t[0] * 255; K[o + 1] = t[1] * 255; K[o + 2] = t[2] * 255; K[o + 3] = min(255, g * 63.75);
      }
    }
    // Four lights above the cube, one for each ending. An ending that has not been observed is an empty ring.
    for (let i = 0; i < orbs; i++) { const e = i % LEAVES, seen = D.starts[sel | e << 14] !== null, at = leaf(e), o = (COUNT + i) * 4, d = DIR[i], r = .062 * DEEP[i] ** 1.4 * fork; P[o] = at[0] + d[0] * r; P[o + 1] = at[1] + d[1] * r; P[o + 2] = at[2] + d[2] * r; P[o + 3] = seen ? .0085 : 0; K[o] = C.aqua[0] * 255; K[o + 1] = C.aqua[1] * 255; K[o + 2] = C.aqua[2] * 255; K[o + 3] = seen ? min(255, .62 * fork * 63.75) : 0; }
    this.send(3, 128); this.draw();
  }
  draw() {
    const s = new Strokes(), {fork, sel} = this; if (fork > .01) {
      const p = this.spot(sel), grow = t => clamp(fork * 2.4 - t, 0, 1), curve = (a, b, t) => [lerp(a[0], b[0], smooth(t)), lerp(a[1], b[1], t), lerp(a[2], b[2], smooth(t))], line = (a, b, n, c, alpha, w, from) => { for (let i = 0; i < n; i++) s.seg(curve(a, b, i / n), curve(a, b, (i + 1) / n), c, alpha * grow(from + i / n * .5), w); };
      line(p, ROOT, 26, sel === this.n % COUNT ? C.white : TONE[D.ends[sel]], .95, 1.8, 0);
      for (const a of [0, 1]) { line(ROOT, node(a), 12, C.aqua, .85, 1.6, .5); for (const b of [0, 1]) { const e = a | b << 1, seen = D.starts[sel | e << 14] !== null; if (seen) line(node(a), leaf(e), 10, C.aqua, .85, 1.6, .9); else { for (let i = 0; i < 10; i += 2) s.seg(curve(node(a), leaf(e), i / 10), curve(node(a), leaf(e), (i + 1) / 10), C.dim, .9 * grow(.9), 1.2); const c = leaf(e); s.path(Array.from({length: 26}, (_, i) => { const u = TAU * i / 26; return [c[0] + ACROSS[0] * .058 * cos(u), c[1] + .058 * sin(u), c[2] + ACROSS[2] * .058 * cos(u)]; }), C.dim, .95 * grow(1.2), 1.3, true); } } }
    }
    this.world.setLines('engine-fork', s.data);
  }
  pose(p, v, variant) {
    if (variant === 'lab') return {yaw: TURN, pitch: .19, dist: fit(1.27, 1.72, v), ty: .4, fov: FOV};
    if (variant === 'few') { const t = smooth((p - .02) / .5); return {yaw: lerp(TURN, .22, t), pitch: lerp(.24, .15, t), dist: lerp(fit(1.24, 1.2, v), fit(1.52, 1.16, v), t), ty: lerp(0, !v.tall ? -.1 : innerWidth < 620 ? -.42 : -.3, t), fov: FOV}; }
    return {yaw: lerp(.3, TURN, smooth(p)), pitch: lerp(.42, .27, smooth(p)), dist: fit(1.24, 1.24, v), fov: FOV};
  }
  look() { const s = this.sort; return {fog: lerp(.55, .25, s), blur: 2.4, glow: .17, gain: 1.12, mark: -1, lines: [{name: 'engine-box', alpha: max(0, 1 - s * 3)}, {name: 'engine-fork', alpha: 1}, {name: 'engine-base', alpha: smooth((s - .3) / .4)}]}; }
  tags(p, variant) {
    const tall = this.act?.view.tall, me = this.n % COUNT, own = this.sel === me ? 'you' : '', out = [];
    if (variant === 'open') { const a = this.spot(me, 1); return [{key: 'sel', cls: 'you', text: '#' + fmt(me), at: [a[0], a[1] + .02, a[2]]}]; }
    if (variant === 'lab') {
      if (this.fork < .6) return out; const q = this.spot(this.sel), t = clamp((STEM - q[1]) / (ROOT[1] - q[1]), 0, 1); out.push({key: 'sel', cls: own + ' stem', text: '#' + fmt(this.sel), at: [lerp(q[0], 0, smooth(t)), STEM, lerp(q[2], 0, smooth(t))]});
      for (const a of [0, 1]) { const n = node(a); out.push({key: 'n' + a, cls: a ? 'right' : 'left', text: tall ? '+90 ' + (a ? 'prime' : 'comp.') : '+90 ' + (a ? 'prime' : 'composite'), at: n}); }
      for (let e = 0; e < 4; e++) { const c = leaf(e), seen = D.starts[this.sel | e << 14] !== null, word = e >> 1 ? 'prime' : 'composite'; out.push({key: 'l' + e, cls: 'leaf' + (seen ? '' : ' none'), html: tall ? `${e & 1}${e >> 1}` : '+100 ' + word + (seen ? '' : '<br>not seen'), at: [c[0], c[1] + .1, c[2]]}); }
      return out;
    }
    if (this.sort < .75) return [{key: 'sel', cls: 'you', text: '#' + fmt(me), at: this.spot(me)}];
    const z = COLUMN.deep * COLUMN.gap / 2 + .05; for (let k = 0; k < 15; k++) if (!tall || k % 2 === 0) out.push({key: 'k' + k, cls: 'tick' + (k === pop[me] ? ' you' : ''), text: k, at: [columnX(k), COLUMN.low - .13, z]});
    if (D.all >= 0) out.push({key: 'all', cls: 'gold reach', text: 'all have four', at: [(columnX(0) + columnX(D.all)) / 2, COLUMN.low - .3, z]}); if (D.none < 15) out.push({key: 'none', cls: 'blue reach', text: 'none has four', at: [(columnX(D.none) + columnX(14)) / 2, COLUMN.low - .3, z]});
    const a = this.spot(me); out.push({key: 'sel', cls: 'you', text: '#' + fmt(me), at: [a[0], a[1] + .02, a[2]]}); return out;
  }
  tell(i) {
    if (i < 0) return ''; const m = i % COUNT, end = i >= COUNT, k = pop[m];
    if (end && this.fork > .01) { const e = m % LEAVES, p = D.starts[this.sel | e << 14]; return p === null ? '' : `${e & 1 ? 'Prime' : 'Composite'} at +90, ${e >> 1 ? 'prime' : 'composite'} at +100 · starts at ${fmt(p)}`; }
    if (end && this.pair < .1) return ''; return this.pair > .5 ? `#${fmt(m)}, ${end ? 'prime' : 'composite'} at +90 · ${D.both[i] ? 'both results' : 'one result'} at +100 so far` : `#${fmt(m)} · ${this.sort > .5 ? k + (k === 1 ? ' prime' : ' primes') : M.word(m)} · ${D.ends[m]} of 4 endings`;
  }
}

// ==== The searches: nine traces. Each joins the scores of the last steps of one search, and light falls from it to its base line.
const HIGH = .56, FINE = 4, FOOT = -.34;
export class Traces extends Scene {
  build() {
    const {labs} = D.snap; this.count = CAPACITY; this.labs = labs; this.steps = labs[0].scores.length; this.rows = labs.length; this.cols = (this.steps - 1) * FINE + 1; this.deep = floor(CAPACITY / this.rows / this.cols); this.used = this.rows * this.cols * this.deep;
    this.sel = 0; this.lit = labs.map((_, r) => r ? 0 : 1); this.scrub = true; this.width = 2.06; this.dz = 2.1 / max(1, this.rows - 1); this.adopt(new Cloud()); this.dirty = true;
  }
  z(r) { return ((this.rows - 1) / 2 - r) * this.dz; }                               // the first search stands in front
  x(s) { return (s / (this.steps - 1) - .5) * this.width; }
  score(r, c) { const {scores} = this.labs[r], s = floor(c / FINE); return lerp(scores[s], scores[min(s + 1, this.steps - 1)], c % FINE / FINE); }
  at(p) { this.p = p; if (this.scrub !== false && !this.act?.moves) this.pick(min(this.rows - 1, floor(p * this.rows))); }     // a text that is read while it passes does not change by itself
  pick(r) { if (r === this.sel) return; this.sel = r; this.dirty = true; }
  step(dt, now) { let busy = false; for (let r = 0; r < this.rows; r++) { const goal = r === this.sel ? 1 : 0, d = goal - this.lit[r]; if (!d) continue; this.lit[r] = now || abs(d) < .004 ? goal : this.lit[r] + d * (1 - exp(-dt * 8)); this.dirty = busy = true; } return busy; }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, {rows, cols, deep, used, lit, steps, width} = this;
    for (let i = 0; i < CAPACITY; i++) {
      const o = i * 4; if (i >= used) { P[o + 3] = K[o + 3] = 0; continue; }
      const r = i % rows, q = floor(i / rows), c = q % cols, v = floor(q / cols), u = 1 - v / deep, w = lit[r], bead = !v && c % FINE === 0, t = mix(C.sky, C.gold, w);
      P[o] = this.x(c / FINE); P[o + 1] = FOOT + this.score(r, c) * HIGH * u ** .8; P[o + 2] = this.z(r); P[o + 3] = bead ? lerp(.0085, .0165, w) : lerp(.0066, .0088, w); K[o] = t[0] * 255; K[o + 1] = t[1] * 255; K[o + 2] = t[2] * 255; K[o + 3] = min(255, (bead ? lerp(.7, 2.2, w) : lerp(.24, .62, w) * u ** 1.7) * 63.75);
    }
    this.send(3, 128); const L = new Strokes(), a = -width / 2, b = -a;
    for (let r = 0; r < rows; r++) { const z = this.z(r), w = lit[r], t = mix(C.sky, C.gold, w); L.seg([a, FOOT, z], [b, FOOT, z], t, lerp(.22, .6, w), 1); L.path(this.labs[r].scores.map((s, i) => [this.x(i), FOOT + s * HIGH, z]), t, lerp(.6, 1, w), lerp(1.1, 2, w)); if (w > .02) L.seg([a, FOOT + HIGH, z], [b, FOOT + HIGH, z], C.gold, .34 * w, 1, 0, 30).seg([b, FOOT, z], [b, FOOT + HIGH, z], C.gold, .34 * w, 1); }
    this.world.setLines('engine-rows', L.data);
  }
  pose(p, v) { return {yaw: lerp(.5, .16, smooth(p)), pitch: lerp(.62, .5, p), dist: v.tall ? fit(1.5, 1.24, v) : fit(1.7, 1.42, v), tx: v.tall ? 0 : -.27, ty: v.tall ? -.05 : lerp(-.17, -.05, p), fov: FOV}; }
  look() { return {fog: .3, blur: 2.2, glow: .2, gain: 1.1, mark: -1, lines: [{name: 'engine-rows', alpha: 1}]}; }
  tags() {
    const tall = this.act?.view.tall || innerWidth < 1200, a = -this.width / 2, b = -a, out = [], {n} = D.snap.labs[max(0, this.sel)], z = this.z(max(0, this.sel)), front = this.z(0) + .1;
    if (this.sel >= 0) out.push({key: 'one', cls: 'side0 small', text: '1', at: [b + .035, FOOT + HIGH, z]}, {key: 'zero', cls: 'side0 small', text: '0', at: [b + .035, FOOT, z]});
    for (let r = 0; r < this.rows; r++) if (!tall || r === this.sel) out.push({key: 'name' + r, cls: 'small ' + (tall ? 'side0 gold' : r === this.sel ? 'left gold' : 'left'), text: this.labs[r].name, at: [a, FOOT + (tall ? HIGH + .09 : 0), this.z(r)]});
    if (!tall) out.push({key: 'from', cls: 'tick small', text: `step ${n - this.steps + 1}`, at: [a + .1, FOOT - .06, front]}, {key: 'to', cls: 'tick small', text: `step ${n}`, at: [b - .1, FOOT - .06, front]}); return out;
  }
  rowAt(i) { return i < 0 || i >= this.used ? -1 : i % this.rows; }
  tell(i) { const r = this.rowAt(i); if (r < 0) return ''; const s = round(floor(i / this.rows) % this.cols / FINE), l = this.labs[r]; return `${l.name}, step ${l.n - this.steps + 1 + s}: score ${l.scores[s]}`; }
}
// ==== The forecasts: two columns for each question, as high as the mean loss. Beads are the later blocks.
const UP = 4.1, FLOOR = -.62, HALFWAY = .25;
export const losses = s => { const {scale} = D.snap.learning, f = s.forward, q = f.n * scale * scale; return {ref: f.ref / q, rule: f.loss / q, gain: (f.ref - f.loss) / q}; };
export class Losses extends Scene {
  build() {
    const list = this.list = D.snap.learning.streams, n = this.per = list.length; this.adopt(new Cloud()); this.sel = 0; this.lit = list.map((_, j) => j ? 0 : 1); this.scrub = true; this.gap = 2.7 / n; this.grow = 0; this.growGoal = 1;
    const beads = list.reduce((t, s) => t + s.forward.rounds, 0), each = 34, left = COUNT - beads * each, heights = list.flatMap(s => { const l = losses(s); return [l.ref, l.rule]; }), total = heights.reduce((a, b) => a + b, 0);
    this.of = new Int16Array(COUNT); this.kind = new Uint8Array(COUNT); this.at3 = new Float32Array(COUNT * 3); this.heights = heights; let i = 0;
    const grain = (k, s, step) => frac(k * step + .5 + .22 * frac(sin(k * 12.9898 + s) * 43758.5453)); heights.forEach((h, c) => { const m = c === heights.length - 1 ? left - i : round(left * h / total); for (let k = 0; k < m; k++, i++) { const a = TAU * grain(k, 1, .6710436067037893), r = .083 * sqrt(grain(k, 2, .5497004779019703)); this.of[i] = c; this.at3.set([r * cos(a), grain(k, 3, .8191725133961645), r * sin(a)], i * 3); } });
    list.forEach((s, j) => { const {rounds, wins} = s.forward; for (let b = 0; b < rounds; b++) for (let k = 0; k < each; k++, i++) { const d = DIR[i], r = .021 * DEEP[i], row = 7; this.of[i] = j; this.kind[i] = b < wins ? 1 : 2; this.at3.set([(b % row - (min(row, rounds) - 1) / 2) * .05 + d[0] * r, d[1] * r, .3 + floor(b / row) * .055 + d[2] * r], i * 3); } });
    const L = new Strokes(), y = FLOOR + HALFWAY * UP, w = this.gap * n / 2; L.seg([-w, y, 0], [w, y, 0], C.white, .55, 1.2, 0, 40); for (let j = 0; j < n; j++) { const x = this.x(j); L.path(Array.from({length: 5}, (_, q) => [[x - .2, FLOOR, -.12], [x + .2, FLOOR, -.12], [x + .2, FLOOR, .12], [x - .2, FLOOR, .12], [x - .2, FLOOR, -.12]][q]), C.sky, .3, 1); } this.world.setLines('engine-half', L.data); this.dirty = true;
  }
  x(j) { return (j - (this.per - 1) / 2) * this.gap; }
  at(p) { this.p = p; if (this.scrub !== false && !this.act?.moves) this.pick(min(this.per - 1, floor(p * this.per))); }
  pick(j) { if (j === this.sel) return; this.sel = j; this.dirty = true; }
  step(dt, now) { let busy = false; for (let j = 0; j < this.per; j++) { const goal = j === this.sel ? 1 : 0, d = goal - this.lit[j]; if (!d) continue; this.lit[j] = now || abs(d) < .004 ? goal : this.lit[j] + d * (1 - exp(-dt * 8)); this.dirty = busy = true; } return busy; }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, {of, kind, at3, heights, lit, list} = this;
    for (let i = 0; i < COUNT; i++) {
      const o = i * 4, q = i * 3, c = of[i]; let j, t, g, size;
      if (kind[i]) { j = c; t = kind[i] === 1 ? C.teal : C.orange; g = .8; size = .0078; P[o] = this.x(j) + at3[q]; P[o + 1] = FLOOR + .03 + at3[q + 1]; P[o + 2] = at3[q + 2]; }
      else { j = c >> 1; const rule = c & 1, ahead = heights[c | 1] < heights[c & ~1], u = at3[q + 1]; t = rule ? ahead ? C.teal : C.orange : C.sky; g = (rule ? .62 : .34) * (u > .985 ? 2 : 1); size = .0092; P[o] = this.x(j) + (rule ? .1 : -.1) + at3[q]; P[o + 1] = FLOOR + u * heights[c] * UP; P[o + 2] = at3[q + 2]; }
      g *= lerp(.42, 1.12, lit[j]); P[o + 3] = size; K[o] = t[0] * 255; K[o + 1] = t[1] * 255; K[o + 2] = t[2] * 255; K[o + 3] = min(255, g * 63.75);
    }
    this.send();
  }
  pose(p, v) { return {yaw: lerp(-.3, .34, smooth(p)), pitch: lerp(.3, .2, p), dist: fit(1.56, .98, v), tx: .04, ty: -.02, fov: FOV}; }
  look() { return {fog: .22, blur: 2.6, glow: .2, gain: 1.05, mark: -1, lines: [{name: 'engine-half', alpha: 1}]}; }
  tags() {
    const j = max(0, this.sel), l = losses(this.list[j]), x = this.x(j), w = this.gap * this.per / 2, name = s => this.act?.view.tall ? '' : s + '<br>';
    return [{key: 'half', cls: 'side0', text: '0.25', at: [w + .03, FLOOR + HALFWAY * UP, 0]}, {key: 'ref', cls: 'blue pillar', html: name('reference') + l.ref.toFixed(4), at: [x - .12, FLOOR + l.ref * UP + .03, 0]}, {key: 'rule', cls: (l.gain > 0 ? 'teal' : 'miss') + ' pillar rule', html: name('rule') + l.rule.toFixed(4), at: [x + .12, FLOOR + l.rule * UP + .03, 0]}];
  }
  streamAt(i) { return i < 0 ? -1 : this.kind[i] ? this.of[i] : this.of[i] >> 1; }
  tell(i) { const j = this.streamAt(i); if (j < 0) return ''; const s = this.list[j], l = losses(s), f = s.forward; return this.kind[i] ? `${f.wins} of ${f.rounds} later blocks won by the rule` : this.of[i] & 1 ? `Rule: mean loss ${l.rule.toFixed(8)}` : `Reference: mean loss ${l.ref.toFixed(8)}`; }
}

// ==== The graph. Every set comes from a union of neighborhoods, in the order in which the unions appear.
export class Web extends Scene {
  build() {
    const g = D.snap.graph, {left, right} = g, cols = this.cols = g.neighbors_of_right.map(row => row.reduce((m, j) => m | 1 << j, 0)); this.g = g; this.left = left; this.V = left + right;
    const seen = new Uint8Array(1 << left), unions = this.unions = new Uint32Array(g.maximal_independent_sets); let n = 1; seen[0] = 1; for (const c of cols) { const limit = n; for (let j = 0; j < limit; j++) { const u = unions[j] | c; if (!seen[u]) { seen[u] = 1; if (n === unions.length) throw Error('More sets than recorded'); unions[n++] = u; } } } if (n !== unions.length) throw Error('Fewer sets than recorded'); this.total = n;
    this.edges = g.neighbors_of_right.flatMap((list, r) => list.map(l => [l, r])); if (this.edges.length !== g.edges || this.V !== g.vertices) throw Error('Unexpected graph');
    this.adopt(new Cloud()); this.arrange(); this.chosen = new Uint8Array(this.V); this.level = new Float32Array(this.V); this.over = -1; this.clock = 0; this.rank = 0;
    const E = this.edges.length, per = this.ball = floor(COUNT * .56 / this.V), on = this.on = per * this.V, rest = COUNT - on; this.own = new Uint16Array(COUNT); this.lane = new Float32Array(COUNT); for (let m = 0; m < COUNT; m++) { if (m < on) { this.own[m] = m % this.V; this.lane[m] = DEEP[m]; } else { const e = (m - on) % E; this.own[m] = e; this.lane[m] = (floor((m - on) / E) + frac(e * GOLDEN)) / Math.ceil(rest / E); } }
    this.pick(1); this.level.set(this.chosen); this.dirty = true;
  }
  // The right vertices with one neighbor stand with it on a double ring. The busiest right vertices are hubs above, below and in the middle. The rest forms the inner ring, along its edges.
  arrange() {
    const nb = this.g.neighbors_of_right, {left, V} = this, right = nb.length, at = this.place = Array(V), taken = new Set(), hubs = nb.map((l, r) => [l.length, r]).filter(q => q[0] > 3).sort((a, b) => b[0] - a[0]).map(q => q[1]), used = new Set(), pairs = [];
    nb.forEach((l, r) => { if (l.length === 1 && !taken.has(l[0])) { taken.add(l[0]); used.add(r); pairs.push([l[0], r]); } }); hubs.forEach(r => used.add(r));
    const key = l => hubs.reduce((s, r, i) => s + (nb[r].includes(l) ? 1 << i : 0), 0); pairs.sort((a, b) => key(a[0]) - key(b[0]) || a[0] - b[0]);
    pairs.forEach(([l, r], i) => { const a = TAU * i / pairs.length; at[l] = [.84 * cos(a), 0, .84 * sin(a)]; at[left + r] = [1.16 * cos(a), 0, 1.16 * sin(a)]; }); const HUBS = [[0, -.92, 0], [0, .92, 0], [0, 0, 0]]; hubs.forEach((r, i) => at[left + r] = HUBS[i] ?? [0, .92 + .2 * (i - 2), 0]);
    const inner = [], free = [...Array(left).keys()].filter(l => !taken.has(l)), next = v => v < left ? nb.flatMap((l, r) => !used.has(r) && l.includes(v) ? [left + r] : []) : nb[v - left].filter(l => !taken.has(l)), walk = v => { if (inner.includes(v)) return; inner.push(v); for (const w of next(v)) walk(w); }; for (const d of [1, 0, 2, 3]) for (const l of free) if (next(l).length === d) walk(l); for (let r = 0; r < right; r++) if (!used.has(r)) walk(left + r);
    inner.forEach((v, i) => { const a = TAU * (i + .5) / inner.length; at[v] = [.42 * cos(a), 0, .42 * sin(a)]; }); this.hubs = hubs.map(r => left + r);
  }
  get size() { return this.total; }
  // Set number k, counted from 1. Both sides follow from one union of neighborhoods.
  pick(k) {
    k = clamp(round(k), 1, this.total); if (k === this.rank) return; this.rank = k; const u = this.unions[k - 1], {left, cols, chosen} = this; for (let l = 0; l < left; l++) chosen[l] = u >> l & 1 ? 0 : 1; cols.forEach((c, r) => chosen[left + r] = c & ~u ? 0 : 1); this.dirty = true;
  }
  // Checked from the edges alone: no edge inside the set, and every other vertex next to a chosen one.
  verify() { const {chosen, left, V} = this, met = new Uint8Array(V); let inside = 0; for (const [l, r] of this.edges) { if (chosen[l] && chosen[left + r]) inside++; if (chosen[l]) met[left + r] = 1; if (chosen[left + r]) met[l] = 1; } let out = 0, touched = 0; for (let v = 0; v < V; v++) if (!chosen[v]) { out++; touched += met[v]; } return {inside, out, touched, size: V - out, ok: !inside && touched === out}; }
  sides() { const {chosen, left, V} = this, list = (a, b) => { const o = []; for (let v = a; v < b; v++) if (chosen[v]) o.push(v - a); return o; }; return [list(0, left), list(left, V)]; }
  at(p) { this.p = p; if (this.scrub !== false) this.pick(1 + (this.total - 1) * clamp((p - .05) / .8, 0, 1)); }
  step(dt, now) { let busy = false; const q = now ? 1 : 1 - exp(-dt * 11); for (let v = 0; v < this.V; v++) { const d = this.chosen[v] - this.level[v]; if (!d) continue; this.level[v] = abs(d) < .004 ? this.chosen[v] : this.level[v] + d * q; this.dirty = busy = true; } return busy; }
  frame(time, dt) { this.clock += dt; const {lane, own, edges, level, left, on} = this; for (let m = on; m < COUNT; m++) { const [l, r] = edges[own[m]], s = level[l] - level[left + r]; if (s) { const u = lane[m] + s * dt * .05; lane[m] = u - floor(u); } } this.dirty = true; return true; }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, {own, lane, place: at, level, edges, left, on, over, clock} = this;
    for (let m = 0; m < COUNT; m++) {
      const o = m * 4; let c, g;
      if (m < on) { const v = own[m], p = at[v], L = level[v], big = this.hubs.includes(v) ? 1.7 : 1, r = (.03 + .012 * L + (v === over ? .02 : 0)) * big * lane[m], d = DIR[m], a = clock * .4 + lane[m] * 6, cs = cos(a), sn = sin(a); P[o] = p[0] + (d[0] * cs - d[2] * sn) * r; P[o + 1] = p[1] + d[1] * r; P[o + 2] = p[2] + (d[0] * sn + d[2] * cs) * r; P[o + 3] = .0074 + .0026 * L; c = mix(C.sky, C.gold, L); g = .42 + 1.0 * L; }
      else { const [l, r] = edges[own[m]], a = at[l], b = at[left + r], u = lane[m], A = level[l], B = level[left + r], lit = max(A, B), w = A >= B ? u : 1 - u; P[o] = lerp(a[0], b[0], u); P[o + 1] = lerp(a[1], b[1], u); P[o + 2] = lerp(a[2], b[2], u); P[o + 3] = .0056 + .001 * lit; c = mix(C.sky, mix(C.gold, C.teal, smooth(w)), lit); g = .16 + (.8 - .62 * w) * lit; if (over >= 0) g *= l === over || left + r === over ? 2 : .4; }
      K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, g * 63.75);
    }
    this.send();
  }
  vertex(i) { return i >= 0 && i < this.on ? this.own[i] : -1; }
  hot(i) { const v = this.vertex(i); if (v !== this.over) { this.over = v; this.dirty = true; } }
  name(v) { return v < this.left ? `Left ${v}` : `Right ${v - this.left}′`; }
  pose(p, v) { return {yaw: .35 + p * .9, pitch: lerp(.5, .3, smooth(p)), dist: fit(1.32, 1.12, v), fov: FOV}; }
  look() { return {fog: .3, blur: 2.6, glow: .2, gain: 1.05, mark: -1}; }
  tags() { const tall = this.act?.view.tall, out = []; for (let v = 0; v < this.V; v++) { const hub = this.hubs.includes(v); if (tall && !hub) continue; const p = this.place[v]; out.push({key: 'v' + v, cls: 'tick small soft' + (this.chosen[v] ? ' gold' : ''), text: v < this.left ? v : v - this.left + '′', at: [p[0], p[1] + (hub ? p[1] < 0 ? -.12 : .12 : .088), p[2]]}); } return out; }
  tell(i) { const v = this.vertex(i); return v < 0 ? '' : `${this.name(v)} · ${this.chosen[v] ? 'in the set' : 'outside the set'}`; }
}

// ==== The first represented prime. Pipe y is 17,737 + 2y². A composite number breaks into equal parts.
export const Q = 17737, LAST = 45, value = y => Q + 2 * y * y, least = n => { for (let d = 2; d * d <= n; d++) if (n % d === 0) return d; return n; };
export const PIPES = Array.from({length: LAST}, (_, i) => { const n = value(i + 1), d = least(n); return {y: i + 1, n, d, prime: d === n}; }), SIEVE = [...new Set(PIPES.filter(q => !q.prime).map(q => q.d))].sort((a, b) => a - b);
export const leftAfter = k => PIPES.filter(q => q.prime || SIEVE.indexOf(q.d) >= k).length;
const TALL = 1.72, PIPE = .0605;
export class Pipes extends Scene {
  build() { this.adopt(new Cloud()); this.per = floor(COUNT / LAST); this.levels = floor(this.per / 4); this.front = this.frontGoal = 0; this.sel = LAST; this.hit = new Float32Array(LAST); this.order = PIPES.map(q => q.prime ? 1e9 : SIEVE.indexOf(q.d)); const L = new Strokes(), w = PIPE * LAST / 2 + .04; L.seg([-w, -TALL / 2 - .02, .05], [w, -TALL / 2 - .02, .05], C.sky, .35, 1); this.world.setLines('engine-ground', L.data); this.dirty = true; }
  x(y) { return (y - (LAST + 1) / 2) * PIPE; }
  high(n) { return n / value(LAST) * TALL; }
  at(p) { this.p = p; if (this.scrub !== false) this.frontGoal = clamp((p - .06) / .76, 0, 1) * SIEVE.length; }
  pick(y) { if (y === this.sel) return; this.sel = y; this.dirty = true; }
  get done() { return floor(this.front + .02); }                                     // how many primes have been tried completely
  step(dt, now) { const d = this.frontGoal - this.front; if (!d) return false; this.front = now || abs(d) < .004 ? this.frontGoal : this.front + d * (1 - exp(-dt * 7)); this.dirty = true; return true; }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, {per, levels, front, order, sel} = this, over = front >= SIEVE.length - .02;
    for (let i = 0; i < COUNT; i++) {
      const o = i * 4, c = i % LAST, j = floor(i / LAST); if (j >= levels * 4) { P[o + 3] = K[o + 3] = 0; continue; }
      const q = PIPES[c], h = this.high(q.n), hit = clamp((front - order[c]) * 1.7 - .7 * c / LAST, 0, 1), flash = q.prime ? 0 : 4 * hit * (1 - hit), mine = q.y === sel, lv = floor(j / 4); let t = (lv + .5) / levels;
      if (hit > 0) { const s = floor(t * q.d), u = frac(t * q.d), gap = .34 * smooth(hit); t = (s + .5 + (u - .5) * (1 - gap)) / q.d; }
      P[o] = this.x(q.y) + ((j & 1) - .5) * .021; P[o + 1] = -TALL / 2 + t * h; P[o + 2] = ((j >> 1 & 1) - .5) * .021;
      const won = q.prime && over, tone = won ? C.gold : mix(mix(C.teal, C.orange, flash), C.blue, smooth(hit * 2 - 1)), g = won ? 1.25 : lerp(lerp(.62, .32, hit), 1.5, flash * .7) * (mine ? 1.9 : 1); P[o + 3] = won ? .0135 : mine ? .0112 : .0094; K[o] = tone[0] * 255; K[o + 1] = tone[1] * 255; K[o + 2] = tone[2] * 255; K[o + 3] = min(255, g * 63.75);
    }
    this.send();
  }
  pipeAt(i) { return i < 0 || floor(i / LAST) >= this.levels * 4 ? 0 : i % LAST + 1; }
  pose(p, v) { return {yaw: lerp(.55, -.18, smooth(p)), pitch: lerp(.12, .07, p), dist: fit(1.54, v.tall ? 1.24 : 1.1, v), tx: .05, ty: !v.tall ? .02 : innerWidth < 620 ? -.22 : -.13, fov: FOV}; }
  look() { return {fog: .3, blur: 2.4, glow: .19, gain: 1.05, mark: -1, lines: [{name: 'engine-ground', alpha: 1}]}; }
  tags() {
    const tall = this.act?.view.tall, out = [], q = PIPES[this.sel - 1], top = n => -TALL / 2 + this.high(n) + .03; for (const y of tall ? [1, 15, 30, 45] : [1, 5, 10, 15, 20, 25, 30, 35, 40, 45]) out.push({key: 'y' + y, cls: 'tick', text: y, at: [this.x(y), -TALL / 2 - .1, .05]});
    out.push({key: 'sel', cls: q.prime && this.done === SIEVE.length ? 'gold' : '', text: fmt(q.n), at: [this.x(q.y), top(q.n), 0]}); return out;
  }
  tell(i) { const y = this.pipeAt(i); if (!y) return ''; const q = PIPES[y - 1]; return `y = ${y}: ${fmt(q.n)} ${q.prime ? 'is prime' : `= ${fmt(q.d)} × ${fmt(q.n / q.d)}`}`; }
}
export const signed = (x, d) => (x < 0 ? '−' : '+') + minus(abs(x).toFixed(d));
