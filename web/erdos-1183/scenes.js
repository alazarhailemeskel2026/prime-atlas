// Prime Atlas · Erdős–Ulam problem 1183, Part I · the pictures
// Every family that lights up is computed here: for four elements from the list of all closed families, for 14 elements with world/rules.js.
import {CAPACITY, clamp, lerp, smooth} from '../world/engine.js';
import * as M from '../world/math.js';
import * as F from '../world/forms.js';
import * as R from '../world/rules.js';
import {Lantern, Scene, FOV, fit} from '../world/scenes.js';

const {COUNT, fmt, pop} = M, {C, Strokes, Cloud} = F, TAU = Math.PI * 2, GOLDEN = Math.PI * (3 - Math.sqrt(5)), {sin, cos, sqrt, min, max, floor} = Math;
const tone = amber => amber ? C.gold : C.teal, BOTH = C.gold.map((v, i) => (v + C.teal[i]) / 2);
const ball = (i, n) => { const y = 1 - 2 * (i + .5) / n, r = sqrt(max(0, 1 - y * y)), a = i * GOLDEN; return [r * cos(a), y, r * sin(a)]; };       // even directions on a sphere
const noise = (i, seed) => { let n = Math.imul(i + 1, 747796405) + Math.imul(seed, 1403630843) | 0; n = Math.imul((n >>> ((n >>> 28) + 4)) ^ n, 277803737); return ((n >>> 22) ^ n) >>> 0; }, coin = (i, seed) => noise(i, seed) >>> 31, chance = (i, seed) => noise(i, seed) / 2 ** 32;
const need = (ok, why) => { if (!ok) throw Error('Check failed: ' + why); };

// ==== Four elements. A set is a bitmask from 0 to 15, bit 0 for the element 1. A coloring and a family are bitmasks of sets.
// best[f] is a largest closed family inside f. Among equals it takes the same one as lattice.js, the first version of this example.
const FULL = 65535, DIAMOND = 1 << 0 | 1 << 3 | 1 << 12 | 1 << 15;
export const four = (() => {
  const best = new Uint16Array(FULL + 1), count = new Uint8Array(FULL + 1), want = Array.from({length: 256}, (_, k) => 1 << ((k >> 4) | (k & 15)) | 1 << ((k >> 4) & (k & 15)));
  const closed = f => { for (let l = f; l;) { const a = 31 - Math.clz32(l); l ^= 1 << a; for (let r = l; r; r &= r - 1) { const n = want[a << 4 | 31 - Math.clz32(r & -r)]; if ((f & n) !== n) return false; } } return true; };
  for (let f = 1; f <= FULL; f++) {                                   // a family that is not closed: leave out one set at a time, those cases are ready
    count[f] = count[f & f - 1] + 1; if (closed(f)) { best[f] = f; continue; }
    let pick = 0; for (let bits = f; bits; bits &= bits - 1) { const c = best[f ^ bits & -bits]; if (count[c] > count[pick] || count[c] === count[pick] && (c === DIAMOND || pick !== DIAMOND && c < pick)) pick = c; } best[f] = pick;
  }
  return {best, count};
})();
const digits = a => [1, 2, 3, 4].filter(i => a >> i - 1 & 1);
export const label = a => a ? digits(a).join('') : '∅', named = a => a ? `{${digits(a).join(', ')}}` : '∅';
export const ORDER = Array.from({length: 16}, (_, a) => a).sort((a, b) => pop[a] - pop[b] || (label(a) < label(b) ? -1 : 1));       // ∅, 1, 2, 3, 4, 12, 13, 14, 23, 24, 34, 123, …
export const judge = c => { const a = four.best[c], m = four.best[FULL ^ c], x = four.count[a], y = four.count[m]; return {amber: x, mint: y, best: max(x, y), wins: x >= y, family: x >= y ? a : m}; };
// Coloring number i, 0 to 32,767. The empty set is amber. The 14 digits of i % 16,384, from the left, color the sets between, 1 for amber. From 16,384 on the full set is mint.
export const coloring = i => ORDER.reduce((c, a, k) => c | (k === 0 ? 1 : k === 15 ? +(i < COUNT) : i >> 14 - k & 1) << a, 0);
const some = test => ORDER.reduce((c, a) => c | test(pop[a]) << a, 0);
export const ALTERNATING = some(k => k % 2 === 0), MINIMUM = some(k => k === 0 || k === 2);
// How many of the 65,536 colorings have a largest closed family of 0, 1, 2, … 16 sets.
export const TALLY = Array(17).fill(0); for (let c = 0; c <= FULL; c++) TALLY[max(four.count[four.best[c]], four.count[four.best[FULL ^ c]])]++;
need(TALLY.join() === '0,0,0,248,8806,15784,25680,5532,6762,1342,1136,0,244,0,0,0,2', 'colorings of four elements');

// The 16 sets, amber as balls and mint as cubes of light. Every element pushes its sets in one direction, so two sets, their union and their intersection
// make a parallelogram. These directions keep all 16 apart while the picture turns.
const PUSH = [[-.85, -.5], [-.25, .2], [.25, .2], [.85, -.5]], EACH = COUNT / 16;
export class Four extends Scene {
  build() {
    this.spot = Array.from({length: 16}, (_, a) => { let x = 0, z = 0; for (let i = 0; i < 4; i++) { const s = (a >> i & 1) - .5; x += s * PUSH[i][0]; z += s * PUSH[i][1]; } return [x, (pop[a] - 2) * .47, z]; });
    this.dir = Array.from({length: EACH}, (_, i) => ball(i, EACH)); this.box = this.dir.map(d => { const k = .8 / max(...d.map(Math.abs)); return d.map(v => v * k); }); this.adopt(new Cloud()); this.near = -1; this.fresh = 1; this.color = -1; this.show(ALTERNATING, 0);
  }
  show(c, ms = 420) {
    if (c === this.color) return; this.color = c; const {family: f, wins} = this.now = judge(c), L = new Strokes(), {spot} = this; this.repaint(() => this.balls(), ms); this.fresh = ms ? 0 : 1;
    for (let a = 0; a < 16; a++) for (let i = 0; i < 4; i++) if (!(a >> i & 1)) L.seg(spot[a], spot[a | 1 << i], C.dim, .5, 1);
    const inside = ORDER.filter(a => f >> a & 1); for (const a of inside) for (const b of inside) if (a !== b && (a & b) === a && !inside.some(c => c !== a && c !== b && (a & c) === a && (c & b) === c)) L.seg(spot[a], spot[b], tone(wins), 1, 3);
    this.world.setLines('four', L.data); this.changed?.(this);
  }
  balls() {
    const {color, now, near, dir, box, spot, cloud} = this;
    for (let a = 0; a < 16; a++) { const on = now.family >> a & 1, r = (on ? .098 : .07) * (a === near ? 1.16 : 1), [x, y, z] = spot[a], amber = color >> a & 1, form = amber ? dir : box, c = tone(amber); for (let i = 0; i < EACH; i++) { const d = form[i]; cloud.put(a * EACH + i, x + d[0] * r, y + d[1] * r, z + d[2] * r, on ? .0098 : .0072, c, on ? 1.15 : .34); } }
  }
  toggle(a) { this.show(this.color ^ 1 << a); }
  hot(i) { const a = i < 0 ? -1 : floor(i / EACH); if (a === this.near) return; this.near = a; this.repaint(() => this.balls(), 140); }
  step(dt, now) { if (this.fresh >= 1) return false; this.fresh = now ? 1 : min(1, this.fresh + dt / .4); return true; }
  pose(p, v) { return {yaw: lerp(-.3, .22, p), pitch: .32, dist: fit(1.2, 1.17, v), fov: FOV}; }
  look() { return {lines: [{name: 'four', alpha: .3 + .7 * smooth(this.fresh)}], blur: 2, glow: .17, mark: -1}; }
  tags() { return ORDER.map(a => ({key: 's' + a, cls: 'set' + (this.now.family >> a & 1 ? ' in' : ''), text: label(a), at: this.spot[a]})); }
  tell(i) { if (i < 0) return ''; const a = floor(i / EACH); return `${a ? named(a) : 'The empty set'} is ${this.color >> a & 1 ? 'amber' : 'mint'}${this.now.family >> a & 1 ? ', in the family' : ''}. Select it to change its color.`; }
}

// ==== All colorings of the 16 sets. Two colorings that only exchange amber and mint share one light. It stands as high as its largest closed family.
const LEVELS = [3, 4, 5, 6, 7, 8, 9, 10, 12, 16], HIGH = k => (k - 3) * .162 - .93, WIDE = n => .0101 * sqrt(n), SKY = 1.62;
export class All extends Scene {
  build() {
    this.count = CAPACITY; this.adopt(new Cloud()); this.end = new Float32Array(CAPACITY * 3); this.from = new Float32Array(CAPACITY * 3); this.late = new Float32Array(CAPACITY); const team = this.team = new Map(LEVELS.map(k => [k, []])), {cloud, end, from} = this;
    for (let i = 0; i < CAPACITY; i++) { const j = judge(coloring(i)); team.get(j.best).push([j.amber - j.mint, i]); }
    for (const [k, T] of team) { T.sort((a, b) => b[0] - a[0] || a[1] - b[1]); T.forEach(([d, i], q) => { const r = WIDE(T.length) * sqrt((q + .5) / T.length), a = q * GOLDEN; end.set([r * cos(a), HIGH(k), r * sin(a)], i * 3); cloud.put(i, 0, 0, 0, k === 3 ? .017 : .0092, d > 0 ? C.gold : d < 0 ? C.teal : BOTH, k === 3 ? 2 : .5); }); }
    for (let i = 0; i < CAPACITY; i++) { const r = 1.25 * sqrt(chance(i, 1)), a = TAU * chance(i, 2); from.set([r * cos(a), SKY + .5 * chance(i, 3), r * sin(a)], i * 3); this.late[i] = .18 * chance(i, 4); }
    const L = new Strokes(); for (const k of [1, 2]) L.path(Array.from({length: 72}, (_, i) => [.2 * cos(TAU * i / 72), HIGH(k), .2 * sin(TAU * i / 72)]), C.dim, .8, 1, true, 5); this.world.setLines('none', L.data); this.shown = -1; this.send(2, 128);
  }
  // They fall together, and each one stops at its own height.
  at(p) {
    this.p = p; const u = clamp(p / .66, 0, 1); if (u === this.shown) return; this.shown = u; const P = this.cloud.pos, {end: E, from: S, late} = this; this.down = 0;
    for (let i = 0; i < CAPACITY; i++) { const o = i * 4, q = i * 3, y0 = S[q + 1], y = max(E[q + 1], y0 - (y0 - HIGH(3) + .02) * clamp(u * 1.18 - late[i], 0, 1)); if (y === E[q + 1]) this.down++; const e = smooth(clamp((y0 - y) / (y0 - E[q + 1]), 0, 1)); P[o] = lerp(S[q], E[q], e); P[o + 1] = y; P[o + 2] = lerp(S[q + 2], E[q + 2], e); }
    this.send(1, 128);
  }
  get landed() { return this.p > .64; }
  pose(p, v) { const e = smooth(p / .66); return {yaw: .2 + p * .5, pitch: lerp(.05, .2, e), dist: fit(v.tall ? 1.74 : 1.52, lerp(1.42, 1.32, e), v), ty: lerp(.36, -.04, e), fov: FOV}; }
  look() { return {lines: [{name: 'none', alpha: smooth((this.p - .5) / .2)}], blur: 2.2, glow: .17, fog: .16, mark: this.n, markGrow: 3.4}; }
  tags(p) {
    const v = this.world.view, h = Math.hypot(v[0], v[8]) || 1, few = this.act?.view.tall, far = few ? -1.73 : 1.28, side = k => [v[0] / h * far, HIGH(k), v[8] / h * far], o = this.n * 4, P = this.cloud.pos, out = [{key: 'you', cls: 'you', text: fmt(this.n), at: [P[o], P[o + 1], P[o + 2]]}];
    if (this.landed) { for (const k of few ? [16, 9, 6, 3] : [...LEVELS, 1, 2]) out.push({key: 'l' + k, cls: 'side tick' + (k === 3 ? ' gold' : ''), text: `${k}: ${fmt(TALLY[k])}`, at: side(k)}); if (few) out.push({key: 'l1', cls: 'side tick', text: 'fewer: 0', at: side(1.5)}); } return out;
  }
  tell(i) { if (i < 0) return ''; const {amber, mint, best} = judge(coloring(i)); return `Largest closed family ${best} sets · amber ${amber}, mint ${mint}`; }
}

// ==== The lantern of all subsets of 14 elements in the steps of the proof.
export class Lamp extends Lantern {
  build() { this.seed = 1; this.turn = 0; this.d = 2; this.own = -1; super.build(); }
  // A number as a rule: the empty set amber, then its 14 digits from the left for the sizes 1 to 14, 1 for amber.
  static rule(n) { let r = 1; for (let s = 1; s <= 14; s++) r |= (n >> 14 - s & 1) << s; return r; }
  at(p, variant) {
    this.p = p; if (variant === 'chain') return this.climb(p); if (variant === 'blocks') return this.multiply(p); this.key = '';
    if (variant === 'rule') this.show(this.own < 0 ? Lamp.rule(this.n) : this.own); else super.at(p);
  }
  number(n) { const v = this.act?.variant; if (v === 'chain' || v === 'blocks' || v === 'rule') { this.n = n; this.rule = -1; this.again(); } else super.number(n); }
  again() { this.key = ''; this.at(this.p, this.act?.variant); }
  // Change one light, also while the whole picture is fading.
  dab(i, color, glow, size) { const {cloud: {pos, col}, layer: {tween: t}} = this, o = i * 4; this.cloud.tint(i, color, glow, size); if (t) { t.p0[o + 3] = t.p1[o + 3] = pos[o + 3]; for (let k = o; k < o + 4; k++) t.c0[k] = t.c1[k] = col[k]; } }
  // ---- 15 nested sets through your set, in a coloring by coin flips
  way() {
    const some = (list, s) => list.map(e => [noise(e, s), e]).sort((a, b) => a[0] - b[0]).map(q => q[1]), sets = [0];
    for (const e of [...some(R.elements(this.n), this.turn + 101), ...some(R.elements(COUNT - 1 & ~this.n), this.turn + 501)]) sets.push(sets.at(-1) | 1 << 14 - e); return sets;
  }
  climb(p) {
    const seen = min(15, 1 + floor(clamp(p / .56, 0, 1) * 14.999)), end = p > .62, base = `chain ${this.seed} ${this.turn} ${this.n}`, key = `${base} ${seen} ${end}`; if (key === this.key) return; const fresh = !this.key?.startsWith(base + ' '); this.key = key; this.rule = -1;
    const {spot, seed} = this, color = i => coin(i, seed), way = this.way(), amber = way.filter(color).length, most = amber > 7; this.chain = {way, amber, mint: 15 - amber, seen, seenAmber: way.slice(0, seen).filter(color).length, end, most}; if (fresh) this.light(color, [], [], true);
    way.forEach((s, i) => { const on = i < seen, loses = end && !!color(s) !== most; this.dab(s, tone(color(s)), on ? loses ? .6 : 2.3 : .32, on ? loses ? .012 : .023 : .0086); }); this.send();
    const L = new Strokes(); for (let i = 1; i < seen; i++) L.seg(spot[way[i - 1]], spot[way[i]], C.sky, end ? .7 : .9, end ? 1.2 : 1.6);
    if (end) { const same = way.filter(s => !!color(s) === most); for (let i = 1; i < same.length; i++) L.seg(spot[same[i - 1]], spot[same[i]], tone(most), 1, 2.6); } this.world.setLines('lantern', L.data);
  }
  // ---- Equal steps: the sizes 0, d, 2d, … are amber. Blocks of d elements then multiply.
  multiply(p) {
    const {d} = this, all = floor(14 / d), j = min(all, floor(clamp(p / .74, 0, 1) * (all + .999))), key = `blocks ${d} ${j}`; if (key === this.key) return; this.key = key; this.rule = -1; let rule = 0; for (let s = 0; s <= all * d; s += d) rule |= 1 << s;
    const part = Array.from({length: j}, (_, b) => ((1 << d) - 1) << 14 - (b + 1) * d), sets = Array.from({length: 1 << j}, (_, I) => part.reduce((s, b, k) => I >> k & 1 ? s | b : s, 0)), pairs = []; if (j < 11) for (let I = 0; I < 1 << j; I++) for (let k = 0; k < j; k++) if (!(I >> k & 1)) pairs.push([I, I | 1 << k]);
    need(sets.every(s => rule >> pop[s] & 1), 'blocks'); this.blocks = {d, j, all, n: 1 << j}; this.light(i => rule >> pop[i] & 1, sets, pairs, true, 380);
  }
  // ---- Your own rule
  write(rule) { this.own = rule; this.key = ''; this.show(rule); }
  pose(p, v, variant) {
    const near = {pitch: .1, dist: fit(1.12, 1.27, v), fov: FOV};
    return variant === 'chain' ? {...near, yaw: .9 + p * .9} : variant === 'blocks' ? {...near, yaw: -.2 + p * .9, pitch: lerp(.1, .3, smooth(p))} : variant === 'rule' ? {...near, yaw: .3 + p * .5, pitch: .11} : super.pose(p, v);
  }
  look(p, v, variant) { return {...super.look(p, v, variant), mark: variant === 'blocks' ? -1 : this.n}; }
  tags(p, variant) {
    const out = variant === 'blocks' ? [] : super.tags(p); if (variant === 'rule') for (let k = 0; k <= 14; k++) out.push({key: 'k' + k, cls: 'side tick ' + (this.rule >> k & 1 ? 'gold' : 'teal'), text: String(k), at: this.beside(k)}); return out;
  }
  tell(i) {
    if (i < 0) return ''; const v = this.act?.variant, k = pop[i]; if (v === 'rule') return `Size ${k} is ${this.rule >> k & 1 ? 'amber' : 'mint'}. Select it to change the color.`;
    if (v === 'chain') { const q = this.chain.way.indexOf(i); return `${R.name(i)} · ${coin(i, this.seed) ? 'amber' : 'mint'}${q >= 0 ? ` · set ${q + 1} of the chain` : ''}`; } return super.tell(i);
  }
}

// ==== All rules of length 1 to 15 that begin with amber, as a tree. The rules of length L form row L, and each one continues in two ways.
// A rule stays while every beginning of it keeps the two largest families together at or below C times its length.
const ROW = 15, FIRST = L => (1 << L - 1) - 1;                      // the rules of length L are the lights FIRST(L) to FIRST(L + 1) − 1. Read the later colors as binary digits, 1 for amber.
function wordMask(length, q) {
  let r = 1;
  for (let s = 1; s < length; s++) r |= ((q >> (length - 1 - s)) & 1) << s;
  return r;
}

let totals;
function wordTotals() {
  if (totals) return totals;
  const table = new Uint16Array(CAPACITY);
  for (let k = 1; k <= ROW; k++) {
    for (let q = 0; q < (1 << (k - 1)); q++) {
      const r = wordMask(k, q);
      table[FIRST(k) + q] = R.most(r) + R.most(((1 << k) - 1) ^ r);
    }
  }
  totals = table;
  return table;
}

export class Words extends Scene {
  // The same counts power the 3D branches and the slider on browsers without WebGL.
  static count(limit, number) {
    const total = wordTotals(), alive = new Uint8Array(CAPACITY), rows = Array(ROW + 1).fill(0);
    let end = 0;
    for (let k = 1; k <= ROW; k++) {
      for (let q = 0; q < (1 << (k - 1)); q++) {
        const i = FIRST(k) + q;
        if (k > 1 && !alive[FIRST(k - 1) + (q >> 1)]) continue;
        if (total[i] <= limit * k + 1e-9) { alive[i] = 1; rows[k]++; }
      }
      if (alive[FIRST(k) + (number >> (ROW - k))]) end = k;
    }
    return {limit, rows, alive, end};
  }
  build() {
    this.count = CAPACITY; this.adopt(new Cloud()); const place = this.place = new Float32Array(CAPACITY * 3); this.total = wordTotals(); this.shown = 0;
    for (let L = 1; L <= ROW; L++) for (let q = 0; q < 1 << L - 1; q++) {
      const i = FIRST(L) + q;
      let t0 = 0, t1 = 1, r0 = 0, r1 = 1; for (let s = 0; s < L - 1; s++) { const b = q >> L - 2 - s & 1; if (s % 2) { const m = (r0 + r1) / 2; b ? r0 = m : r1 = m; } else { const m = (t0 + t1) / 2; b ? t0 = m : t1 = m; } }      // each half of a field belongs to one continuation
      const g = ((L - 1) / (ROW - 1)) ** .9, a = TAU * (t0 + t1) / 2 + .2, w = L < 2 ? 0 : 1.22 * sqrt((r0 + r1) / 2) * g; place.set([w * cos(a), -1.02 + 2.02 * (L - 1) / (ROW - 1) + .1 * g * (1 - (w / 1.22) ** 2), w * sin(a)], i * 3);
    }
    this.show(1);
  }
  rule(L, q) { return wordMask(L, q); }
  spot(i) { return [this.place[i * 3], this.place[i * 3 + 1], this.place[i * 3 + 2]]; }
  path(n = this.n) { return Array.from({length: ROW}, (_, k) => FIRST(k + 1) + (n >> 14 - k)); }        // your number's way: amber, then its 14 digits
  show(limit) {
    if (limit === this.shown) return;
    this.shown = this.limit = limit;
    const {alive, rows: row} = Words.count(limit, this.n);
    this.alive = alive;
    this.rows = row;
    const L = new Strokes(), {cloud} = this;
    for (let k = 1; k <= ROW; k++) for (let q = 0; q < 1 << k - 1; q++) {
      const i = FIRST(k) + q, on = alive[i], c = tone(k === 1 || q & 1), p = this.spot(i), top = k === ROW; cloud.put(i, ...p, on ? top ? .0105 : lerp(.02, .009, (k - 1) / ROW) : top ? .0042 : .0036, c, on ? 2.2 / row[k] ** .17 : .1);
      if (on && k > 1) L.seg(this.spot(FIRST(k - 1) + (q >> 1)), p, c, clamp(3.2 / row[k] ** .62, .012, .85), clamp(7 / sqrt(row[k]), .8, 2.4));
    }
    this.world.setLines('words', L.data); this.mine(); this.send(3, 128); this.changed?.(this);
  }
  // How far your number's rule goes.
  mine() { const w = this.path(), L = new Strokes(); this.end = 0; for (let k = 1; k <= ROW && this.alive[w[k - 1]]; k++) { this.end = k; if (k > 1) L.seg(this.spot(w[k - 2]), this.spot(w[k - 1]), C.white, .95, 2.4); } this.tip = w[max(0, this.end - 1)]; this.world.setLines('words-you', L.data); }
  number(n) { this.n = n; this.mine(); }
  at(p) { this.p = p; if (this.scrub !== false) this.show(1 + Math.round(clamp((p - .1) / .7, 0, 1) * 10) / 20); }
  pose(p, v) { return {yaw: .4 + p * .9, pitch: lerp(.1, .3, smooth(p)), dist: fit(1.3, 1.2, v), fov: FOV}; }
  look() { return {lines: [{name: 'words', alpha: 1}, {name: 'words-you', alpha: 1}], blur: 2.4, glow: .17, fog: .22, mark: this.tip, markGrow: 2.4}; }
  tags() { return [{key: 'you', cls: 'you', text: fmt(this.n), at: this.spot(this.tip)}]; }
  tell(i) {
    if (i < 0) return ''; const L = 31 - Math.clz32(i + 1) + 1, r = this.rule(L, i - FIRST(L)), a = R.most(r), m = R.most((1 << L) - 1 ^ r);
    return `${Array.from({length: L}, (_, s) => r >> s & 1 ? 'a' : 'm').join('')} · amber ${a}, mint ${m}, together ${((a + m) / L).toFixed(2)} times the length ${L}`;
  }
}
