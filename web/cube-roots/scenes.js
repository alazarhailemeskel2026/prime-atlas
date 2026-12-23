// Prime Atlas · Cube roots in ring class fields · the pictures of the proof
// Every light is computed: from g(T) = T³ − 3nT − s, from Theorems A, B and C of the paper, or from the experiment in sample.js.
import {CAPACITY, clamp, lerp, smooth, smoother} from '../world/engine.js';
import * as M from '../world/math.js';
import * as F from '../world/forms.js';
import {Dial, Scene, FOV, fit} from '../world/scenes.js';

const {COUNT, fmt, mod, gcd} = M, {C, Cloud, Strokes} = F, TAU = Math.PI * 2, PI = Math.PI;
const {sin, cos, sqrt, min, max, floor, abs, exp} = Math;
const mix = (a, b, t) => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t];
const need = (ok, why) => { if (!ok) throw Error('Check failed: ' + why); };
const hash = i => { let x = Math.imul(i + 1, 747796405) + 2891336453 | 0; x = Math.imul((x >>> ((x >>> 28) + 4)) ^ x, 277803737); x = (x >>> 22) ^ x; return (x >>> 0) / 4294967296; };
const POWER = '⁰¹²³⁴⁵⁶⁷⁸⁹', LOW = '₀₁₂₃₄₅₆₇₈₉';
export const sup = k => [...String(k)].map(c => POWER[c]).join(''), sub = k => [...String(k)].map(c => LOW[c]).join('');
const paint = (K, o, c, glow) => { K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, max(0, glow * 63.75)); };

// ==== The arithmetic of the paper
// u = (s + h√d)/2 is an algebraic integer of ℚ(√d) with trace s and norm n³, and g(T) = T³ − 3nT − s.
export const g = (n, s, T) => T * T * T - 3 * n * T - s;
export const v3 = x => { if (!x) return Infinity; let k = 0; while (x % 3 === 0) { x /= 3; k++; } return k; };
const primes = x => { const out = []; x = abs(x); for (let p = 2; p * p <= x; p++) if (x % p === 0) { out.push(p); do x /= p; while (x % p === 0); } if (x > 1) out.push(x); return out; };
const val = (x, p) => { if (!x) return Infinity; let k = 0; while (x % p === 0) { x /= p; k++; } return k; };
export const oddPart = c => { while (c % 2 === 0) c /= 2; return c; };
// u lies in pO_K exactly when u/p is an algebraic integer: p divides s and p² divides n³, so p divides both s and n.
export const product = (d, s, n) => primes(gcd(s, n)).filter(p => d % p).reduce((a, p) => a * p, 1);
// The remainders T modulo 27 with g(T) ≡ 0, found by trying all 27. The paper’s single division (3) has to agree.
export function roots(n, s) {
  const out = []; for (let T = 0; T < 27; T++) if (mod(g(n, s, T), 27) === 0) out.push(T);
  const r = mod(s + 1, 3) - 1; need((mod(g(n, s, r), mod(r * r - n, 3) ? 9 : 27) === 0) === out.length > 0, 'the test (3) of section 2');
  return out;
}
export function name(d, s, h) {
  const half = mod(s, 2) === 1, a = half ? s : s / 2, b = half ? h : h / 2, root = (b === 1 ? '' : fmt(b)) + '√' + d, v = a ? `${fmt(a)} + ${root}` : root;
  return half ? `(${v})/2` : v;
}
// Everything Theorems A, B and C say about u. d is squarefree and greater than 1, h is positive and s² − dh² = 4n³.
export function judge(d, s, h, n) {
  need(s * s - d * h * h === 4 * n * n * n && h > 0 && d > 1, 'trace and norm');
  const c = product(d, s, n), cStar = d % 4 === 3 ? oddPart(c) : c, list = roots(n, s), hit = list.length > 0, whole = !(s % 27 === 0 && n % 9 === 0);
  let q = 1; for (const p of primes(gcd(s, n))) q *= p ** min(floor(val(s, p) / 3), floor(val(n, p) / 2));       // the largest q with u/q³ integral
  const sw = s / q ** 3, nw = n / q ** 2, wHit = q === 1 ? hit : roots(nw, sw).length > 0, cw = q === 1 ? c : product(d, sw, nw);
  const B = floor(sqrt(3 * abs(nw) + abs(sw))) + 1; let cube = false; for (let T = -B; T <= B && !cube; T++) cube = g(nw, sw, T) === 0;   // u is a cube in ℚ(√d) exactly when g has an integer root
  const m = oddPart(cw) * (wHit ? 1 : 3), inS = !cube && q === 1;
  return {d, s, h, n, c, cStar, roots: list, hit, whole, q, sw, nw, cw, wHit, cube, m, inS, power: inS ? (d % 3 ? (hit ? 0 : 8) : (hit ? 6 : 18)) : null, name: name(d, s, h)};
}
// The printed table of Evans, Lemmermeyer, Sun and Van Veen disagrees with the test exactly when 3 divides n once and s exactly twice (section 5).
export const outside = (n, s) => mod(n, 3) === 0 && mod(n, 9) !== 0 && mod(s, 9) === 0 && mod(s, 27) !== 0;

// The three inputs that carry the argument: the pair of section 6 and a root modulo 27 that does not reach 81.
export const PAIR = [judge(17, 218, 54, -8), judge(17, 20, 12, -8), judge(6, 70, 30, -5)];
need(PAIR[0].name === '109 + 27√17' && PAIR[1].name === '10 + 6√17' && PAIR[2].name === '35 + 15√6', 'names of the examples');
need(g(-8, 218, -1) === -243 && g(-8, 20, -1) === -45 && PAIR[0].hit && !PAIR[1].hit && PAIR[2].hit && PAIR[2].m === 5, 'the table of section 6');
for (let T = 0; T < 9; T++) need(mod(g(-8, 218, T) - g(-8, 20, T), 9) === 0, 'the pair agrees modulo 9');

// ==== The experiment: the 1,143 noncubes of sample.js, each one checked against the theorems before it is shown.
let rows = null, order = null;
export function data() {
  if (rows) return rows;
  const raw = typeof samples === 'undefined' ? [] : samples;          // eslint-disable-line no-undef
  let tests = 0, yes = 0; const rooms = {0: 0, 6: 0, 8: 0, 18: 0};
  rows = raw.map((r, i) => {
    const [d, s, h, n, c, cStar, hit, power, m, tested, included] = r, j = judge(d, s, h, n);
    need(j.c === c && j.cStar === cStar && +j.hit === hit && j.power === power && j.m === m && j.inS, 'record ' + i);
    for (let e = 1; e <= 9; e++) if (tested >> (e - 1) & 1) { tests++; const on = !!(included >> (e - 1) & 1); yes += on; need(on === (e % m === 0), `field data for ${j.name} at index ${e}`); } else need(!(included >> (e - 1) & 1), 'untested inclusion');
    rooms[power]++; return {...j, i, tested, included, table: outside(n, s)};
  });
  need(rows.length === 1143 && tests === 5541 && yes === 1305 && rooms[0] === 186 && rooms[6] === 51 && rooms[8] === 708 && rooms[18] === 198 && rows.filter(r => r.table).length === 47, 'totals of the experiment');
  return rows;
}
export const sorted = () => order ??= [...data()].sort((a, b) => a.d - b.d || a.s - b.s || a.h - b.h);
export const totals = {rows: 1143, tests: 5541, included: 1305, excluded: 4236, cubeTests: 894, allTests: 6435, inputs: 1292, cubes: 149};

// ==== The dial: T on the outer ring, g(T) modulo 27 on the inner ring. Point m runs along the path that starts at T = m mod 27.
// A path is gold when 27 divides g(T), teal when 9 does and 27 does not, blue-grey otherwise.
export const level = v => v === 0 ? 3 : v % 9 === 0 ? 2 : v % 3 === 0 ? 1 : 0;
const HUE = [C.dim, mix(C.dim, C.teal, .42), C.teal, C.gold], GLOW = [.38, .5, .82, 1.15], DOT = [.0052, .0055, .0064, .0082];
const OF = new Uint8Array(COUNT), LANE = new Float32Array(COUNT), SIDE = new Float32Array(COUNT), LIFT = new Float32Array(COUNT);
for (let m = 0; m < COUNT; m++) { OF[m] = m % 27; const k = (m / 27 | 0) % 11 - 5; SIDE[m] = k / 5; LIFT[m] = 1 - (k / 5) ** 2; LANE[m] = ((m / 297 | 0) + hash(m % 297)) / 55.2; }
const dialOf = j => { const G = Array.from({length: 27}, (_, T) => mod(g(j.n, j.s, T), 27)); return {...j, G, L: G.map(level)}; };
// The homepage geometry: out from T, a swing to the side, and in to g(T) by the shorter way round.
function spot(G, T, u, side, lift, P, o) {
  const z = G[T], e = u * u * (3 - 2 * u), su = sin(PI * u), swing = su * (T % 3 === 1 ? -1 : 1) * 4.6, to = mod(z - T + 13.5, 27) - 13.5;
  const t = T + to * e + swing * (1 - .35 * e) + side * (1 - u) * .5, r = 1.18 - .72 * e + .05 * su * lift, a = TAU * t / 27 - PI / 2;
  P[o] = r * cos(a); P[o + 1] = .34 * (1 - e) - .3 * e + .16 * su * lift; P[o + 2] = r * sin(a);
}
export class Clock extends Dial {
  build() { this.adopt(new Cloud()); this.tmp = new Float32Array(3); this.sel = -1; this.focus = 0; this.hi = new Float32Array(27); this.time = 0; this.mix = 1; this.show(PAIR[0], true); }
  // Another quadratic integer. The paths bend to their new ends.
  show(j, now) {
    const D = dialOf(j), same = this.now && D.n === this.now.n && D.s === this.now.s; this.from = same || now ? null : this.now; this.now = D;
    if (!same) { this.mix = this.from ? 0 : 1; this.strokes(); this.still = false; this.mine(this.from ? 0 : 1); } this.dirty = true;
  }
  pick(T) { T = T < 0 ? -1 : mod(T, 27); if (T !== this.sel) { this.sel = T; this.dirty = true; } }
  value(T) { return this.now.G[mod(T, 27)]; }
  route(D, u) { const m = this.n, q = []; spot(D.G, OF[m], u, SIDE[m], LIFT[m], q, 0); return q; }
  strokes() {
    const D = this.now, L = new Strokes(), at = Dial.place;
    for (const [r, y, a] of [[1.18, .34, .5], [.46, -.3, .7]]) L.path(Array.from({length: 162}, (_, i) => at(i / 6, r, y)), C.dim, a, 1, true);
    for (let t = 0; t < 27; t++) L.seg(at(t, 1.2, .34), at(t, 1.27, .34), HUE[D.L[t]], D.L[t] ? .9 : .55, D.L[t] === 3 ? 1.6 : 1.1);
    L.seg(at(0, .44, -.3), at(0, .36, -.3), C.gold, .95, 1.8);                                   // zero on the inner ring
    this.world.setLines('cube-roots-dial', L.data);
  }
  frame(time) { this.time = time; this.dirty = true; return true; }
  step(dt, now) {
    let busy = false; const k = now ? 1 : 1 - exp(-dt * 9), f = this.sel >= 0 && this.act?.variant === 'lab' ? 1 : 0;
    if (this.mix < 1) { this.mix = now ? 1 : min(1, this.mix + dt / 1.1); busy = true; }
    if (abs(f - this.focus) > .003) { this.focus += (f - this.focus) * k; busy = true; } else this.focus = f;
    for (let T = 0; T < 27; T++) { const d = (T === this.sel ? 1 : 0) - this.hi[T]; if (abs(d) > .003) { this.hi[T] += d * k; busy = true; } else this.hi[T] += d; }
    if (busy) this.dirty = true; return busy;
  }
  flush() { if (this.dirty) { this.dirty = false; this.paint(); } }
  paint() {
    const P = this.cloud.pos, K = this.cloud.col, A = this.from, B = this.now, e = this.mix < 1 && A ? smoother(this.mix) : 1, q = this.tmp, t = this.time * .028, f = this.focus, hi = this.hi;
    if (A && (e < 1 || !this.still)) { this.mine(e); this.still = e >= 1; }
    for (let m = 0; m < COUNT; m++) {
      const T = OF[m], o = m * 4; let u = LANE[m] + t; u -= floor(u);
      spot(B.G, T, u, SIDE[m], LIFT[m], P, o);
      let lb = B.L[T], c = HUE[lb], glow = GLOW[lb], size = DOT[lb];
      if (e < 1) { spot(A.G, T, u, SIDE[m], LIFT[m], q, 0); for (let k = 0; k < 3; k++) P[o + k] = q[k] + (P[o + k] - q[k]) * e; const la = A.L[T]; c = mix(HUE[la], c, e); glow = lerp(GLOW[la], glow, e); size = lerp(DOT[la], size, e); lb = e > .5 ? lb : la; }
      glow *= (.45 + .55 * sin(PI * min(1, u * 1.04))) + (u > .97 && lb === 3 ? .8 : 0);
      if (f > 0) { const h = hi[T] * f; glow *= 1 - .72 * f + h * 2.3; size *= 1 + .55 * h; if (h > .01 && lb < 3) c = mix(c, C.orange, h); }
      P[o + 3] = size; paint(K, o, c, glow);
    }
    this.send();
  }
  at(p, variant) { this.p = p; if (variant === 'lab' && this.scrub !== false) this.pick(min(26, floor(p * 27))); }
  pose(p, v, variant) {
    if (variant === 'lab') return {yaw: -.06 + p * .1, pitch: .98, dist: fit(1.66, 1.42, v), ty: .02, fov: FOV};
    return {yaw: lerp(-.22, .06, p), pitch: lerp(.68, 1.1, smooth(p)), dist: fit(1.42, 1.4, v), ty: .07, fov: FOV};
  }
  look(p, v, variant) { return {lines: [{name: 'cube-roots-dial', alpha: 1}, {name: 'dial-you', alpha: variant === 'lab' ? 0 : 1}], blur: 2.6, glow: .18, mark: this.n, markGrow: 3.4}; }
  // The nine places T ≡ s (mod 3) are the only ones that can reach zero. They are labelled, with your remainder and the place you picked.
  tags(p, variant) {
    const D = this.now, out = [], few = this.act?.view.tall, you = mod(this.n, 27), lab = variant === 'lab', sel = lab ? this.sel : -1, r = mod(D.s, 3), cls = T => D.L[T] === 3 ? ' gold' : D.L[T] === 2 ? ' teal' : '';
    for (let T = 0; T < 27; T++) {
      const mine = T === you, chosen = T === sel; if (!(T % 3 === r || mine || chosen) || (few && !mine && !chosen && D.L[T] < 3)) continue;
      out.push({key: 't' + T, cls: 'tick' + (chosen ? ' big' + (D.L[T] === 3 ? ' gold' : ' orange') : cls(T)) + (mine ? ' you' : ''), text: String(T), at: Dial.place(T, 1.34, .34)});
    }
    if (sel >= 0) { const v = D.G[sel]; out.push({key: 'end', cls: v ? 'orange' : 'gold', text: v ? `ends at ${v}` : 'ends at zero', at: Dial.place(v, .27, -.3)}); }
    else { const v = D.G[you]; if (v) out.push(Dial.end(v)); if (D.hit) out.push({key: 'end', cls: 'gold', text: 'zero', at: Dial.place(0, .36, -.3)}); }
    return out;
  }
  tell(i) { if (i < 0 || i >= COUNT) return ''; const T = OF[i], D = this.now, v = D.G[T]; return `T = ${T}: g(${T}) = ${fmt(g(D.n, D.s, T))} ≡ ${v} (mod 27)` + (v ? '' : ', the path reaches zero'); }
}

// ==== The tree of remainders. Ring k holds the 3^k remainders modulo 3^k, each inside the remainder modulo 3^(k−1) that it refines.
// A light is on when 3^k divides g(T). The left half is the tree of 109 + 27√17, the right half that of 10 + 6√17 or 35 + 15√6.
export const RINGS = 8;
const PER = (3 ** (RINGS + 1) - 3) / 2, first = k => (3 ** k - 3) / 2, BASE = [15, 9870], USED = BASE[1] + PER;      // 9,840 places in each tree
const radius = k => k ? .07 + .148 * k : 0, height = k => .12 - .034 * k;
// Place T of ring k ≥ 3 has an index ≡ T (mod 27), so each path of the dial flies to its own remainder.
need(BASE.every(b => [3, 4, 5, 6, 7, 8].every(k => (b + first(k)) % 27 === 0)), 'indices of the tree');
export class Tree extends Scene {
  build() {
    this.count = CAPACITY; const cloud = this.adopt(new Cloud()), P = cloud.pos;
    this.ring = new Int8Array(CAPACITY).fill(-1); this.res = new Uint16Array(CAPACITY); this.half = new Uint8Array(CAPACITY);
    this.on = PAIR.map(() => new Uint8Array(PER)); this.miss = PAIR.map(() => new Uint8Array(PER)); this.counts = PAIR.map(() => []); this.front = 0; this.swap = 0; this.shown = '';
    PAIR.forEach((j, x) => { for (let k = 1; k <= RINGS; k++) { const N = 3 ** k; let c = 0; for (let T = 0; T < N; T++) if (mod(g(j.n, j.s, T), N) === 0) { this.on[x][first(k) + T] = 1; c++; } this.counts[x].push(c); } });
    need(this.counts[0].slice(0, 4).join() === '1,3,9,18' && this.counts[1].slice(0, 3).join() === '1,3,0' && this.counts[2].slice(0, 4).join() === '1,3,9,0', 'living remainders');
    // The ring where a tree ends: every child of a lit remainder is dark there. Those children are marked as misses.
    this.end = this.counts.map(c => c.indexOf(0) + 1);
    PAIR.forEach((j, x) => { const k = this.end[x]; if (k > 1) for (let T = 0, N = 3 ** k; T < N; T++) if (this.on[x][first(k - 1) + T % 3 ** (k - 1)]) this.miss[x][first(k) + T] = 1; });
    need(this.end.join() === '0,3,4', 'where the trees end');
    this.ring[0] = 0; P.set([0, height(0), 0, 0], 0);
    for (const h of [0, 1]) for (let k = 1; k <= RINGS; k++) for (let T = 0, N = 3 ** k; T < N; T++) {
      let f = .5 / N, w = T; for (let i = 0; i < k; i++) { f += (w % 3) / 3 ** (i + 1); w = floor(w / 3); }      // the digits of T in base 3, read from the last
      const i = BASE[h] + first(k) + T, R = radius(k); this.ring[i] = k; this.res[i] = T; this.half[i] = h;
      P[i * 4] = (h ? 1 : -1) * R * sin(PI * f); P[i * 4 + 1] = height(k); P[i * 4 + 2] = -R * cos(PI * f);
    }
    this.lines(); this.number(this.n);
  }
  index(h, k, T) { return k ? BASE[h] + first(k) + T : 0; }
  place(h, k, T) { const o = this.index(h, k, T) * 4, P = this.cloud.pos; return [P[o], P[o + 1], P[o + 2]]; }
  lines() {
    const up = (h, k, T) => this.place(h, k - 1, T % 3 ** (k - 1));
    const branch = (x, h) => {
      const L = new Strokes();
      for (let k = 1; k <= RINGS; k++) for (let T = 0, N = 3 ** k; T < N; T++) {
        const j = first(k) + T;
        if (this.on[x][j]) { const gold = k === 3; L.seg(up(h, k, T), this.place(h, k, T), gold ? C.gold : C.teal, gold ? .9 : .7 / (1 + .12 * k), gold ? 1.7 : 1.3, k / RINGS); }
        else if (this.miss[x][j]) L.seg(up(h, k, T), this.place(h, k, T), C.orange, .5, 1.1, k / RINGS);
      }
      return L.data;
    };
    this.world.setLines('cube-roots-tree-a', branch(0, 0)); this.world.setLines('cube-roots-tree-b', branch(1, 1)); this.world.setLines('cube-roots-tree-c', branch(2, 1));
    const web = new Strokes();                                                                 // every remainder hangs from the one it refines
    for (const h of [0, 1]) for (let k = 1; k <= RINGS; k++) for (let T = 0, N = 3 ** k; T < N; T++) web.seg(up(h, k, T), this.place(h, k, T), C.dim, [0, .34, .3, .26, .18, .09, .035, .012, .005][k], 1, k / RINGS);
    this.world.setLines('cube-roots-web', web.data);
    const L = new Strokes();                                                                   // the rings, as half circles that meet at the far and the near point
    for (let k = 1; k <= RINGS; k++) for (const h of [0, 1]) L.path(Array.from({length: 97}, (_, i) => { const a = PI * i / 96; return [(h ? 1 : -1) * radius(k) * sin(a), height(k), -radius(k) * cos(a)]; }), k === 3 ? C.gold : C.dim, k === 3 ? .6 : k < 6 ? .14 : .2, k === 3 ? 1.4 : 1, false);
    const rings = L.data; for (let s = 0; s < rings.length; s += 14) { const y = rings[s + 1]; rings[s + 11] = (floor((.12 - y) / .034 + .5)) / RINGS; }   // each ring grows with its own lights
    this.world.setLines('cube-roots-rings', rings);
  }
  // Your number has one remainder on every ring. Its path is drawn in white through the left tree.
  number(n) {
    this.n = n; const L = new Strokes(); this.you = Array.from({length: RINGS + 1}, (_, k) => k ? n % 3 ** k : 0);
    for (let k = 1; k <= RINGS; k++) L.seg(this.place(0, k - 1, this.you[k - 1]), this.place(0, k, this.you[k]), C.white, .72, 1.5, k / RINGS);
    this.world.setLines('cube-roots-you', L.data); this.shown = '';
  }
  at(p, variant) {
    this.p = p; this.variant = variant;
    const F = variant === 'past' ? 3 + 5 * smooth((p - .22) / .64) : 1 + 2 * smooth((p - .04) / .68), x = variant === 'past' ? smooth(p / .06) : 0;      // the text speaks of the new tree from the start
    if (abs(F - this.front) < 1e-4 && x === this.swap && this.shown) return; this.front = F; this.swap = x; this.paint();
  }
  paint() {
    const {pos: P, col: K} = this.cloud, F = this.front, x = this.swap;
    // A lit remainder is teal, gold on the ring for 27. A child of a lit remainder on the ring where its tree ends is an orange miss.
    const state = (y, j, k) => this.on[y][j] ? (k === 3 ? [C.gold, 2, .019] : [C.teal, 1.3, .026 / (1 + .3 * k)]) : this.miss[y][j] ? [C.orange, 1.15, .02 / (1 + .3 * k)] : [C.dim, [0, .45, .42, .4, .3, .16, .06, .022, .009][k], .012 / (1 + .3 * k)];
    paint(K, 0, C.teal, 1.4); P[3] = .03;
    for (let i = BASE[0]; i < USED; i++) {
      const k = this.ring[i]; if (k < 0) continue; const o = i * 4, j = first(k) + this.res[i], seen = smooth((F - k + 1) * 1.4 - .3);
      if (seen <= 0) { P[o + 3] = 0; K[o + 3] = 0; continue; }
      let [c, glow, size] = state(this.half[i], j, k);
      if (this.half[i] && x > 0) { const [c2, g2, s2] = state(2, j, k); c = mix(c, c2, x); glow = lerp(glow, g2, x); size = lerp(size, s2, x); }
      P[o + 3] = size * (.3 + .7 * seen); paint(K, o, c, glow * seen);
    }
    this.shown = 'yes'; this.send(3, 128);
  }
  get top() { return clamp(Math.ceil(this.front - .05), 1, RINGS); }                     // the outermost ring in view
  pose(p, v, variant) {
    const w = v.tall ? 1.16 : 1;                                                                  // on a phone the width decides
    if (variant === 'past') { const e = smooth((p - .12) / .78); return {yaw: lerp(-.04, .1, e), pitch: lerp(.8, 1.0, e), dist: fit(lerp(.7, 1.4, e) * w, lerp(.52, 1.16, e), v), ty: lerp(.03, -.05, e), tz: lerp(.16, .08, e), fov: FOV}; }
    const e = smooth(p); return {yaw: lerp(-.2, -.04, e), pitch: lerp(.66, .8, e), dist: fit(lerp(.42, .7, e) * w, lerp(.32, .52, e), v), ty: .03, tz: lerp(.08, .16, e), fov: FOV};
  }
  look(p, v, variant) {
    const d = this.front / RINGS, s = 1 / RINGS, x = this.swap;
    return {lines: [{name: 'cube-roots-web', alpha: 1, draw: d, step: s}, {name: 'cube-roots-rings', alpha: 1, draw: d, step: s}, {name: 'cube-roots-tree-a', alpha: 1, draw: d, step: s}, {name: 'cube-roots-tree-b', alpha: 1 - x, draw: d, step: s}, {name: 'cube-roots-tree-c', alpha: x, draw: d, step: s}, {name: 'cube-roots-you', alpha: .85, draw: d, step: s}],
      blur: variant === 'past' ? 1.8 : 2.2, glow: .2, gain: 1.08, fog: .14, mark: this.index(0, this.top, this.you[this.top]), markGrow: 2.6};
  }
  // Labels: the modulus of each ring on the far side, the two examples under their halves, your number on its ring.
  tags(p, variant) {
    const out = [], F = this.front, top = this.top, few = this.act?.view.tall, right = this.swap > .5 ? PAIR[2] : PAIR[1], R = radius(top) + .08, y = height(top), a = PI * (few ? .26 : .8), cls = few ? 'name' : 'under name';
    for (let k = 1; k <= top; k++) if (!few || k === 3 || k === top) out.push({key: 'r' + k, cls: 'tick small' + (k === 3 ? ' gold' : ''), text: fmt(3 ** k), at: [0, height(k) + .015, -radius(k) - .045]});
    out.push({key: 'left', cls, text: PAIR[0].name, at: [-R * sin(a), y, -R * cos(a)]}, {key: 'right' + (this.swap > .5 ? 'c' : 'b'), cls, text: right.name, at: [R * sin(a), y, -R * cos(a)]});      // under the halves, or over them on a phone where Step inside sits below
    out.push({key: 'you', cls: 'you', text: fmt(this.n), at: this.place(0, top, this.you[top])});
    return F > 0 ? out : [];
  }
  tell(i) {
    if (i < 0) return ''; if (i === 0) return 'Every integer T, modulo 1'; const k = this.ring[i]; if (k < 1) return '';
    const T = this.res[i], N = 3 ** k, x = this.half[i] ? (this.swap > .5 ? 2 : 1) : 0, on = this.on[x][first(k) + T];
    return `${PAIR[x].name}: T ≡ ${fmt(T)} (mod ${fmt(N)}). ${fmt(N)} ${on ? 'divides' : 'does not divide'} g(${fmt(T)})`;
  }
}

// ==== Theorem C. Light e is the ring class field M_e, for e from 1 to 16,383. It is on exactly when m divides e.
// e sits at e/126 of a turn, at a distance from the middle that grows like the square root of e, so the multiples of a divisor of 126 form spokes.
export const SPOKES = 126, FIELDS = COUNT - 1;
// Seven inputs of the experiment, by least index, ending with the example of the paper: 6 + 3√7 has m = 9.
export const CHOICES = [[17, 218, 54, -8], [17, 20, 12, -8], [6, 70, 30, -5], [2, 14, 28, -7], [2, 42, 14, 7], [22, 42, 42, -21], [7, 12, 6, -3]].map(r => judge(...r));
need(CHOICES.map(j => j.m).join() === '1,3,5,7,21,63,9', 'least indices of the examples');
export class Fields extends Scene {
  build() {
    const cloud = this.adopt(new Cloud()), P = cloud.pos; this.home = new Float32Array(COUNT * 2);
    for (let e = 1; e <= FIELDS; e++) { const a = TAU * (e % SPOKES) / SPOKES - PI / 2, r = .035 + 1.22 * sqrt(e / FIELDS); P[e * 4] = r * cos(a); P[e * 4 + 2] = r * sin(a); this.home[e * 2] = r; }
    this.choice = 0; this.before = 0; this.clock = 9; this.paint(); this.number(this.n);
  }
  get m() { return CHOICES[this.choice].m; }
  choose(i) { i = clamp(i, 0, CHOICES.length - 1); if (i === this.choice) return; this.before = this.choice; this.choice = i; this.clock = 0; this.dirty = true; }
  step(dt, now) { if (this.clock >= 1.6) return false; this.clock = now ? 1.6 : min(1.6, this.clock + dt); this.dirty = true; return true; }
  flush() { if (this.dirty) { this.dirty = false; this.paint(); } }
  // A change travels outward from the middle: lights that now contain the root rise, the others sink.
  paint() {
    const {pos: P, col: K} = this.cloud, m0 = CHOICES[this.before].m, m1 = this.m, least = this.m, t = this.clock;
    for (let e = 1; e <= FIELDS; e++) {
      const o = e * 4, r = this.home[e * 2], w = smooth((t - .75 * r) / .45), on = lerp(e % m0 ? 0 : 1, e % m1 ? 0 : 1, w), gold = e === least ? w : e === m0 ? 1 - w : 0;
      P[o + 1] = .07 * on - .02; P[o + 3] = lerp(.0046, .0088, on) + .02 * gold;
      paint(K, o, gold > .01 ? mix(mix(C.dim, C.teal, on), C.gold, gold) : mix(C.dim, C.teal, on), lerp(.42, 1.15, on) + 1.4 * gold);
    }
    P[3] = 0; K[3] = 0; this.send();
  }
  at(p) { this.p = p; if (this.scrub !== false) this.choose(min(CHOICES.length - 1, floor(clamp((p - .04) / .9, 0, .999) * CHOICES.length))); }
  pose(p, v) { const e = smooth(p); return {yaw: lerp(-.3, .12, e), pitch: lerp(.9, 1.12, e), dist: fit(1.32, 1.3, v), ty: .02, fov: FOV}; }
  look() { return {blur: 2.2, glow: .19, gain: 1.05, mark: this.n, markGrow: 3.2}; }
  spot(e) { const o = e * 4, P = this.cloud.pos; return [P[o], P[o + 1], P[o + 2]]; }
  tags() {
    const m = this.m, out = [{key: 'least', cls: 'gold', html: `<i>M</i><sub>${m}</sub>`, at: this.spot(m)}];
    if (this.n !== m) out.push({key: 'you', cls: 'you under', text: fmt(this.n), at: this.spot(this.n)});
    return out;
  }
  tell(i) { if (i < 1 || i > FIELDS) return ''; const j = CHOICES[this.choice]; return `M${sub(i)}: ${j.m} ${i % j.m ? 'does not divide' : 'divides'} ${fmt(i)}, so the real cube root of ${j.name} is ${i % j.m ? 'not ' : ''}in it`; }
}

// ==== Theorem B. Four rooms for the four values of the normalized norm: 1, 3⁶, 3⁸ and 3¹⁸.
// Every noncube of the experiment is a tower: one light at its foot and one more for each factor 3 of its normalized norm.
// Teal lights come with 3 dividing d and are there in both rows. Gold lights appear exactly when the congruence fails.
// Rooms in the order of the table: in M_c with 3 ∤ d, in M_c with 3 | d, outside with 3 ∤ d, outside with 3 | d.
const PITCH = .056, STEP = .042, FLOOR = -.34, APART = .2;
export class Rooms extends Scene {
  build() {
    const R = data(), cloud = this.adopt(new Cloud()); this.rows = R; this.room = R.map(r => (r.hit ? 0 : 2) + (r.d % 3 ? 0 : 1));
    this.counts = [0, 0, 0, 0]; const slot = R.map((r, i) => this.counts[this.room[i]]++);
    need(this.counts.join() === '186,51,708,198', 'the four rooms');
    this.start = new Float32Array(R.length * 2); this.end = new Float32Array(R.length * 2); this.owner = new Int16Array(COUNT).fill(-1); this.floor = new Uint8Array(COUNT); this.kind = new Uint8Array(COUNT);
    // Each room is a square of towers. The two columns and the two rows of the table are kept apart by the same gap.
    const cols = this.counts.map(c => Math.ceil(sqrt(c))), deep = this.counts.map((c, q) => Math.ceil(c / cols[q])), wide = q => Math.max(cols[q], cols[q + 2]) * PITCH, depth = q => Math.max(deep[q], deep[q + 1]) * PITCH;
    const W = wide(0) + APART + wide(1), D = depth(0) + APART + depth(2), x = [-W / 2 + wide(0) / 2, W / 2 - wide(1) / 2], z = [D / 2 - depth(0) / 2, -D / 2 + depth(2) / 2];
    this.at_ = [0, 1, 2, 3].map(q => [x[q % 2], z[q >> 1]]); this.half = cols.map((w, q) => [w * PITCH / 2, deep[q] * PITCH / 2]); this.size = [W, D];
    R.forEach((r, i) => {
      const a = i % 34, b = floor(i / 34); this.start[i * 2] = (a - 16.5) * PITCH; this.start[i * 2 + 1] = (b - 16.5) * PITCH;
      const q = this.room[i], w = cols[q], [cx, cz] = this.at_[q]; this.end[i * 2] = cx + (slot[i] % w - (w - 1) / 2) * PITCH; this.end[i * 2 + 1] = cz + (floor(slot[i] / w) - (deep[q] - 1) / 2) * PITCH;
    });
    let at = R.length; R.forEach((r, i) => { this.owner[i] = i; for (let f = 1; f <= r.power; f++) { this.owner[at] = i; this.floor[at] = f; this.kind[at] = r.d % 3 === 0 && f <= 6 ? 1 : 2; at++; } });
    need(at === 10677, 'one light for each factor 3'); this.used = at; this.fly = -1; this.at(0);
  }
  at(p) {
    this.p = p; const u = clamp(p, 0, 1); if (u === this.fly) return; this.fly = u; const {pos: P, col: K} = this.cloud, n = this.rows.length;
    for (let i = 0; i < this.used; i++) {
      const r = this.owner[i], o = i * 4, f = smooth((u * 1.55 - .08 - .5 * r / n) / .42), lift = sin(PI * f) * .32, x = lerp(this.start[r * 2], this.end[r * 2], f), z = lerp(this.start[r * 2 + 1], this.end[r * 2 + 1], f), k = this.floor[i];
      P[o] = x; P[o + 1] = FLOOR + lift + k * STEP; P[o + 2] = z; P[o + 3] = k ? .0088 : .0078;
      paint(K, o, k ? (this.kind[i] === 1 ? C.teal : C.gold) : C.sky, k ? 1.15 : .62);
    }
    this.send();
  }
  // The camera fits the floor as it appears after turning: its width and depth both count, and the tallest towers.
  pose(p, v) {
    const e = smooth(p), yaw = lerp(.5, .28, e), pitch = lerp(.62, .5, e), [W, D] = this.size, wide = (W * Math.cos(yaw) + D * Math.sin(yaw)) / 2, high = (D * Math.cos(yaw) * Math.sin(pitch) + 18 * STEP * Math.cos(pitch)) / 2;
    return {yaw, pitch, dist: fit(wide + (v.tall || innerWidth >= 1200 ? .14 : .34), high + (v.tall ? .16 : .26), v), ty: FLOOR + 9 * STEP * .55 - (v.tall ? 0 : .05), tz: 0, fov: FOV};
  }
  look() { return {blur: 2, glow: .2, gain: 1.05, fog: .12, mark: -1}; }
  // The value of each room on top of it, the two columns in front and the two rows at the side.
  tags(p) {
    if (p < .55) return [];
    const top = [0, 6, 8, 18], names = ['1', '3<sup>6</sup>', '3<sup>8</sup>', '3<sup>18</sup>'], few = this.act?.view.tall, A = this.at_, H = this.half;
    const out = A.map(([x, z], q) => ({key: 'room' + q, cls: 'plate', html: `${names[q]}<small> · ${fmt(this.counts[q])}</small>`, at: [x, FLOOR + (top[q] + 1) * STEP + .1, z]}));
    if (!few) out.push({key: 'col0', cls: 'under', html: '3 ∤ <i>d</i>', at: [A[0][0], FLOOR, A[0][1] + H[0][1] + .1]}, {key: 'col1', cls: 'under', html: '3 ∣ <i>d</i>', at: [A[1][0], FLOOR, A[1][1] + H[1][1] + .1]},
      {key: 'row0', cls: 'lead', html: 'in <i>M</i><sub><i>c</i></sub>', at: [A[0][0] - H[0][0] - .04, FLOOR, A[0][1] + H[0][1]]}, {key: 'row1', cls: 'lead', html: 'outside <i>M</i><sub><i>c</i></sub>', at: [A[2][0] - H[2][0] - .04, FLOOR + 8 * STEP, A[2][1] + H[2][1]]});   // at the near corner, where the turned room shows its edge
    return out;
  }
  tell(i) {
    if (i < 0 || i >= this.used) return ''; const r = this.rows[this.owner[i]], k = this.floor[i];
    return `${r.name} · d = ${r.d} · ${r.hit ? 'in' : 'not in'} M${sub(r.c)} · normalized norm ${r.power ? '3' + sup(r.power) : '1'}` + (k ? ` · factor 3 number ${k}` : '');
  }
}

// ==== The experiment as a wall. One row for each noncube, in the order of d, one place for each index e from 1 to 9.
// Lit: the direct calculation found the root in M_e. Dark: it found the root outside M_e. Empty: not tested. Gold: the least index m.
const BLOCKS = 9, DOWN = 127, CELL = .02, GAP = .045;                                         // 1,143 = 9 × 127
export class Wall extends Scene {
  build() {
    const R = sorted(), cloud = this.adopt(new Cloud()), P = cloud.pos; this.rows = R; this.state = new Uint8Array(COUNT); let lit = 0, dark = 0;
    const width = BLOCKS * 9 * CELL + (BLOCKS - 1) * GAP;
    R.forEach((r, j) => { for (let e = 1; e <= 9; e++) {
      const i = j * 9 + e - 1, o = i * 4, b = floor(j / DOWN), x = -width / 2 + b * (9 * CELL + GAP) + (e - .5) * CELL, y = ((DOWN - 1) / 2 - j % DOWN) * CELL;
      P[o] = x; P[o + 1] = y + .02; P[o + 2] = -.55 * (x / width) ** 2 * 2;
      const t = r.tested >> (e - 1) & 1, on = r.included >> (e - 1) & 1; this.state[i] = !t ? 0 : on ? (e === r.m ? 3 : 2) : 1; if (t) on ? lit++ : dark++;
    } });
    need(lit === 1305 && dark === 4236, 'the wall'); this.width = width; this.shown = -1; this.at(0);
  }
  at(p) {
    this.p = p; const u = clamp((p + .1) / .84, 0, 1); if (u === this.shown) return; this.shown = u; const {pos: P, col: K} = this.cloud, n = this.rows.length;
    for (let i = 0; i < n * 9; i++) {
      const s = this.state[i], o = i * 4, seen = smooth((u * 1.08 - floor(i / 9) / n) * 9);
      if (!s || seen <= 0) { P[o + 3] = 0; K[o + 3] = 0; continue; }
      P[o + 3] = (s === 1 ? .0052 : s === 3 ? .0118 : .0102) * (.4 + .6 * seen); paint(K, o, s === 3 ? C.gold : s === 2 ? C.teal : C.dim, (s === 1 ? .55 : s === 3 ? 1.5 : 1.2) * seen);
    }
    this.send();
  }
  pose(p, v) { const e = smooth(p); return {yaw: lerp(.26, -.08, e), pitch: lerp(.14, .04, e), dist: fit(1.1, 1.5, v), ty: .08, fov: FOV}; }
  look() { return {blur: 1.6, glow: .17, gain: 1.05, fog: .1, mark: -1}; }
  tags() {
    const at = (j, e, dx = 0, dy = 0) => { const o = (j * 9 + e - 1) * 4, P = this.cloud.pos; return [P[o] + dx, P[o + 1] + dy, P[o + 2]]; }, n = this.rows.length;
    if (this.act?.view.tall) return [];
    return [{key: 'e1', cls: 'tick small', text: '1', at: at(0, 1, 0, .045)}, {key: 'e9', cls: 'tick small', text: '9', at: at(0, 9, 0, .045)}, {key: 'd0', cls: 'tick small', text: `d = ${this.rows[0].d}`, at: at(0, 1, -.075)}, {key: 'd1', cls: 'tick small', text: `d = ${this.rows[n - 1].d}`, at: at(n - 1, 9, .085)}];
  }
  tell(i) {
    if (i < 0 || i >= this.rows.length * 9) return ''; const r = this.rows[floor(i / 9)], e = i % 9 + 1, s = this.state[i];
    return `${r.name} · index ${e} · ` + (!s ? `not tested, predicted ${e % r.m ? 'outside' : 'inside'}` : s === 1 ? `excluded, as ${r.m} does not divide ${e}` : `included, as ${r.m} divides ${e}`);
  }
}
