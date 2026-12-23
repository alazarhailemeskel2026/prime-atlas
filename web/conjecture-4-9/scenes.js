// Prime Atlas · Evans and Van Veen’s Conjecture 4.9 · the arithmetic and the pictures
// Every light is computed from the definitions in the paper. Nothing is drawn by hand.
import {CAPACITY, clamp, lerp, smooth, smoother} from '../world/engine.js';
import * as M from '../world/math.js';
import * as F from '../world/forms.js';
import {Bowls, Scene, FOV, fit, brim} from '../world/scenes.js';
import {motion} from '../world/stage.js';

const {COUNT, fmt, gcd} = M, {C, Cloud, Strokes} = F, TAU = Math.PI * 2, PI = Math.PI, HALF = COUNT * 4, R2 = Math.SQRT2;
const {sin, cos, sqrt, min, max, floor, abs, exp, atan2} = Math;
const mix = (a, b, t) => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t];
const need = (ok, why) => { if (!ok) throw Error('Check failed: ' + why); };
const paint = (K, o, c, glow) => { K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, max(0, glow * 63.75)); };
const GOLDEN = .6180339887498949;
const minus = s => String(s).replace(/-/g, '−');

// ==== Arithmetic with exact integers. Every block ends with checks that throw.
export const mod = (a, n) => ((a % n) + n) % n;
export const isqrt = n => { let r = floor(sqrt(n)); while (r * r > n) r--; while ((r + 1) * (r + 1) <= n) r++; return r; };
export function factor(n) { const out = []; for (let p = 2; p * p <= n; p += p === 2 ? 1 : 2) while (n % p === 0) { out.push(p); n /= p; } if (n > 1) out.push(n); return out; }
export const jacobi = M.jacobi;                                                  // (a/n) for odd n > 0, exact while |a| and n stay below 2^53
export function inverse(a, n) { let [r, s, x, y] = [n, mod(a, n), 0, 1]; while (s) { const t = floor(r / s); [r, s] = [s, r - t * s]; [x, y] = [y, x - t * y]; } need(r === 1, `${a} is invertible modulo ${n}`); return mod(x, n); }
const mulmod = (a, b, n) => { a = mod(a, n); b = mod(b, n); return n < 9e7 ? (a * b) % n : Number(BigInt(a) * BigInt(b) % BigInt(n)); };
function divisors(n) { let out = [1]; for (const p of new Set(factor(n))) { let e = 0, m = n; while (m % p === 0) { m /= p; e++; } out = out.flatMap(d => Array.from({length: e + 1}, (_, k) => d * p ** k)); } return out.sort((a, b) => a - b); }

// The Jacobi symbol worked out by reciprocity, one step at a time. Each term is [sign, top, bottom].
export function chain(a, n) {
  need(n > 0 && n % 2 === 1, 'Jacobi denominator'); const terms = [[1, a, n]]; let s = 1, value;
  a = mod(a, n); if (a !== terms[0][1]) terms.push([s, a, n]);
  for (;;) {
    if (n === 1 || a === 1) { value = s; break; }
    if (a === 0) { value = 0; break; }
    if (a % 2 === 0) { let k = 0; while (a % 2 === 0) { a /= 2; k++; } if (k % 2 && (n % 8 === 3 || n % 8 === 5)) s = -s; terms.push([s, a, n]); continue; }
    if (a % 4 === 3 && n % 4 === 3) s = -s; [a, n] = [n, a]; terms.push([s, a, n]); a %= n; terms.push([s, a, n]);
  }
  need(value === jacobi(terms[0][1], terms[0][2]), 'the steps of reciprocity');
  return {terms, value};
}

// ---- The hypotheses on q. Returns the prime factors, or the first reason that q is excluded.
export const Q_MAX = 9999;
export function hypotheses(q) {
  if (q % 8 !== 1) return {why: 'eight'};
  const P = factor(q);
  for (let i = 1; i < P.length; i++) if (P[i] === P[i - 1]) return {why: 'square', p: P[i]};
  const p = P.find(p => p % 8 !== 1 && p % 8 !== 3); if (p) return {why: 'prime', p};
  return {primes: P};
}
// Every q = A² + 2B² with B > 0, A + B ≡ 1 (mod 4), and B ≡ 2 (mod 4) when a prime factor of q is 3 modulo 8.
export function choices(q) {
  const {primes} = hypotheses(q); need(primes, `${q} satisfies the hypotheses`); const mixed = primes.some(p => p % 8 === 3), out = [];
  for (let B = 2; 2 * B * B < q; B += 2) { const A2 = q - 2 * B * B, a = isqrt(A2); if (a * a !== A2) continue; for (const A of [a, -a]) if (mod(A + B, 4) === 1 && (!mixed || B % 4 === 2)) out.push([A, B]); }
  need(out.length > 0, `${q} = A² + 2B² with both conventions`); return out;
}
// The factor C + D√−2 of norm a that divides A + B√−2 (section 2 of the paper).
export function divisorOfNorm(a, A, B) {
  for (let D = 0; 2 * D * D <= a; D++) { const C2 = a - 2 * D * D, c = isqrt(C2); if (c * c !== C2) continue; for (const Cc of c ? [c, -c] : [0]) if (mod(A * Cc + 2 * B * D, a) === 0 && mod(B * Cc - A * D, a) === 0) return [Cc, D]; }
  need(false, `A + B√−2 has a factor of norm ${a}`);
}
// Everything one choice of q, A and B gives: s ≡ A/B (mod q) and the forms rx² + cy² with rc = 2q.
export function setup(q, A, B) {
  if (A === undefined) [A, B] = choices(q)[0];
  const {primes} = hypotheses(q); need(primes && A * A + 2 * B * B === q && gcd(A, B) === 1 && B % 2 === 0, 'q = A² + 2B²');
  const mixed = primes.some(p => p % 8 === 3), first = mod(A + B, 4) === 1, second = !mixed || mod(B, 4) === 2, s = mod(A * inverse(B, q), q);
  need(mod(s * s + 2, q) === 0, 's² ≡ −2 (mod q)');
  const forms = divisors(2 * q).filter(r => r * r < 2 * q).map((r, i) => {
    const c = 2 * q / r, a = r % 2 ? r : c, b = q / a, w = divisorOfNorm(a, A, B), up = jacobi(r, abs(A)), side = jacobi(c, abs(A)), fixed = jacobi(2 * A, a);
    const rest = [(A * w[0] + 2 * B * w[1]) / a, (B * w[0] - A * w[1]) / a];
    need(up === side, `(${r}/${abs(A)}) = (${c}/${abs(A)})`); need(rest[0] * rest[0] + 2 * rest[1] * rest[1] === b && w[0] * rest[0] - 2 * w[1] * rest[1] === A && w[0] * rest[1] + w[1] * rest[0] === B, 'A + B√−2 = (C + D√−2)(R + S√−2)');
    if (first && second) need(fixed === up, 'section 5: (2A/a) equals the coefficient symbol');
    return {i, r, c, a, b, w, rest, predict: up, fixed: first ? fixed : null};
  });
  return {q, A, B, s, primes, mixed, first, second, ok: first && second, forms};
}

// ---- One lattice point of one form. ok when it is an input of (4): odd u > 1 prime to q, both representations primitive.
export function judge(S, f, x, y) {
  const u = f.r * x * x + f.c * y * y, out = {x, y, u};
  if (!x && !y) return {...out, why: 'origin'};
  const g = gcd(x, y); if (g > 1) return {...out, why: 'common', g};
  if (u % 2 === 0) return {...out, why: 'even'};
  if (u === 1) return {...out, why: 'one'};
  const h = gcd(u, S.q); if (h > 1) return {...out, why: 'shares', h};
  const p = factor(u).find(p => p % 8 === 5 || p % 8 === 7); if (p) return {...out, why: 'norm', p};
  return {...out, ok: true};
}
// Every primitive u = E² + 2F² with E, F > 0, by increasing F.
export function norms(u) { const out = []; for (let F = 1; 2 * F * F < u; F++) { const E2 = u - 2 * F * F, E = isqrt(E2); if (E * E === E2 && gcd(E, F) === 1) out.push([E, F]); } return out; }
// The definition (2): z ≡ E/F (mod u) and the Jacobi symbol of A + Bz.
export function evaluate(S, u, E, F) { const z = mulmod(E, inverse(F, u), u), t = mod(S.A + S.B * z, u); return {u, E, F, z, t, J: jacobi(t, u)}; }

// ---- The lattice points of rx² + cy² with the smallest values, sorted by value, then y, then x (as in world/math.js).
export function smallest(r, c, count) {
  let T = count * sqrt(r * c) / PI * 1.3 + 2 * c, list;
  for (;;) {
    list = []; const Y = floor(sqrt(T / c));
    for (let y = -Y; y <= Y; y++) { const X = floor(sqrt((T - c * y * y) / r)); for (let x = -X; x <= X; x++) if (x || y) list.push([r * x * x + c * y * y, x, y]); }
    if (list.length >= count) break; T *= 1.5;
  }
  list.sort((p, q) => p[0] - q[0] || p[2] - q[2] || p[1] - q[1]); list.length = count; return list;
}

// ---- Section 4 for one input: M + N√−2 = (C + D√−2)(E + F√−2), X = ax, and the square that makes M + X prime to q.
export function direct(S, f, x, y, E, F) {
  const {q} = S, [Cw, Dw] = f.w, Mv = Cw * E - 2 * Dw * F, Nv = Cw * F + Dw * E, xo = f.r % 2 ? x : y, yo = f.r % 2 ? y : x, X = f.a * xo, u = f.r * x * x + f.c * y * y;
  need(Mv * Mv + 2 * Nv * Nv === X * X + 2 * q * yo * yo && X * X + 2 * q * yo * yo === f.a * u, '(7): M² + 2N² = X² + 2qY² = au');
  const unit = mod(Mv + Nv * S.s, q); need(jacobi(unit, q) === 1, '(8): M + Ns has symbol 1');
  const k = mod(Mv + X, q), d = gcd(q, Mv + X);
  if (d === 1) { need(jacobi(k, q) === 1, 'the symbol of M + X is 1'); return {M: Mv, N: Nv, X, Y: yo, k, d, fixed: k}; }
  // m + nt = (M + Nt)(d + vt)², X′ = TX, all modulo q
  const v = mod((q / d) * u, q), P = mod(d * d - 2 * v * v, q), Q2 = mod(2 * d * v, q), T = mod(d * d + 2 * v * v, q), m = mod(Mv * P - 2 * Nv * Q2, q), k2 = mod(m + T * X, q);
  need(gcd(k2, q) === 1 && jacobi(k2, q) === 1, '(10) and (11): after the square, m + X′ is a unit with symbol 1');
  return {M: Mv, N: Nv, X, Y: yo, k, d, fixed: k2};
}
// The same with exact integers, for the example of the paper.
export function square(S, f, x, y, E, F) {
  const o = direct(S, f, x, y, E, F), q = BigInt(S.q), d = BigInt(o.d), u = BigInt(f.r * x * x + f.c * y * y), v = q / d * u, T = d * d + 2n * v * v, Mb = BigInt(o.M), Nb = BigInt(o.N), m = Mb * (d * d - 2n * v * v) - 4n * Nb * d * v, n = Nb * (d * d - 2n * v * v) + 2n * Mb * d * v, X1 = T * BigInt(o.X);
  need(m * m + 2n * n * n === X1 * X1 + 2n * q * (T * BigInt(o.Y)) ** 2n, 'the square multiplies both norms by T²');
  need(Number(((m + X1) % q + q) % q) === o.fixed, 'the residue after the square');
  return {...o, v, T, m, n, X1, sum: m + X1};
}

// ==== Checks against the examples of the paper, before anything is shown.
export const S33 = setup(33);
{
  const S = S33, [f1, f2, f3, f6] = S.forms;
  need(S.A === -5 && S.B === 2 && S.s === 14 && S.forms.map(f => f.r + 'x' + f.c).join() === '1x66,2x33,3x22,6x11', 'q = 33, (A, B) = (−5, 2), s = 14');
  need(f3.w.join() === '-1,1' && f3.rest.join() === '3,1' && f6.w.join() === '3,1' && f2.w.join() === '-5,2' && f1.w.join() === '1,0', '−5 + 2√−2 = (−1 + √−2)(3 + √−2)');
  const e = evaluate(S, 83, 9, 1); need(e.z === 9 && e.t === 13 && e.J === -1 && jacobi(2, 5) === -1 && jacobi(33, 5) === -1 && f2.r * 25 + f2.c === 83, 'Example 1.2: 83, z = 9, (13/83) = −1');
  // Proposition 3.2 for a = 3, b = 11: v = CD, x = 2bv² − 1, y = 2Cv, E = C(1 + 2bv²), F = −Dx.
  const [Cw, Dw] = f3.w, v = Cw * Dw, x = 2 * 11 * v * v - 1, y = 2 * Cw * v, E = Cw * (1 + 2 * 11 * v * v), Fw = -Dw * x;
  need(x === 21 && y === 2 && E === -23 && Fw === -21 && 3 * x * x + 22 * y * y === 1411 && E * E + 2 * Fw * Fw === 1411 && 1411 === 17 * 83 && mod(E + Fw * S.s, 33) === 13 && jacobi(13, 33) === -1 && jacobi(3, 5) === -1, 'Example 3.3: 1,411');
  need(evaluate(S, 1411, E, Fw).J === -1, 'the witness 1,411 has sign −1');
  // Example 4.1: 67 = (−1)² + 66 · 1² = 7² + 2 · 3², M + X = 6, d = 3, v = 737, m + X′ ≡ −1 (mod 33)
  const o = square(S, f1, -1, 1, 7, 3); need(o.M === 7 && o.N === 3 && o.X === -1 && o.M + o.X === 6 && o.d === 3 && o.v === 737n && o.fixed === 32, 'Example 4.1');
  // What changes without the congruences: q = 17 with (−3, −2), and q = 33 with (1, 4)
  const W = setup(17, -3, -2), g = W.forms[0]; need(!W.first && g.r === 1 && g.c === 34, 'q = 17, A + B ≡ 3 (mod 4)');
  need(evaluate(W, 43, 5, 3).J === -1 && evaluate(W, 43, 5, 3).t === 8 && evaluate(W, 137, 3, 8).J === 1 && evaluate(W, 137, 3, 8).t === 99 && 9 + 34 === 43 && 1 + 34 * 4 === 137, '(8/43) = −1 and (99/137) = 1');
  const V = setup(33, 1, 4); need(V.first && !V.second && V.forms[2].fixed === -1 && jacobi(3, 1) === 1, '(1, 4): (2/3) = −1 but (3/1) = 1');
}

// ==== The opening: the four bowls of the homepage for q = 33, with the two ribs of each bowl.
// The geometry and the colors come from world/forms.js. The general arithmetic here checks every one of their signs.
export class Four extends Bowls {
  build() {
    this.b = F.bowls(); this.adopt(this.b.cloud); this.lit = 4; this.you = -1; this.ribs = 0; this.all = [0, 0, 0, 0];
    this.b.bowls.forEach((b, s) => {
      const f = S33.forms[s]; need(f.r === b.r && f.c === b.c, 'the same four forms');
      b.pts.forEach(p => {
        const j = judge(S33, f, p.x, p.y); need(!!j.ok === !!p.sign, `admissible points agree with world/math.js at ${p.x}, ${p.y}`); if (!j.ok) return;
        const [E, Fv] = norms(j.u)[0], J = evaluate(S33, j.u, E, Fv).J; need(J === p.sign && J === f.predict, `the sign of ${fmt(j.u)} agrees with world/math.js and with the coefficients`); this.all[s]++;
      });
    });
    this.lines(); this.number(this.n);
  }
  lines() {
    const B = this.b.bowls, y = (b, u) => u / b.top * .72 + b.base, rings = new Strokes(), rims = new Strokes(), ribs = new Strokes(), ring = (b, f) => Array.from({length: 96}, (_, i) => { const a = TAU * i / 96; return [b.at[0] + cos(a) * sqrt(f * b.top / b.r) * b.k, f * .72 + b.base, b.at[1] + sin(a) * sqrt(f * b.top / b.c) * b.k]; });
    B.forEach((b, s) => {
      const hue = b.sign > 0 ? C.teal : C.gold, X = sqrt(b.top / b.r), Y = sqrt(b.top / b.c), n = 40;
      for (const f of [.25, .5, .75]) rings.path(ring(b, f), C.dim, .3, 1, true);
      rims.path(ring(b, 1), hue, .6, 1.2, true);
      // The two ribs: the form along each axis, r x² and c y². Their color is the symbol of that coefficient.
      for (const [len, along] of [[X, 0], [Y, 1]]) { const pts = Array.from({length: n + 1}, (_, i) => { const t = -len + 2 * len * i / n, u = (along ? b.c : b.r) * t * t; return along ? [b.at[0], y(b, u), b.at[1] + t * b.k] : [b.at[0] + t * b.k, y(b, u), b.at[1]]; }); for (let i = 0; i < n; i++) ribs.seg(pts[i], pts[i + 1], hue, .95, 2, (s + .5 * along + .5 * i / n) / 4); }
    });
    this.world.setLines('either-rings', rings.data); this.world.setLines('either-rims', rims.data); this.world.setLines('either-ribs', ribs.data);
  }
  // The visitor's number: the admissible value nearest to it, if one of the four bowls shows it.
  number(n) {
    this.n = n; this.you = -1; this.mine = null; const a = nearest(S33, n); if (!a) return;
    const s = S33.forms.indexOf(a.f), i = this.b.bowls[s].pts.findIndex(p => p.x === a.x && p.y === a.y); if (i >= 0) { this.you = s * 4096 + i; this.mine = a; }
  }
  at(p) { this.p = p; this.ribs = smooth((p - .04) / .62); }
  pose(p, v) { return {yaw: lerp(.5, .1, smooth(p)), pitch: lerp(.44, .58, p), dist: fit(1.62, 1.18, v), ty: .17, fov: FOV}; }
  look() { return {lines: [{name: 'either-rings', alpha: 1}, {name: 'either-rims', alpha: 1}, {name: 'either-ribs', alpha: 1, draw: this.ribs, step: 1 / 160}], blur: 3, glow: .2, scale: 1.08, mark: this.you, markGrow: 3.2}; }
  tags() {
    const out = this.b.bowls.map((b, s) => ({key: 'b' + s, cls: 'name ' + (s < 2 ? 'under ' : '') + (b.sign > 0 ? 'teal' : 'gold'), html: form(b.r, b.c), at: s < 2 ? [b.at[0], b.base - .02, b.at[1]] : brim(b.at, b.base + .72, sqrt(b.top / b.r) * b.k, sqrt(b.top / b.c) * b.k, this.pose(this.p, this.act?.view ?? {asp: 1.6, aw: .5, ah: .84}))}));
    if (this.mine && !this.act?.view.tall) { const o = this.you * 4, P = this.cloud.pos; out.push({key: 'you', cls: 'you', text: fmt(this.mine.u), at: [P[o], P[o + 1], P[o + 2]]}); }
    return out;
  }
  tell(i) { if (i < 0 || i >= COUNT) return ''; const b = this.b.bowls[i >> 12], q = b.pts[i & 4095], v = value(b.r, b.c, q.x, q.y); return q.sign ? `${v} · sign ${q.sign > 0 ? '+1' : '−1'}` : `${v} · not admissible`; }
}

// ==== The two conventions. The four forms for q = 33 seen from above: one square of lattice points with |x|, |y| ≤ 31 for each form,
// 63 × 63 = 3,969 points, 15,876 in all. Three choices of A and B, and every sign is checked against the paper:
// (13) when A + B ≡ 1 (mod 4), otherwise (−1)^y (2A/a) from section 6, where y is the variable of the even coefficient.
export const CONVENTIONS = [[-5, 2], [5, 2], [1, 4]];
// On a phone every name stands above its square, because the corner below belongs to a button. The rows move apart for that.
const PHONE = innerWidth < 620, SIDE = 31, ROW = 2 * SIDE + 1, PACE = .0205, SPAN = SIDE * PACE, GAP = .24, ROWS = PHONE ? .46 : GAP;
const tileAt = s => [(s % 2 ? 1 : -1) * (SPAN + GAP / 2), (s < 2 ? 1 : -1) * (SPAN + ROWS / 2)];
export class Tiles extends Scene {
  build() {
    const S = S33, P = this.adopt(new Cloud()).pos, memo = new Map(); this.state = 0; this.fade = [1, 0, 0]; this.you = -1; this.mine = null;
    this.used = new Uint8Array(COUNT); this.ok = new Uint8Array(COUNT); this.u = new Int32Array(COUNT); this.z = new Int32Array(COUNT); this.even = new Uint8Array(COUNT);
    S.forms.forEach((f, s) => { const [cx, cz] = tileAt(s); for (let x = -SIDE; x <= SIDE; x++) for (let y = -SIDE; y <= SIDE; y++) {
      const m = this.index(s, x, y), o = m * 4; this.used[m] = 1; P[o] = cx + x * PACE; P[o + 1] = 0; P[o + 2] = cz - y * PACE;
      const j = judge(S, f, x, y); if (!j.ok) { P[o + 3] = .0032; continue; }
      let r = memo.get(j.u); if (!r) { r = norms(j.u)[0]; memo.set(j.u, r); }
      this.ok[m] = 1; this.u[m] = j.u; this.z[m] = mulmod(r[0], inverse(r[1], j.u), j.u); this.even[m] = mod(f.r % 2 ? y : x, 2) === 0 ? 1 : 0; P[o + 3] = .0086;
    } });
    this.states = CONVENTIONS.map(([A, B]) => this.colors(setup(33, A, B)));
    need(this.states[0].bad.join() === '0,0,0,0' && this.states[1].bad.every(n => n > 0) && this.states[2].bad.map(n => n > 0).join() === 'false,false,true,true', 'stripes on every form, and the wrong color on two of them');
    this.cloud.col.set(this.states[0].col); this.send(); this.lines(); this.number(this.n);
  }
  index(s, x, y) { return s * 4096 + (x + SIDE) * ROW + (y + SIDE); }
  colors(S) {
    const sign = new Int8Array(COUNT), col = new Uint8Array(HALF), bad = [0, 0, 0, 0], all = [0, 0, 0, 0];
    for (let m = 0; m < COUNT; m++) {
      const o = m * 4; if (!this.used[m]) continue; if (!this.ok[m]) { paint(col, o, C.dim, .34); continue; }
      const s = m >> 12, f = S.forms[s], u = this.u[m], J = jacobi(mod(S.A + S.B * this.z[m], u), u), want = jacobi(2 * S.A, f.a) * (S.first || this.even[m] ? 1 : -1);
      need(J === want, `the sign at ${fmt(u)} for (A, B) = (${S.A}, ${S.B})`);
      sign[m] = J; paint(col, o, J > 0 ? C.teal : C.gold, 1.4); all[s]++; if (J !== f.predict) bad[s]++;
    }
    return {S, sign, col, bad, all};
  }
  // A frame around each square in the color its coefficients predict, orange where the lights disagree.
  // Inside, one faint line along each lattice line on which the variable of the even coefficient is fixed, from its first lit point to its last,
  // in the color all of its lit points share. That they share one is checked here.
  lines() {
    const e = SPAN + .035;
    this.states.forEach((st, k) => {
      const L = new Strokes();
      st.S.forms.forEach((f, s) => {
        const [cx, cz] = tileAt(s), c = st.bad[s] ? C.orange : f.predict > 0 ? C.teal : C.gold, rows = f.r % 2 === 1;     // the even coefficient is on y, so the lines are rows
        L.path([[cx - e, 0, cz - e], [cx + e, 0, cz - e], [cx + e, 0, cz + e], [cx - e, 0, cz + e]], c, st.bad[s] ? .95 : .6, st.bad[s] ? 2 : 1.3, true);
        for (let t = -SIDE; t <= SIDE; t++) {
          let lo = 99, hi = -99, J = 0;
          for (let w = -SIDE; w <= SIDE; w++) { const m = rows ? this.index(s, w, t) : this.index(s, t, w); if (!this.ok[m]) continue; const g = st.sign[m]; need(!J || g === J, 'one sign along each line of the even variable'); J = g; lo = min(lo, w); hi = max(hi, w); }
          if (!J) continue; const a = rows ? [cx + lo * PACE, 0, cz - t * PACE] : [cx + t * PACE, 0, cz - lo * PACE], b = rows ? [cx + hi * PACE, 0, cz - t * PACE] : [cx + t * PACE, 0, cz - hi * PACE];
          L.seg(a, b, J > 0 ? C.teal : C.gold, .3, 1.1);
        }
      });
      this.world.setLines('either-frame-' + k, L.data);
    });
  }
  sign(k, s, x, y) { return this.states[k].sign[this.index(s, x, y)]; }
  number(n) { this.n = n; this.you = -1; this.mine = null; const a = nearest(S33, n); if (a && a.x <= SIDE && a.y <= SIDE) { this.you = this.index(S33.forms.indexOf(a.f), a.x, a.y); this.mine = a; } }
  use(k, ms = 650) { if (k === this.state) return; this.state = k; this.repaint(() => this.cloud.col.set(this.states[k].col), motion.reduced ? 0 : ms); }
  at(p) { this.p = p; if (this.scrub !== false) this.use(p < .34 ? 0 : p < .67 ? 1 : 2); }
  step(dt, now) { let busy = false; const k = now ? 1 : 1 - exp(-dt * 6); for (let i = 0; i < 3; i++) { const d = (i === this.state ? 1 : 0) - this.fade[i]; if (abs(d) > .004) { this.fade[i] += d * k; busy = true; } else this.fade[i] = i === this.state ? 1 : 0; } return busy; }
  pose(p, v) { const e = smooth(p); return {yaw: lerp(-.14, .08, e), pitch: lerp(1.04, 1.16, e), dist: fit(PHONE ? 1.86 : 1.72, 1.56, v), tx: .04, ty: -.02, tz: PHONE ? .12 : .04, fov: FOV}; }
  look() { const lines = []; this.fade.forEach((a, k) => a > .002 && lines.push({name: 'either-frame-' + k, alpha: a})); return {lines, blur: 2.2, glow: .2, gain: 1.05, mark: this.you, markGrow: 3}; }
  tags() {
    const st = this.states[this.state], few = this.act?.view.tall, out = st.S.forms.map((f, s) => {
      const [cx, cz] = tileAt(s), front = s < 2 && !PHONE, fails = st.bad[s] > 0;
      return {key: 't' + s, cls: 'name ' + (front ? 'under ' : '') + (fails ? 'orange' : f.predict > 0 ? 'teal' : 'gold'), html: form(f.r, f.c) + (few ? '' : `<small> · (${f.r}/${abs(st.S.A)}) = ${f.predict > 0 ? '+1' : '−1'}</small>`), at: [cx, 0, front ? cz + SPAN + .05 : cz - SPAN - (PHONE ? -.07 : .05)]};
    });
    if (this.mine && !this.act?.view.tall) { const o = this.you * 4, P = this.cloud.pos; out.push({key: 'you', cls: 'you', text: fmt(this.mine.u), at: [P[o], P[o + 1], P[o + 2]]}); }
    return out;
  }
  tell(i) {
    if (i < 0 || i >= COUNT || !this.used[i]) return ''; const s = i >> 12, f = S33.forms[s], j = i & 4095, x = floor(j / ROW) - SIDE, y = j % ROW - SIDE, v = value(f.r, f.c, x, y);
    return this.ok[i] ? `${v} · sign ${this.states[this.state].sign[i] > 0 ? '+1' : '−1'}` : `${v} · not admissible`;
  }
}
// ==== Every q at once. One row for each q up to 281 that meets the hypotheses, one dish for each of its forms, each with its smallest values.
// A point (x, y) of rx² + cy² sits at (x√r, y√c), so equal values lie on circles, and its height is the value.
export const FIELD_TOP = 281;
const DISH = .155, ACROSS = .4, LOW = -.1, DEEP = .17, BW = .98, BD = .96, COLS = 5;
export class Field extends Scene {
  build() {
    const qs = []; for (let q = 9; q <= FIELD_TOP; q += 8) if (hypotheses(q).primes) qs.push(q);
    const sets = qs.map(q => q === 33 ? S33 : setup(q)), dishes = sets.flatMap((S, row) => S.forms.map((f, k) => ({S, f, row, k, n: S.forms.length}))), per = floor(COUNT / dishes.length);
    need(qs.length === 19 && dishes.length === 52 && per === 315, 'nineteen values of q with 52 forms');
    const cloud = this.adopt(new Cloud()), P = cloud.pos, K2 = cloud.col, L = new Strokes(); this.qs = qs; this.sets = sets; this.dishes = dishes; this.per = per; this.owner = new Int16Array(COUNT).fill(-1); this.pt = []; this.lit = 0;
    dishes.forEach((d, di) => {
      const [cx, cz] = this.center(d), list = smallest(d.f.r, d.f.c, per), top = list[per - 1][0], k = DISH / sqrt(top), sr = sqrt(d.f.r) * k, sc = sqrt(d.f.c) * k; d.at = [cx, cz]; d.lit = 0; d.plus = 0;
      list.forEach(([u, x, y], i) => {
        const m = di * per + i, o = m * 4, j = judge(d.S, d.f, x, y); this.owner[m] = di; this.pt[m] = [x, y, u];
        P[o] = cx + x * sr; P[o + 1] = LOW + DEEP * u / top; P[o + 2] = cz - y * sc;
        if (!j.ok) { P[o + 3] = .0034; paint(K2, o, C.dim, .3); return; }
        const [E, Fv] = norms(u)[0], J = evaluate(d.S, u, E, Fv).J; need(J === d.f.predict, `the sign at ${fmt(u)} for q = ${d.S.q}`);
        P[o + 3] = .0068; paint(K2, o, J > 0 ? C.teal : C.gold, 1.3); d.lit++; this.lit++;
      });
      L.path(Array.from({length: 72}, (_, i) => { const t = TAU * i / 72; return [cx + DISH * cos(t), LOW + DEEP, cz + DISH * sin(t)]; }), d.f.predict > 0 ? C.teal : C.gold, .55, 1.1, true);
    });
    this.world.setLines('either-dishes', L.data); this.send();
  }
  // One block for each q, five to a row, in the order of q. Inside a block the forms stand as in the opening: 1 and 2 in front, then the others.
  block(i) { const r = floor(i / COLS), shift = r === 3 ? .5 : 0; return [(i % COLS - (COLS - 1) / 2 + shift) * BW, (r - 1.5) * BD]; }
  center(d) { const [bx, bz] = this.block(d.row), two = d.n === 2; return [bx + ((two ? d.k : d.k % 2) - .5) * ACROSS, bz + (two ? 0 : (.5 - floor(d.k / 2)) * ACROSS)]; }
  // From one bowl to all of them: the camera starts at 2x² + 33y², the form of the example 83, and moves back until every dish is in view.
  get out() { return smooth((this.p - .06) / .82); }
  pose(p, v) {
    const e = this.out, [x0, z0] = this.dishes[3].at, near = fit(.44, .3, v), far = fit(2.62, 2.05, v);
    need(this.dishes[3].S.q === 33 && this.dishes[3].f.r === 2, 'the dish of 2x² + 33y²');
    return {yaw: lerp(-.32, -.06, e), pitch: lerp(.62, .98, e), dist: Math.exp(lerp(Math.log(near), Math.log(far), e)), tx: lerp(x0, 0, e), ty: lerp(LOW + .06, 0, e), tz: lerp(z0, .08, e), fov: FOV};
  }
  look() { return {lines: [{name: 'either-dishes', alpha: 1}], blur: lerp(3.2, 1.8, this.out), glow: .2, gain: 1.08, fog: lerp(.1, .05, this.out), shadeText: lerp(1.2, .8, this.out), mark: -1}; }
  tags() {
    const out = [], e = this.out, few = this.act?.view.tall, d3 = this.dishes[3];
    if (e < .35) out.push({key: 'one', cls: 'name gold under', html: `${form(2, 33)}<small> · <i>q</i> = 33</small>`, at: [d3.at[0], LOW, d3.at[1] + DISH + .02]});
    if (e > .55) this.qs.forEach((q, i) => { if (few ? i % 3 : i % 2) return; const [bx, bz] = this.block(i), n = this.sets[i].forms.length; out.push({key: 'q' + q, cls: 'tick', html: `<i>q</i> = ${q}`, at: [bx, LOW, bz + (n === 2 ? DISH + .07 : ACROSS / 2 + DISH + .07)]}); });
    return out;
  }
  tell(i) {
    if (i < 0 || this.owner[i] < 0) return ''; const d = this.dishes[this.owner[i]], [x, y, u] = this.pt[i], A = abs(d.S.A), ok = judge(d.S, d.f, x, y).ok;
    return `q = ${d.S.q}: ${value(d.f.r, d.f.c, x, y)} · ` + (ok ? `sign ${d.f.predict > 0 ? '+1' : '−1'}, as (${d.f.r}/${A}) predicts` : 'not admissible');
  }
}
export const form = (r, c) => `${r === 1 ? '' : r}<i>x</i>² + ${c}<i>y</i>²`;
export const value = (r, c, x, y) => `${r === 1 ? '' : r + '·'}${minus(x < 0 ? `(${x})` : x)}² + ${c}·${minus(y < 0 ? `(${y})` : y)}² = ${fmt(r * x * x + c * y * y)}`;
// The admissible value nearest to n among the forms of S, with its point (x, y ≥ 0).
export function nearest(S, n, limit = 4000) {
  for (let d = 0; d <= limit; d++) for (const u of d ? [n - d, n + d] : [n]) {
    if (u < 3 || u % 2 === 0 || gcd(u, S.q) > 1) continue; let done = null;
    for (const f of S.forms) { for (let y = 0; f.c * y * y <= u && !done; y++) { const x2 = (u - f.c * y * y) / f.r, x = isqrt(Math.max(0, Math.floor(x2))); if (Number.isInteger(x2) && x * x === x2 && gcd(x, y) === 1 && judge(S, f, x, y).ok) done = {u, f, x, y}; } if (done) return done; }
  }
  return null;
}

// ==== The workbench: one form of one q as a large bowl. Lights are tested one at a time, or all at once.
// bowl() keeps the lattice points of each form and the signs found so far, so that the picture and the text share them.
export const LAB = 4096;
const WIDE = 1.02, TALL = 1.02, FLOOR = -.52, BOWLS = new Map();
export function bowl(S, k) {
  const f = S.forms[k], key = `${S.q}/${S.A}/${S.B}/${f.r}`;
  if (!BOWLS.has(key)) {
    const list = smallest(f.r, f.c, LAB), pts = list.map(([u, x, y]) => ({u, x, y})), adm = new Uint8Array(LAB);
    pts.forEach((p, i) => { adm[i] = judge(S, f, p.x, p.y).ok ? 1 : 0; });
    BOWLS.set(key, {key, S, f, k, pts, adm, sgn: new Int8Array(LAB), top: list[LAB - 1][0], at: new Map(pts.map((p, i) => [p.x + ',' + p.y, i]))});
  }
  return BOWLS.get(key);
}
export class Bench extends Scene {
  build() {
    this.adopt(new Cloud()); this.sel = -1; this.you = -1; this.mixv = 1; this.from = new Float32Array(HALF); this.to = new Float32Array(HALF); this.fromCol = new Uint8Array(HALF); this.pulse = -1; this.flash = 0;
    this.use(S33, 1, true);
  }
  // Another q or another form. The bowl reshapes itself, and the lights of the last one fade.
  use(S, k, now) {
    const d = bowl(S, k); if (this.d === d && !now) return;
    const P = this.cloud.pos; this.from.set(P.subarray(0, HALF)); this.fromCol.set(this.cloud.col.subarray(0, HALF));
    this.d = d; this.S = S; this.k = k; this.f = d.f; this.pts = d.pts; this.adm = d.adm; this.sgn = d.sgn; this.base = 4096 * (k % 4); this.top = d.top; this.scale = WIDE / sqrt(d.top / d.f.r);
    this.to.fill(0); for (let i = 0; i < LAB; i++) { const p = this.pts[i], o = (this.base + i) * 4; this.to[o] = p.x * this.scale; this.to[o + 1] = this.height(p.u); this.to[o + 2] = p.y * this.scale; this.to[o + 3] = this.adm[i] ? .0105 : .0052; }
    if (now) { P.set(this.to); this.mixv = 1; } else this.mixv = 0;
    this.sel = -1; this.selPoint = null; this.strokes(); this.number(this.n); this.dirty = true;
  }
  // The visitor's light: the admissible value nearest to their number, when this bowl shows it.
  number(n) { this.n = n; this.you = -1; if (!this.d) return; const a = nearest(this.S, n); if (a && a.f === this.f) { const i = this.index(a.x, a.y); if (i >= 0) this.you = this.base + i; } this.dirty = true; }
  height(u) { return FLOOR + TALL * u / this.top; }
  index(x, y) { return this.d.at.get(x + ',' + y) ?? -1; }
  // Rings for a quarter, a half and three quarters of the top value, the rim, and the two ribs r x² and c y² in the color their symbols predict.
  strokes() {
    const {f, scale, top} = this, L = new Strokes(), ring = (u, c, a, w) => L.path(Array.from({length: 128}, (_, i) => { const t = TAU * i / 128; return [cos(t) * sqrt(u / f.r) * scale, this.height(u), sin(t) * sqrt(u / f.c) * scale]; }), c, a, w, true);
    for (const t of [.25, .5, .75]) ring(t * top, C.dim, .32, 1); ring(top, C.dim, .5, 1.2);
    this.world.setLines('either-lab-rings', L.data);
    const R = new Strokes(), hue = f.predict > 0 ? C.teal : C.gold, n = 48;
    for (const [len, along] of [[sqrt(top / f.r), 0], [sqrt(top / f.c), 1]]) { const pts = Array.from({length: n + 1}, (_, i) => { const t = -len + 2 * len * i / n, u = (along ? f.c : f.r) * t * t; return along ? [0, this.height(u), t * scale] : [t * scale, this.height(u), 0]; }); R.path(pts, hue, .85, 1.6); }
    this.world.setLines('either-lab-ribs', R.data); this.ring();
  }
  // The level of the selected point: every lattice point on it represents the same u.
  ring() {
    const p = this.selPoint, L = new Strokes();
    if (p && p.u <= this.top) { const i = this.index(p.x, p.y), s = i >= 0 ? this.sgn[i] : 0, c = !p.ok ? C.dim : s > 0 ? C.teal : s < 0 ? C.gold : C.sky; L.path(Array.from({length: 128}, (_, k) => { const t = TAU * k / 128; return [cos(t) * sqrt(p.u / this.f.r) * this.scale, this.height(p.u), sin(t) * sqrt(p.u / this.f.c) * this.scale]; }), c, .95, 1.8, true); }
    this.world.setLines('either-lab-sel', L.data);
  }
  select(p) { this.selPoint = p; this.sel = p ? this.index(p.x, p.y) : -1; this.ring(); this.dirty = true; }
  // A test was made at light i: it takes its sign and flashes once.
  record(i, J) { if (i < 0) return; this.sgn[i] = J; if (i === this.sel) this.ring(); this.pulse = i; this.flash = 1; this.dirty = true; }
  step(dt, now) {
    let busy = false;
    if (this.mixv < 1) { this.mixv = now ? 1 : min(1, this.mixv + dt / .9); busy = true; }
    if (this.flash > 0) { this.flash = now ? 0 : max(0, this.flash - dt * 2.2); busy = true; }
    if (busy) this.dirty = true; return busy;
  }
  flush() {
    if (!this.dirty) return; this.dirty = false; const P = this.cloud.pos, K = this.cloud.col, e = smoother(this.mixv);
    for (let o = 0; o < HALF; o++) P[o] = this.from[o] + (this.to[o] - this.from[o]) * e;
    if (e < 1) { K.set(this.fromCol); for (let o = 3; o < HALF; o += 4) K[o] *= 1 - e; } else K.fill(0, 0, HALF);
    for (let i = 0; i < LAB; i++) {
      const o = (this.base + i) * 4, s = this.sgn[i], on = i === this.sel ? 1 : 0, glowUp = i === this.pulse ? this.flash : 0;
      const c = !this.adm[i] ? C.dim : s > 0 ? C.teal : s < 0 ? C.gold : mix(C.sky, C.dim, .35), g = !this.adm[i] ? .34 : s ? 1.35 : .8;
      paint(K, o, c, g * (1 + .9 * on + 1.6 * glowUp) * (e < 1 ? e : 1)); P[o + 3] = this.to[o + 3] * (1 + .9 * on + .8 * glowUp) * (s ? 1.18 : 1);
    }
    this.send();
  }
  pose(p, v) { return {yaw: lerp(.62, .38, smooth(p)), pitch: .6, dist: fit(v.tall || innerWidth < 1200 ? 1.36 : 1.16, .9, v), ty: -.08, fov: FOV}; }
  look() { return {lines: [{name: 'either-lab-rings', alpha: 1}, {name: 'either-lab-ribs', alpha: 1}, {name: 'either-lab-sel', alpha: 1}], blur: 2.6, glow: .2, gain: 1.08, scale: 1.05, mark: this.you, markGrow: 3}; }
  tags() {
    const {f, S, scale, top} = this, A = abs(S.A), few = this.act?.view.tall, X = sqrt(top / f.r) * scale, Y = sqrt(top / f.c) * scale, out = [];
    const sym = (k, hue) => ({cls: 'tick ' + hue, text: `(${k}/${A}) = ${f.predict > 0 ? '+1' : '−1'}`}), hue = f.predict > 0 ? 'teal' : 'gold';
    out.push({key: 'rx', ...sym(f.r, hue), at: [-X - .1, this.height(top) + .02, 0]});
    if (!few) out.push({key: 'ry', ...sym(f.c, hue), at: [0, this.height(top) + .05, -Y - .05]});
    if (this.selPoint && this.sel >= 0) { const o = (this.base + this.sel) * 4, P = this.cloud.pos; out.push({key: 'sel', cls: 'pick', text: fmt(this.selPoint.u), at: [P[o], P[o + 1], P[o + 2]]}); }
    if (this.you >= 0 && this.you !== this.base + this.sel) { const o = this.you * 4, P = this.cloud.pos; out.push({key: 'you', cls: 'you', text: fmt(this.pts[this.you - this.base].u), at: [P[o], P[o + 1], P[o + 2]]}); }
    return out;
  }
  point(i) { const j = i - this.base; return j >= 0 && j < LAB ? j : -1; }
  tell(i) {
    const j = this.point(i); if (j < 0) return ''; const p = this.pts[j], s = this.sgn[j], v = value(this.f.r, this.f.c, p.x, p.y);
    return !this.adm[j] ? `${v} · not admissible` : s ? `${v} · tested, sign ${s > 0 ? '+1' : '−1'}` : `${v} · not yet tested`;
  }
}

// ==== Sections 2 and 3 in the plane of ℤ[√−2]. P + Q√−2 sits at (P, Q√2), so its distance from the middle is the square root of its norm.
// Points 0 to 16,383 are the elements of smallest norm and stay in place. Points 16,384 to 32,767 are the same elements multiplied by C + D√−2.
const K = .05, place = (P, Q) => [P * K, 0, -Q * R2 * K];
export class Ring extends Scene {
  build() {
    this.count = CAPACITY; const cloud = this.adopt(new Cloud()), list = [];
    for (let Q = -66; Q <= 66; Q++) for (let P = -95; P <= 95; P++) { const n = P * P + 2 * Q * Q; if (n <= 8200) list.push([n, Q, P]); }
    list.sort((a, b) => a[0] - b[0] || a[1] - b[1] || a[2] - b[2]); need(list.length > COUNT, 'enough elements'); list.length = COUNT;
    this.P = new Int16Array(COUNT); this.Q = new Int16Array(COUNT); this.N = new Int32Array(COUNT); list.forEach(([n, Q, P], i) => { this.P[i] = P; this.Q[i] = Q; this.N[i] = n; });
    const find = (P, Q) => { for (let i = 0; i < COUNT; i++) if (this.P[i] === P && this.Q[i] === Q) return i; need(false, `${P} + ${Q}√−2 is in the picture`); };
    const S = S33, f = S.forms[2]; this.w = f.w; this.rs = f.rest; need(this.w.join() === '-1,1' && this.rs.join() === '3,1', 'the factors for a = 3');
    this.one = find(1, 0); this.at1 = find(...this.w); this.atR = find(...this.rs); this.atA = find(S.A, S.B);
    // Proposition 3.2: E + F√−2 = (C + D√−2) + 2bv²(C − D√−2), with v = CD. For q = 33 and a = 3 that is 22 steps of −1 − √−2.
    const [Cw, Dw] = this.w, v = Cw * Dw, steps = 2 * f.b * v * v; this.steps = steps; this.walk = Array.from({length: steps + 1}, (_, k) => find(Cw + k * Cw, Dw - k * Dw));
    need(steps === 22 && this.P[this.walk[22]] === -23 && this.Q[this.walk[22]] === -21 && this.N[this.walk[22]] === 1411, 'the walk ends at −23 − 21√−2, of norm 1,411');
    // Every element of norm 1,411 lies on the gold circle: ±23 ± 21√−2 and ±31 ± 15√−2.
    this.circle = norms(1411).flatMap(([E, F]) => [[E, F], [-E, F], [E, -F], [-E, -F]]).map(([E, F]) => find(E, F)); need(this.circle.length === 8 && this.circle.every(i => this.N[i] === 1411), 'eight elements of norm 1,411');
    this.r = sqrt(3); this.theta = atan2(Dw * R2, Cw); this.tau = -1; this.go = 0; this.zoom = 0; this.shown = '';            // |C + D√−2| = √3 and its angle
    this.lines(); this.at(0, 'factor');
  }
  lines() {
    const L = new Strokes(), circle = (n, c, a, w, dash = 0) => L.path(Array.from({length: 160}, (_, i) => { const t = TAU * i / 160, r = sqrt(n) * K; return [r * cos(t), 0, -r * sin(t)]; }), c, a, w, true, dash);
    circle(3, C.teal, .5, 1.1); circle(11, C.sky, .4, 1); circle(33, C.gold, .7, 1.4); this.world.setLines('either-norms', L.data);
    // The two paths w^τ·1 and w^τ·(R + S√−2), the spirals the lights follow.
    const S2 = new Strokes(), spiral = ([P, Q], c, a) => { const z = [P, Q * R2], pts = Array.from({length: 65}, (_, i) => { const t = i / 64, g = this.r ** t, h = this.theta * t, x = g * (z[0] * cos(h) - z[1] * sin(h)), y = g * (z[0] * sin(h) + z[1] * cos(h)); return [x * K, 0, -y * K]; }); S2.path(pts, c, a, 1.5); };
    spiral([1, 0], C.teal, .8); spiral(this.rs, C.gold, .9); this.world.setLines('either-spirals', S2.data);
    const W = new Strokes(), pts = this.walk.map(i => place(this.P[i], this.Q[i]));
    for (let k = 0; k < this.steps; k++) W.seg(pts[k], pts[k + 1], C.gold, .9, 1.7, (k + 1) / this.steps);
    this.world.setLines('either-walk', W.data);
    const O = new Strokes(); O.path(Array.from({length: 256}, (_, i) => { const t = TAU * i / 256, r = sqrt(1411) * K; return [r * cos(t), 0, -r * sin(t)]; }), C.gold, .75, 1.5, true); this.world.setLines('either-1411', O.data);
  }
  // τ: how far the copy has been multiplied by C + D√−2. go: how far the walk has come.
  at(p, variant) {
    this.p = p; this.variant = variant; const walk = variant === 'walk';
    const tau = walk ? 1 - smooth(p / .14) : smooth((p - .1) / .62), go = walk ? smooth((p - .2) / .55) : 0, zoom = walk ? smooth((p - .05) / .6) : 0, key = [tau, go, zoom].map(v => v.toFixed(4)).join('/');
    if (key === this.shown) return; this.shown = key; this.tau = tau; this.go = go; this.zoom = zoom; this.paint();
  }
  // The fixed lattice is quiet and fades far from the middle. The copy is bright. Lights grow as the camera moves back, so the lattice stays a lattice.
  paint() {
    const {pos: P, col: Kc} = this.cloud, tau = this.tau, g = this.r ** tau, h = this.theta * tau, cs = cos(h) * g, sn = sin(h) * g, vis = smooth(tau * 6), go = this.go * this.steps, z = this.zoom;
    const size = lerp(.0047, .0105, z), glow = lerp(.62, .95, z), far = lerp(190, 2600, z), base = mix(C.dim, C.sky, .22);
    for (let i = 0; i < COUNT; i++) {
      const o = i * 4, x = this.P[i], y = this.Q[i] * R2, N = this.N[i], fade = 1 - smooth((N - far) / (far * 1.6));
      P[o] = x * K; P[o + 1] = 0; P[o + 2] = -y * K; P[o + 3] = size; paint(Kc, o, base, glow * (.12 + .88 * fade));
      const c = o + HALF, seen = 1 - smooth((N * g * g - far) / (far * 1.6)); P[c] = (x * cs - y * sn) * K; P[c + 1] = 0; P[c + 2] = -(x * sn + y * cs) * K; P[c + 3] = vis ? .0068 : 0; paint(Kc, c, C.teal, 1.2 * vis * (.15 + .85 * seen));
    }
    // The gold light A + B√−2 and the two lights that travel: 1 to C + D√−2, and R + S√−2 to A + B√−2.
    const big = (i, s, c, gl) => { P[i * 4 + 3] = s; paint(Kc, i * 4, c, gl); };
    big(this.atA, lerp(.0145, .02, z), C.gold, 2.1); big(this.at1, lerp(.0105, .016, z), C.teal, 1.4); big(this.atR, .0095, mix(C.dim, C.sky, .7), .95 * (1 - z));
    if (this.variant !== 'walk') { big(COUNT + this.one, .013, C.teal, 2 * vis + .01); big(COUNT + this.atR, .015, mix(C.teal, C.gold, smooth((tau - .55) / .45)), 2.2 * vis + .01); }
    else {
      this.walk.forEach((i, k) => { const on = clamp(go - k + 1, 0, 1); if (on > 0 && k) big(i, lerp(size, k === this.steps ? .03 : .015, on), k === this.steps ? C.gold : mix(C.dim, C.gold, on), lerp(.5, k === this.steps ? 2.8 : 1.5, on)); });
      const ring = smooth((this.go - .8) / .2); if (ring > 0) for (const i of this.circle) if (i !== this.walk[this.steps]) big(i, lerp(size, .02, ring), mix(C.dim, C.gold, ring), lerp(.5, 2, ring));
    }
    this.send(3, 128);
  }
  // The element at the walk's front, for the sentence beside the picture.
  get front() { const k = min(this.steps, floor(this.go * this.steps + 1e-6)), i = this.walk[k]; return {k, P: this.P[i], Q: this.Q[i], N: this.N[i]}; }
  pose(p, v, variant) {
    if (variant === 'walk') { const e = smooth((p - .05) / .6); return {yaw: lerp(.1, -.42, e), pitch: lerp(1.2, .92, e), dist: lerp(fit(.6, .52, v), fit(2.02, 1.66, v), e), tx: lerp(0, -.14, e), tz: lerp(0, .18, e), fov: FOV}; }
    const e = smooth(p); return {yaw: lerp(.32, .1, e), pitch: lerp(1.12, 1.2, e), dist: fit(.6, .52, v), fov: FOV};
  }
  look(p, v, variant) {
    const walk = variant === 'walk', tau = this.tau, go = this.go;
    return {lines: [{name: 'either-norms', alpha: walk ? 1 - .6 * go : 1}, {name: 'either-spirals', alpha: walk ? 1 - smooth(p / .14) : .85, draw: walk ? 1 : tau}, {name: 'either-walk', alpha: walk ? 1 : 0, draw: go, step: 1 / this.steps}, {name: 'either-1411', alpha: walk ? smooth((go - .8) / .2) : 0}],
      blur: walk ? 1.6 : 2.2, glow: .2, gain: 1.1, fog: walk ? .06 : .22, mark: -1};
  }
  spot(i) { const o = i * 4, P = this.cloud.pos; return [P[o], P[o + 1], P[o + 2]]; }
  tags(p, variant) {
    const out = [], tau = this.tau, few = this.act?.view.tall;
    if (variant === 'walk') {
      out.push({key: 'w', cls: 'name teal', html: '−1 + √−2', at: this.spot(this.at1)});
      if (this.go > .98) { out.push({key: 'E', cls: 'name gold under', html: '−23 − 21√−2', at: this.spot(this.walk[this.steps])}); if (!few) out.push({key: 'n', cls: 'tick gold', html: 'norm 1,411', at: [sqrt(1411) * K * 1.12 * cos(.9), 0, -sqrt(1411) * K * 1.12 * sin(.9)]}); }
      return out;
    }
    out.push({key: 'A', cls: 'name gold', html: '−5 + 2√−2', at: this.spot(this.atA)});
    out.push({key: 'R', cls: 'name', html: '3 + √−2', at: this.spot(this.atR)}, {key: 'w', cls: 'name teal', html: '−1 + √−2', at: this.spot(this.at1)}, {key: 'one', cls: 'name teal under', text: '1', at: this.spot(this.one)});
    return out;
  }
  tell(i) {
    if (i < 0) return ''; const j = i % COUNT, name = elt(this.P[j], this.Q[j]);
    if (i >= COUNT) return `(−1 + √−2)(${name}) = ${elt(this.w[0] * this.P[j] - 2 * this.w[1] * this.Q[j], this.w[0] * this.Q[j] + this.w[1] * this.P[j])} · norm ${fmt(3 * this.N[j])}`;
    return `${name} · norm ${fmt(this.N[j])}`;
  }
}
// P + Q√−2 written out, for example −5 + 2√−2, 3 − √−2 or −√−2.
export const elt = (P, Q) => { if (!Q) return minus(P); const t = (abs(Q) === 1 ? '' : abs(Q)) + '√−2'; return P ? `${minus(P)} ${Q < 0 ? '−' : '+'} ${t}` : (Q < 0 ? '−' : '') + t; };

// ==== Section 4 on a board of remainders modulo 33: rows by the remainder modulo 3, columns by the remainder modulo 11.
// Each light is one input (4) of the four forms. It stands in the cell of M + X. A light whose M + X shares a factor with 33 is orange,
// and the square (d + v√−2)² moves it to the cell of m + X′. No light ever stands in a cell whose symbol is −1.
const CELL = .2, LAYER = 12, RISE = .0052, RAD = .046;
const cellAt = k => [((k % 11) - 5) * CELL, ((k % 3) - 1) * CELL * 1.25];
export class Board extends Scene {
  build() {
    const S = S33, cloud = this.adopt(new Cloud()), raw = [];
    // Every input with x, y > 0 first, then its sign variants. Values up to the largest complete value that still fits.
    S.forms.forEach(f => { const Y = floor(sqrt(26000 / f.c)); for (let y = 1; y <= Y; y++) for (let x = 1; f.r * x * x + f.c * y * y <= 26000; x++) { const j = judge(S, f, x, y); if (j.ok) raw.push({u: j.u, f, x, y, reps: norms(j.u)}); } });
    raw.sort((a, b) => a.u - b.u || a.f.i - b.f.i || a.y - b.y || a.x - b.x);
    const items = []; let i = 0;
    while (i < raw.length) { let j = i, add = 0; while (j < raw.length && raw[j].u === raw[i].u) { add += 16 * raw[j].reps.length; j++; } if (items.length + add > COUNT) break; for (let k = i; k < j; k++) { const r = raw[k]; for (const [sx, sy] of [[1, 1], [-1, 1], [1, -1], [-1, -1]]) for (const [E0, F0] of r.reps) for (const [se, sf] of [[1, 1], [-1, 1], [1, -1], [-1, -1]]) items.push({u: r.u, f: r.f, x: sx * r.x, y: sy * r.y, E: se * E0, F: sf * F0}); } i = j; }
    this.top = items.at(-1).u; this.items = items; this.used = items.length;
    const n = items.length, before = new Int8Array(n), after = new Int8Array(n), tower = new Map(), height = new Uint16Array(n), slot2 = new Uint16Array(n);
    items.forEach((it, m) => { const o = direct(S, it.f, it.x, it.y, it.E, it.F); it.k = o.k; it.to = o.fixed; it.d = o.d; it.M = o.M; it.X = o.X; const c = tower.get(o.k) ?? 0; height[m] = c; tower.set(o.k, c + 1); });
    // Units that ever appear, units that never do, and the cells of numbers sharing a factor with 33
    const plus = [], minusCells = [], zero = []; for (let k = 0; k < 33; k++) (gcd(k, 33) > 1 ? zero : jacobi(k, 33) > 0 ? plus : minusCells).push(k);
    need(items.every(it => gcd(it.k, 33) > 1 || jacobi(it.k, 33) === 1) && minusCells.every(k => !tower.has(k)), 'no input stands on a remainder with symbol −1');
    // The movers leave from the top of their towers, and stack onto the towers of their new cells in the order they leave.
    const movers = items.map((it, m) => m).filter(m => items[m].d > 1), depart = new Float32Array(n);
    movers.forEach(m => { const k = items[m].k, h = tower.get(k); depart[m] = 1 - (height[m] + .5) / h; });
    movers.sort((a, b) => depart[a] - depart[b] || a - b);
    const grow = new Map([...tower].filter(([k]) => gcd(k, 33) === 1)); movers.forEach(m => { const t = items[m].to, c = grow.get(t) ?? 0; slot2[m] = c; grow.set(t, c + 1); });
    this.order = new Float32Array(n); movers.forEach((m, r) => { this.order[m] = r / max(1, movers.length - 1); });
    this.height = height; this.slot2 = slot2; this.movers = movers.length; this.tower = tower; this.grow = grow; this.plus = plus; this.minusCells = minusCells; this.zero = zero;
    this.ex = items.findIndex(it => it.f.r === 1 && it.x === -1 && it.y === 1 && it.E === 7 && it.F === 3); need(this.ex >= 0 && items[this.ex].k === 6 && items[this.ex].to === 32, 'the input of Example 4.1');
    this.fixShown = -1; this.lines(); this.number(this.n); this.at(0);
  }
  // A light's place: slot j of the tower in cell k
  spot(k, j) { const [x, z] = cellAt(k), layer = floor(j / LAYER), a = TAU * ((j % LAYER) / LAYER + layer * GOLDEN * .5); return [x + RAD * cos(a), -.42 + .012 + layer * RISE, z + RAD * sin(a)]; }
  lines() {
    const L = new Strokes(), base = -.42, ring = (k, c, a, w) => { const [x, z] = cellAt(k); L.path(Array.from({length: 48}, (_, i) => { const t = TAU * i / 48; return [x + (RAD + .026) * cos(t), base, z + (RAD + .026) * sin(t)]; }), c, a, w, true); };
    for (let k = 0; k < 33; k++) ring(k, gcd(k, 33) > 1 ? C.dim : jacobi(k, 33) > 0 ? C.teal : C.gold, gcd(k, 33) > 1 ? .4 : .85, gcd(k, 33) > 1 ? 1 : 1.4);
    this.world.setLines('either-board', L.data);
  }
  number(n) {
    this.n = n; this.you = -1; this.mine = null; const a = nearest(S33, n); if (!a || a.u > this.top) return; const [E, F_] = norms(a.u)[0];
    const m = this.items.findIndex(it => it.f === a.f && it.x === a.x && it.y === a.y && it.E === E && it.F === F_); if (m >= 0) { this.you = m; this.mine = a; }
  }
  // fix: how far the square has done its work, from 0 to 1.
  at(p) {
    this.p = p; const fix = smooth((p - .18) / .6); if (fix === this.fixShown) return; this.fix = fix; this.fixShown = fix;
    const {pos: P, col: Kc} = this.cloud, items = this.items;
    for (let m = 0; m < COUNT; m++) {
      const o = m * 4; if (m >= this.used) { P[o + 3] = 0; Kc[o + 3] = 0; continue; }
      const it = items[m], a = this.spot(it.k, this.height[m]), ex = m === this.ex ? 1 : 0;
      if (it.d === 1) { P.set(a, o); P[o + 3] = .0066 + .006 * ex; paint(Kc, o, C.teal, 1.05 + 1.2 * ex); continue; }
      const start = this.order[m] * .62, e = smoother(clamp((fix - start) / .38, 0, 1)), b = this.spot(it.to, this.slot2[m]), lift = sin(PI * e) * (.26 + .1 * (m % 7) / 6);
      P[o] = lerp(a[0], b[0], e); P[o + 1] = lerp(a[1], b[1], e) + lift; P[o + 2] = lerp(a[2], b[2], e); P[o + 3] = (.0066 + .007 * ex) * (1 + .5 * sin(PI * e));
      paint(Kc, o, mix(C.orange, C.teal, smooth((e - .55) / .45)), (1.15 + 1.4 * ex) * (1 + .4 * sin(PI * e)));
    }
    this.send(3);
  }
  pose(p, v) { const e = smooth(p); return {yaw: lerp(-.28, .16, e), pitch: lerp(.5, .66, e), dist: fit(1.28, .84, v), ty: -.1, tz: 0, fov: FOV}; }
  look() { return {lines: [{name: 'either-board', alpha: 1}], blur: 2.2, glow: .2, gain: 1.05, fog: .12, mark: this.you, markGrow: 2.6}; }
  tags(p) {
    const few = this.act?.view.tall, out = [], over = (k, n) => { const [x, z] = cellAt(k); return [x, -.42 + .03 + n / LAYER * RISE, z]; };
    const start = this.order[this.ex] * .62, e = smoother(clamp((this.fix - start) / .38, 0, 1)), from = over(6, this.tower.get(6) * (1 - this.fix)), to = over(32, this.grow.get(32));
    out.push({key: 'ex', cls: 'name plate ' + (e < .5 ? 'orange' : 'teal'), html: `67: ${e < .5 ? '<i>M</i> + <i>X</i> = 6' : '<i>m</i> + <i>X</i>′ ≡ −1'}`, at: mix(from, to, e)});
    if (!few && innerWidth >= 1200) { out.push({key: 'r0', cls: 'lead', text: 'multiples of 3', at: [cellAt(0)[0] - CELL * .7, -.42, cellAt(0)[1]]}, {key: 'c0', cls: 'under', text: 'multiples of 11', at: [cellAt(0)[0], -.42, cellAt(2)[1] + RAD * 2]}, {key: 'minus', cls: 'gold under', text: 'symbol −1', at: [cellAt(5)[0], -.42, cellAt(5)[1] + RAD * 2]}); }
    if (this.mine && !few) { const o = this.you * 4, P = this.cloud.pos; out.push({key: 'you', cls: 'you', text: fmt(this.mine.u), at: [P[o], P[o + 1], P[o + 2]]}); }
    return out;
  }
  tell(i) {
    if (i < 0 || i >= this.used) return ''; const it = this.items[i], f = it.f, here = this.fix > this.order[i] * .62 + .3 && it.d > 1 ? it.to : it.k;
    return `${value(f.r, f.c, it.x, it.y)} = ${minus(it.E)}² + 2·${minus(it.F < 0 ? `(${it.F})` : it.F)}² · M + X = ${minus(it.M + it.X)}` + (it.d > 1 ? ` shares ${it.d} with 33; after the square, cell ${here}` : `, cell ${it.k}`);
  }
}
