// Prime Atlas · Conjecture C · the pictures of the proof
// Every light is computed from the argument in the paper. Nothing is drawn by hand.
import {CAPACITY, clamp, lerp, smooth} from '../world/engine.js';
import * as M from '../world/math.js';
import * as F from '../world/forms.js';
import {Scene, Seats, FOV, fit, bits} from '../world/scenes.js';

const {COUNT, pop, fmt} = M, {C, Cloud, Strokes} = F, TAU = Math.PI * 2, {sin, cos, tan, sqrt, min, max, floor, round, abs, hypot, atan2, log, log2, exp} = Math;
const mix = (a, b, t) => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t], minus = v => String(v).replace('-', '−'), line = name => 'conjecture-c ' + name;
const need = (ok, why) => { if (!ok) throw Error('Check failed: ' + why); };
const ease = (v, to, dt, now, rate) => { const d = to - v; return now || abs(d) < .003 ? to : v + d * (1 - exp(-dt * rate)); };
const between = (a, b, t) => Object.fromEntries(Object.keys(a).map(q => [q, q === 'dist' ? exp(lerp(log(a[q]), log(b[q]), t)) : lerp(a[q], b[q], t)]));          // two camera poses, blended
export const choose = (n, r) => { if (r < 0 || r > n) return 0; let v = 1; for (let i = 1; i <= r; i++) v = v * (n - r + i) / i; return round(v); };

// The camera that fills the free part of the screen with the given places. It finds the nearest distance from which all of them are visible, with equal margins on both sides.
// room: extra space for labels at the top, right, bottom and left, in pixels of a screen 1,700 pixels wide. Header, button, menu line and the note at the bottom are kept free as well.
// low: twice the height that stays free at the bottom of a tall screen. The button is in the right corner there, so a picture that is narrow at its foot can take less than 174.
const box = (w, lo, hi, d = w) => [-w, w].flatMap(x => [lo, hi].flatMap(y => [-d, d].map(z => [x, y, z])));
const inner = v => clamp(v.tall ? 1 + v.sy * innerWidth / v.asp / 57.6 : (v.ah - .84) / .04, 0, 1);                    // 1 once the visitor has stepped inside
const compose = (places, {yaw, pitch, fov = FOV, room = [0, 0, 0, 0], low = 174}, v) => {
  const W = innerWidth, H = W / v.asp, u = clamp(W / 1700, .6, 1.2), page = 1 - inner(v), head = 1 - (v.tall ? 86 : 280) / H, foot = 1 - (v.tall ? low : 124) / H, t = tan(fov / 2), wide = px => t * v.asp * (v.aw - 2 * px * u / W), high = (free, px) => t * (free - 2 * px * u / H);
  const R = wide(room[1]), L = wide(room[3]), T = high(lerp(v.ah, head, page), room[0]), B = high(lerp(min(v.ah, 1 - 136 / H), foot, page), room[2]), cy = cos(yaw), sy = sin(yaw), cp = cos(pitch), sp = sin(pitch);
  const X = [], Y = [], N = []; for (const [x, y, z] of places) { X.push(cy * x - sy * z); Y.push(cp * y - sp * (sy * x + cy * z)); N.push(sp * y + cp * (sy * x + cy * z)); }
  const reach = (Q, far, sign) => Q.reduce((m, q, i) => max(m, sign * q + far * N[i]), -1e9), a = reach(X, R, 1), b = -reach(X, L, -1), c = reach(Y, T, 1), d = -reach(Y, B, -1), dist = max((a - b) / (R + L), (c - d) / (T + B));
  const middle = (Q, lo, hi, far, near) => { for (let i = 0; i < 22; i++) { const m = (lo + hi) / 2; let p = -1e9, q = -1e9; for (let j = 0; j < Q.length; j++) { const e = (Q[j] - m) / (dist - N[j]); p = max(p, e / far); q = max(q, -e / near); } if (p > q) lo = m; else hi = m; } return (lo + hi) / 2; };
  const h = middle(X, a - R * dist, b + L * dist, R, L), e = middle(Y, c - T * dist, d + B * dist, T, B); return {yaw, pitch, roll: 0, dist, tx: h * cy - e * sp * sy, ty: e * cp, tz: -h * sy - e * sp * cy, fov};
};

// Labels that would touch an earlier one are left out, so the most important ones come first. A label that is out needs a little more room to come back.
// The visitor's number floats 12 pixels higher over its point than the other labels.
const airy = (scene, list, w = 54, h = 24) => {
  const {world} = scene, kept = [], out = scene.hidden ??= new Set();
  return list.filter(({key, at}) => { const p = world.project(...at); if (!p) return false; const y = p.y - (key === 'you' ? 12 : 0), f = out.has(key) ? 1.25 : 1, ok = !kept.some(q => abs(p.x - q.x) < w * f && abs(y - q.y) < h * f); if (ok) { out.delete(key); kept.push({x: p.x, y}); } else out.add(key); return ok; });
};

// ==== Linear forms. A rule is a list of whole weights, one for each bit.
export const BITS = 14;
const SUB = '₀₁₂₃₄₅₆₇₈₉', sub = n => [...String(n)].map(d => SUB[d]).join('');
export const form = (w, html = false) => { let out = ''; w.forEach((c, i) => { if (!c) return; const a = abs(c); out += (out ? c < 0 ? ' − ' : ' + ' : c < 0 ? '−' : '') + (a > 1 ? a : '') + (html ? `<i>x</i><sub>${i + 1}</sub>` : 'x' + sub(i + 1)); }); return out || '0'; };
// The value of a form at every corner of the k-cube. Bit i of the corner is the input with weight w[i].
export const values = (w, k) => { const s = new Int16Array(1 << k); for (let c = 1; c < s.length; c++) s[c] = s[c & c - 1] + w[31 - Math.clz32(c & -c)]; return s; };

// ==== Steps 1 and 3 use the same six tests on 14 bits. The binary digits of m, read from the left, are x₁ to x₁₄ at corner m.
const rule = o => Array.from({length: BITS}, (_, i) => o[i + 1] ?? 0);
export const TESTS = [{1: 1, 2: 1}, {1: -1, 3: 1, 4: 1}, {2: 1, 3: 1, 5: -1}, {2: 1, 6: 1}, {2: 1, 4: 1, 7: 1}, {1: 1, 2: -1, 3: 1, 8: -1}].map(rule);
const VALUE = TESTS.map(w => values([...w].reverse(), BITS)), FALLS = new Uint8Array(COUNT).fill(TESTS.length);      // the test that removes a corner, 6 for none
export const LEFT = [COUNT, ...TESTS.map(() => 0)];
for (let m = 0; m < COUNT; m++) { for (let i = 0; i < TESTS.length; i++) if (VALUE[i][m] !== 0 && VALUE[i][m] !== 1) { FALLS[m] = i; break; } for (let i = 0; i < FALLS[m]; i++) LEFT[i + 1]++; }
need(LEFT.join() === '16384,12288,9216,7168,5888,3968,2496', 'corners left after each test');
const STAY = Array.from(FALLS.keys()).filter(m => FALLS[m] === TESTS.length && m % 4 === 0);               // every fourth value of m is enough to see where the last lights stand
export const input = (m, i) => m >> BITS - i & 1;                                   // x_i at corner m
export const fate = m => ({test: FALLS[m], value: FALLS[m] < TESTS.length ? VALUE[FALLS[m]][m] : null});      // the test that removes corner m, and the value it gives

// ==== The amphitheater. It opens the page, and the last step returns to it.
const RIM = 1.42, HUB = .16, share = r => (r * r - HUB * HUB) / (RIM * RIM - HUB * HUB);          // the radii used by F.seats(), and the part of all seats inside a circle
const BRIM = [[0, -.34, 0], ...Array.from({length: 24}, (_, i) => [1.46 * sin(TAU * i / 24), .28, 1.46 * cos(TAU * i / 24)])];
// How many counts in (2^(k-d), 2^k] are sums of at most u powers of two.
export const sparse = (k, d, u) => { let s = 0; for (let j = 1; j <= u; j++) s += choose(k, j) - choose(k - d, j); return s; };
export class Arena extends Seats {
  build() {
    super.build(); const P = this.cloud.pos; this.size = new Float32Array(COUNT); this.level = new Float32Array(COUNT); this.tiers = new Uint8Array(COUNT); this.area = new Float32Array(COUNT); this.ones = new Uint8Array(COUNT);
    for (let n = 1; n <= COUNT; n++) { const m = n % COUNT, o = m * 4; this.size[m] = P[o + 3]; this.level[m] = log2(n); this.tiers[m] = M.dimension(n); this.area[m] = share(hypot(P[o], P[o + 2])); this.ones[m] = pop[n]; }
    this.fan = new Float32Array(72); for (let n = 33; n <= COUNT; n++) { const o = n % COUNT * 4; if (this.ones[n % COUNT] < 4) this.fan[this.ray(atan2(P[o], P[o + 2]))]++; }
    this.mode = this.want = 0; this.d = 0; this.powers = 3; this.clock = 1.2; this.walk = 14; this.lit = 0; this.dirty = true;
  }
  ray(a) { return ((round(a / TAU * 72) % 72) + 72) % 72; }
  // The direction in which the label of the disc meets the fewest gold lights, seen from the final place of the camera. The visitor's seat is in front.
  get calm() {
    if (this.calmFor === this.n) return this.free; this.calmFor = this.n; const [x, , z] = this.seat(), to = atan2(x, z) + .1, crowd = a => { let s = 0; for (let i = -4; i <= 4; i++) s += this.fan[(this.ray(a) + i + 72) % 72]; return s; };
    return this.free = [1.57, -1.57, 2.1, -2.1, 2.7, -2.7].map(a => [crowd(to + a), to + a]).reduce((a, b) => b[0] < a[0] ? b : a)[1];
  }
  number(n) { this.n = n; this.at(this.p, this.act?.variant); }
  at(p, variant = '') {
    this.p = p; this.want = variant === 'limit' ? 1 : 0; this.dirty = true;
    if (this.want) { if (this.scrub !== false) { const t = clamp((p - .05) / .87, 0, 1) * 8, i = floor(t); this.goal = this.d = i + smooth((t - i - .5) / .5); } }
    else { this.walk = lerp(14, M.dimension(this.n), smooth((p - .1) / .62)); this.lit = smooth((p - .04) / .1); }
  }
  // The disc is given away. d is a whole number except while the disc shrinks.
  shrink(d) { this.scrub = false; this.goal = d; this.dirty = true; }
  sums(u) { this.powers = u; this.dirty = true; }
  get whole() { return round(this.goal ?? 0); }
  frame(time, dt) { if (this.want) return false; this.clock += dt; this.dirty = true; return true; }
  step(dt, now) {
    let busy = false; if (this.mode !== this.want) { this.mode = ease(this.mode, this.want, dt, now, 5); this.dirty = busy = true; }
    if (this.want && this.goal !== undefined && this.d !== this.goal) { this.d = ease(this.d, this.goal, dt, now, 6); this.dirty = busy = true; }
    return busy;
  }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, H = this.home, e = this.mode, lim = 2 ** -this.d, soft = .05 * lim + .0004, wave = this.clock * 2.4 % 24 - 3;
    const tier = Array.from({length: 15}, (_, k) => exp(-((k - this.walk) ** 2) * 1.6) * this.lit), rest = 1 - .5 * this.lit;
    for (let m = 0; m < COUNT; m++) {
      const o = m * 4, big = this.size[m] > .01; let r = H[o], g = H[o + 1], b = H[o + 2], a = H[o + 3], s = this.size[m];
      // One ring of light runs outward through the dimensions, the tier you are walking to is lit.
      if (e < 1) { const w = this.level[m] - wave, near = tier[this.tiers[m]]; a *= (1 + (w > -1.6 && w < 1.6 ? exp(-w * w * 5) * (big ? .7 : 1.6) : 0)) * (rest + (1 - rest) * near + near * (big ? .7 : 2)); }
      if (e > 0) {
        const t = smooth((lim - this.area[m]) / soft + .5), few = this.ones[m] <= this.powers, A = lerp(few ? 122 : 5, 33, t), S = lerp(few ? .0172 : .0062, .0074, t), c = few && t < 1 ? mix(C.gold, C.sky, t) : big ? C.sky : null;
        if (c) { r = lerp(r, c[0] * 255, e); g = lerp(g, c[1] * 255, e); b = lerp(b, c[2] * 255, e); } a = lerp(min(255, a), A, e); s = lerp(s, S, e);
      }
      P[o + 3] = s; K[o] = r; K[o + 1] = g; K[o + 2] = b; K[o + 3] = min(255, a);
    }
    this.send(); if (e > 0 && this.ringed !== this.d) { this.ringed = this.d; this.world.setLines(line('ring'), this.ring()); }
  }
  // The surface of the bowl over a circle of radius r.
  bowl(r) { return .62 * (r / RIM) ** 2.1 - .34 + .012 * clamp(14 + log2(max(1e-5, share(r))), 0, 14.6); }
  edge() { return sqrt(HUB * HUB + (RIM * RIM - HUB * HUB) * 2 ** -this.d); }
  ring() { const r = this.edge() + .006, y = this.bowl(r) + .004; return new Strokes().path(Array.from({length: 160}, (_, i) => [r * sin(TAU * i / 160), y, r * cos(TAU * i / 160)]), C.teal, .9, 1.4, true).data; }
  // The walk ends behind the visitor's seat, close to the surface and never below it.
  stand(v) {
    const [x, y, z] = this.seat(), key = this.n + '/' + v.tall; if (this.end?.key === key) return this.end; const yaw = atan2(x, z) + .16, dist = v.tall ? .92 : .8, tx = x * .94, ty = y + .05, tz = z * .94; let pitch = .16;
    while (pitch < 1.1 && ty + dist * sin(pitch) < this.bowl(hypot(tx + dist * cos(pitch) * sin(yaw), tz + dist * cos(pitch) * cos(yaw))) + .1) pitch += .01; return this.end = {key, yaw, pitch, dist, tx, ty, tz, fov: .86};
  }
  pose(p, v, variant) {
    const [x, , z] = this.seat(), th = atan2(x, z);
    if (variant === 'limit') { const e = smooth(p * 1.05); this.yaw0 = th + lerp(.9, .1, e); return compose(BRIM, {yaw: this.yaw0, pitch: lerp(.56, 1.26, e)}, v); }
    const {yaw, pitch, dist, tx, ty, tz, fov} = this.stand(v); return between({yaw: th + .8, pitch: .92, dist: fit(1.5, 1.24, v), tx: 0, ty: -.03, tz: 0, fov: FOV}, {yaw, pitch, dist, tx, ty, tz, fov}, smooth((p - .04) / .9));
  }
  look(p, v, variant) { const l = variant === 'limit'; return {lines: l ? [{name: line('ring'), alpha: smooth(this.d * 4)}] : [], blur: 2.6, fog: l ? .28 : lerp(.28, .5, p), glow: .2, gain: 1.35, scale: 1.1, mark: this.n, markGrow: 3.6, shadeText: l ? .8 : lerp(.7, 1.1, p)}; }
  tags(p, variant) {
    if (variant !== 'limit') { const out = super.tags(p), k = round(this.walk), me = out.find(t => t.key === 'you'), [a, b, c] = me.at; me.at = [a, b + .035 * smooth(p), c]; if (this.lit > .6 && p < .78) { const [x, y, z] = this.seat(k ? 2 ** k : 1); out.push({key: 'tier', cls: 'plate', html: `<i>k</i> = ${k}`, at: [x, y + .05, z]}); } return out; }
    const d = this.whole, m = this.n % COUNT, out = [{key: 'you', cls: this.area[m] > 2 ** -d ? 'you under' : 'you', text: fmt(this.n), at: this.seat()}]; if (d && this.mode > .9) { const r = this.edge() + .035, a = this.calm, s = sin(a - this.yaw0); out.push({key: 'disc', cls: `teal ring ${s > .35 ? 'side' : s < -.35 ? 'left' : 'over'}`, html: `2<sup>${BITS - d}</sup>`, at: [r * sin(a), this.bowl(r), r * cos(a)]}); } return out;
  }
  tell(i, variant) {
    if (variant !== 'limit') return super.tell(i); if (i < 0) return ''; const n = i || COUNT, s = this.ones[i];
    return n <= COUNT / 2 ** this.whole ? `${fmt(n)} · inside the disc` : `${fmt(n)} is a sum of ${s === 1 ? 'one power' : `${s} powers`} of two`;
  }
}

// ==== One plane through one corner of an ordinary cube. The plane z = px + qy, with p and q in steps of 1/20.
export const UNIT = 20;
const EDGES = [[0, 0], [1, 0], [0, 1], [1, 1]], place = (x, y, z) => [x - .5, z - .5, .5 - y], STOPS = [[40, 40], [40, 20], [20, 20], [20, 0]];
export const onPlane = (P, Q) => { const out = []; for (const x of [0, 1]) for (const y of [0, 1]) { const h = x * P + y * Q; if (h === 0 || h === UNIT) out.push([x, y, h / UNIT]); } return out; };
// The x between 0 and 1 with 0 ≤ px + qy ≤ 1, for one y.
const span = (y, p, q) => { const c = q * y; if (abs(p) < 1e-6) return c < -1e-6 || c > 1 + 1e-6 ? [0, 0] : [0, 1]; const l = -c / p, r = (1 - c) / p, a = max(0, min(l, r)), b = min(1, max(l, r)); return b > a ? [a, b] : [0, 0]; };
export class Plane extends Scene {
  // 128 × 128 lights over the floor of the cube, each lifted to its height on the plane. Twelve more mark the vertices and the upright edges.
  build() {
    this.count = COUNT + 12; this.adopt(new Cloud()); this.P = this.Q = 40; this.tilt = [2, 2]; this.on = new Float32Array(8); const L = new Strokes();
    for (const a of [0, 1]) for (const b of [0, 1]) { L.seg(place(0, a, b), place(1, a, b), C.sky, .42, 1.1); L.seg(place(a, 0, b), place(a, 1, b), C.sky, .42, 1.1); L.seg(place(a, b, 0), place(a, b, 1), C.aqua, .85, 1.6); }
    this.world.setLines(line('cube'), L.data); this.dirty = true;
  }
  get hits() { return onPlane(this.P, this.Q); }
  set(P, Q) { this.scrub = false; this.P = P; this.Q = Q; this.dirty = true; }
  at(p) {
    this.p = p; if (this.scrub === false) return; const t = clamp((p - .1) / .78, 0, 1) * 3, i = min(2, floor(t)), e = smooth((t - i - .35) / .5), [a, b] = STOPS[i], [c, d] = STOPS[i + 1];
    this.P = round(lerp(a, c, e)); this.Q = round(lerp(b, d, e)); this.exact = [lerp(a, c, e) / UNIT, lerp(b, d, e) / UNIT];
  }
  step(dt, now) {
    let busy = false; const T = this.tilt, to = this.scrub !== false && this.exact ? this.exact : [this.P / UNIT, this.Q / UNIT];
    for (const i of [0, 1]) if (T[i] !== to[i]) { T[i] = ease(T[i], to[i], dt, now, 13); this.dirty = busy = true; }
    const hit = new Set(this.hits.map(([x, y, z]) => x * 4 + y * 2 + z)); for (let i = 0; i < 8; i++) { const w = hit.has(i) ? 1 : 0; if (this.on[i] !== w) { this.on[i] = ease(this.on[i], w, dt, now, 14); this.dirty = busy = true; } }
    return busy;
  }
  flush() {
    if (!this.dirty) return; this.dirty = false; const [p, q] = this.tilt, {cloud} = this, {pos: P, col: K} = cloud, steep = sqrt(1 + p * p + q * q), glow = lerp(.4, .85, smooth((steep - 1.4) / 1.6)) * 63.75, [r, g, b] = C.teal.map(v => v * 255);
    // A light that leaves the cube goes out. It would lie outside the picture.
    for (let j = 0, o = 0; j < 128; j++) { const y = (j + .5) / 128; for (let i = 0; i < 128; i++, o += 4) { const x = (i + .5) / 128, z = p * x + q * y, w = clamp(min(z, 1 - z) * 130 + .5, 0, 1); P[o] = x - .5; P[o + 1] = clamp(z, -.05, 1.05) - .5; P[o + 2] = .5 - y; P[o + 3] = w ? .0086 : 0; K[o] = r; K[o + 1] = g; K[o + 2] = b; K[o + 3] = w * glow; } }
    for (let c = 0; c < 8; c++) { const e = this.on[c]; cloud.put(COUNT + c, ...place(c >> 2, c >> 1 & 1, c & 1), lerp(.026, .09, e), mix(C.sky, C.gold, e), lerp(.5, 1.15, e)); }
    EDGES.forEach(([x, y], c) => { const h = p * x + q * y; cloud.put(COUNT + 8 + c, ...place(x, y, h), h > .004 && h < .996 ? .04 : 0, C.teal, 1.1); });
    this.send(3, 65);
    // The outline, and the lines x = 1/8, 2/8, … and y = 1/8, 2/8, … of the floor lifted onto the plane.
    const L = new Strokes(), at = (x, y) => place(x, y, p * x + q * y), O = this.outline(p, q); if (O.length > 1) L.path(O.map(([x, y]) => at(x, y)), C.teal, .95, 2.2, true);
    for (let i = 1; i < 8; i++) { const t = i / 8, [a, b] = span(t, p, q), [c, d] = span(t, q, p); if (b > a) L.seg(at(a, t), at(b, t), C.aqua, .38, 1); if (d > c) L.seg(at(t, c), at(t, d), C.aqua, .38, 1); } this.world.setLines(line('cut'), L.data);
  }
  outline(p, q) { let S = [[0, 0], [1, 0], [1, 1], [0, 1]]; for (const f of [([x, y]) => p * x + q * y + 1e-7, ([x, y]) => 1 + 1e-7 - p * x - q * y]) { const out = []; S.forEach((a, i) => { const b = S[(i + 1) % S.length], u = f(a), w = f(b); if (u >= 0) out.push(a); if (u * w < 0) { const t = u / (u - w); out.push([lerp(a[0], b[0], t), lerp(a[1], b[1], t)]); } }); S = out; } return S; }
  // The three places where a visitor can pull the plane: at every upright edge except the one over the origin.
  grips() { return [[1, 0], [0, 1], [1, 1]].map(([x, y]) => place(x, y, clamp((x * this.P + y * this.Q) / UNIT, 0, 1))); }
  tags() { return EDGES.map(([x, y]) => { const h = x * this.P + y * this.Q, on = h === 0 || h === UNIT; return {key: 'h' + x + y, cls: `digit ${on ? 'gold ' : ''}${h <= 0 ? 'under' : h >= UNIT ? 'over' : y > x ? 'before' : 'next'}`, text: h % UNIT ? minus((h / UNIT).toFixed(2)) : minus(h / UNIT), at: place(x, y, clamp(h / UNIT, 0, 1) + (on ? h ? .05 : -.05 : 0))}; }); }
  tell(i) { if (i < 0) return ''; if (i < COUNT || i >= COUNT + 8) return 'A point of the plane inside the cube'; const c = i - COUNT, x = c >> 2, y = c >> 1 & 1, z = c & 1; return `(${x}, ${y}, ${z}) · ${x * this.P + y * this.Q === z * UNIT ? 'on the plane' : 'not on the plane'}`; }
  pose(p, v) { return compose(box(.5, -.5, .5), {yaw: lerp(-.5, -.95, smooth(p)), pitch: lerp(.3, .24, p), room: [78, 62, 84, 62], low: 96}, v); }
  look() { return {lines: [{name: line('cube'), alpha: 1}, {name: line('cut'), alpha: 1}], blur: 1.4, fog: .3, glow: .2, mark: -1}; }
}

// ==== The workbench. All corners of the k-cube, one ball for each. Every rule removes the corners where its value is not 0 or 1.
// One more bit splits every ball in two. With 14 bits all 16,384 lights are in use.
const NEST = [.5, .215, .094, .042, .019], wide = k => k > 13 ? .0112 : max(.0112, .45 * NEST[floor((k - 1) / 3)] * (k < 4 ? .76 : k % 3 === 1 ? 1.12 : .97));
const corner = (c, k) => { const s = [0, 0, 0]; for (let i = 0; i < k; i++) s[i % 3] += (c >> i & 1 ? 1 : -1) * NEST[floor(i / 3)]; return [s[0], s[2], -s[1]]; }, digits = (c, k) => Array.from({length: k}, (_, i) => c >> i & 1).join('');
export class Bench extends Scene {
  build() { this.k = 3; this.rules = []; this.adopt(new Cloud()); this.stay = new Float32Array(COUNT).fill(1); this.out = new Uint8Array(COUNT); this.mix = 1; this.found = new Map(); this.from = new Float32Array(COUNT * 4); this.to = new Float32Array(COUNT * 4); this.lay(); this.from.set(this.to); this.judge(); }
  // For every light the place of its corner and the size of its ball. Lights that are not needed wait inside the ball they will split from.
  lay() { const {k, to} = this, mask = (1 << k) - 1; this.core = Array.from({length: mask + 1}, (_, c) => corner(c, k)); for (let m = 0; m < COUNT; m++) { to.set(this.core[m & mask], m * 4); to[m * 4 + 3] = m <= mask ? wide(k) : 0; } }
  // Which rule removes a corner first, and how many corners stay.
  judge() {
    const all = 1 << this.k; this.out.fill(0, 0, all); let left = all; this.table = this.rules.map(w => values(w, this.k));
    for (let c = 0; c < all; c++) for (let i = 0; i < this.table.length; i++) { const v = this.table[i][c]; if (v !== 0 && v !== 1) { this.out[c] = i + 1; left--; break; } }
    this.left = left; if (!this.found.has(this.k)) this.found.set(this.k, new Set()); this.found.get(this.k).add(left); this.wires = this.dirty = true; this.key = `${this.k}/${this.rules.map(w => w.join()).join(';')}`; return left;
  }
  size(k) { if (k === this.k) return; const e = smooth(this.mix); for (let i = 0; i < COUNT * 4; i++) this.from[i] = lerp(this.from[i], this.to[i], e); this.k = k; this.lay(); this.mix = 0; }
  use(k, rules) { this.size(k); this.rules = rules.map(w => Array.from({length: BITS}, (_, i) => i < k ? w[i] ?? 0 : 0)); return this.judge(); }
  // Until you touch a control, scrolling plays three rules one after another: 8, 6, 5 and 4 corners.
  at(p) { this.p = p; if (this.scrub === false || this.held) return; const n = p < .16 ? 0 : p < .42 ? 1 : p < .7 ? 2 : 3, demo = [[1, 1], [1, 0, 1], [0, 1, 1]].slice(0, n).map(w => Array.from({length: BITS}, (_, i) => w[i] ?? 0)), key = `3/${demo.map(w => w.join()).join(';')}`; if (key !== this.key) this.use(3, demo); }
  step(dt, now) {
    let busy = false; if (this.mix < 1) { this.mix = now ? 1 : min(1, this.mix + dt / .9); this.dirty = this.wires = busy = true; }
    const mask = (1 << this.k) - 1, q = now ? 1 : 1 - exp(-dt * 8), S = this.stay; for (let m = 0; m < COUNT; m++) { const d = (this.out[m & mask] ? 0 : 1) - S[m]; if (d) { if (abs(d) < .004) S[m] += d; else { S[m] += d * q; busy = true; } this.dirty = true; } }
    return busy;
  }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, {from: A, to: B, stay: S, k} = this, e = smooth(this.mix), mask = (1 << k) - 1, lit = lerp(.8, 1.05, smooth((k - 3) / 5)), small = lerp(.36, .5, smooth((k - 6) / 6)), {dim, sky, gold, orange} = C, rest = mix(dim, sky, .35);
    for (let m = 0; m < COUNT; m++) {
      const o = m * 4, s = S[m], flash = s > .02 && s < .98 && this.out[m & mask] ? 4 * s * (1 - s) : 0; for (let a = 0; a < 3; a++) { P[o + a] = A[o + a] + (B[o + a] - A[o + a]) * e; K[o + a] = lerp(lerp(rest[a], gold[a], s), orange[a], flash) * 255; }
      P[o + 3] = (A[o + 3] + (B[o + 3] - A[o + 3]) * e) * lerp(small, 1, s); K[o + 3] = lerp(.34, lit, s) * 63.75 + flash * 50;
    }
    this.send(); if (this.wires) { this.wires = false; this.world.setLines(line('wires'), this.wire(e)); }
  }
  // Edges of the cube. Gold where both ends stay.
  wire(e) {
    const {k, out, from: A, to: B} = this, L = new Strokes(), at = c => { const i = c * 4; return [lerp(A[i], B[i], e), lerp(A[i + 1], B[i + 1], e), lerp(A[i + 2], B[i + 2], e)]; }, all = 1 << k; if (k > 6 && this.left > 260) return L.data;
    for (let c = 0; c < all; c++) for (let j = 0; j < k; j++) if (!(c >> j & 1)) { const d = c | 1 << j; if (!out[c] && !out[d]) L.seg(at(c), at(d), C.gold, k < 5 ? .75 : .5, k < 5 ? 1.8 : 1.1); else if (k < 7) L.seg(at(c), at(d), C.sky, k < 5 ? .32 : .11, 1); }
    return L.data;
  }
  tags() { if (this.k > 3 || this.mix < 1) return []; const r = wide(this.k) / 2; return this.core.map(([x, y, z], c) => ({key: 'c' + c, cls: 'name' + (this.out[c] ? '' : ' gold'), text: digits(c, this.k), at: [x, y + (y > 0 ? 1 : -1) * ((this.out[c] ? r * .4 : r) * 1.1 + .055), z]})); }
  tell(i) { if (i < 0) return ''; const c = i & (1 << this.k) - 1, r = this.out[c]; return `${digits(c, this.k)} · ${r ? `rule ${r} gives ${minus(this.table[r - 1][c])}, removed` : 'stays'}`; }
  pose(p, v) { const w = NEST.reduce((s, n, i) => s + (this.k > i * 3 ? n : 0), 0) + wide(this.k) / 2, few = this.k < 4; return compose(box(w, -w, w), {yaw: lerp(v.tall ? .48 : .6, .42, p), pitch: lerp(.3, .24, p), room: few ? [34, 10, 40, 10] : [0, 0, 0, 0], low: few ? 158 : 174}, v); }
  look() { return {lines: [{name: line('wires'), alpha: 1}], blur: 1.6, fog: .34, glow: .18, mark: -1}; }
}

// ==== Step 1. All 16,384 corners of the 14-cube on one floor. A test lifts every corner to its value, and only the floors 0 and 1 are safe.
// Blue has not been tested, teal has passed so far, orange fails, gold has passed all six tests.
const COLUMNS = [1, 3, 9, 5, 11, 7, 13], LINES = [2, 4, 10, 6, 12, 8, 14], SPACE = [6, 3.5, 1.4, .6, 0, 0, 0], CELL = .0152, MIDDLE = (127 + SPACE.reduce((a, b) => a + b)) / 2, STORY = .34, SEA = -.86;
const spread = (m, order) => { let v = -MIDDLE; order.forEach((i, t) => { if (input(m, i)) v += 2 ** (6 - t) + SPACE[t]; }); return v * CELL; };
export class Tests extends Scene {
  build() { this.adopt(new Cloud()); this.X = Float32Array.from({length: COUNT}, (_, m) => spread(m, COLUMNS)); this.Z = Float32Array.from({length: COUNT}, (_, m) => -spread(m, LINES)); this.half = MIDDLE * CELL; this.dirty = true; }
  number(n) { this.n = n; this.dirty = true; }
  at(p) { this.p = p; this.dirty = true; }
  // The test that is running and how far it is: lift, look, fall.
  get turn() { const t = clamp((this.p - .03) / .85, 0, 1) * TESTS.length, i = min(TESTS.length - 1, floor(t)), u = t - i; return {i, u, up: smooth(u / .3), burn: smooth((u - .3) / .12), drop: smooth((u - .66) / .34)}; }
  get left() { const {i, u} = this.turn; return LEFT[i + (u > .66 ? 1 : 0)]; }
  // The values the running test takes.
  get range() { const w = TESTS[this.turn.i]; return [w.reduce((a, v) => a + min(0, v), 0), w.reduce((a, v) => a + max(0, v), 0)]; }
  y(i, m) { return i < 0 ? 0 : (VALUE[i][m] - .5) * STORY; }
  spot(m) { const {i, up, drop} = this.turn, f = FALLS[m], y = lerp(this.y(i - 1, m), this.y(i, m), up); return [this.X[m], f < i ? SEA : f === i ? lerp(y, SEA, drop) : y, this.Z[m]]; }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, {i, u, up, burn, drop} = this.turn, now = VALUE[i], was = i ? VALUE[i - 1] : null, done = smooth((this.p - .88) / .08), age = (i + u) / TESTS.length;
    const calm = i ? C.teal : mix(C.sky, C.teal, burn), last = mix(calm, C.gold, done), glow = lerp(.5, .95, age), size = lerp(.0088, .0118, age), {deep, orange} = C, tint = (o, c, g) => { K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = g * 63.75; };
    const falling = mix(mix(i ? C.teal : C.sky, orange, burn), deep, drop), gf = lerp(lerp(glow, 1.2, burn), .3, drop), sf = lerp(size, .0062, drop);
    for (let m = 0; m < COUNT; m++) {
      const o = m * 4, f = FALLS[m]; P[o] = this.X[m]; P[o + 2] = this.Z[m]; if (f < i) { P[o + 1] = SEA; P[o + 3] = .0062; tint(o, deep, .3); continue; }
      const y = lerp(was ? (was[m] - .5) * STORY : 0, (now[m] - .5) * STORY, up); if (f === i) { P[o + 1] = lerp(y, SEA, drop); P[o + 3] = sf; tint(o, falling, gf); continue; }
      P[o + 1] = y; P[o + 3] = size * (1 + .25 * done); tint(o, f === TESTS.length ? last : calm, glow * (1 + .25 * done));
    }
    this.send(); if (this.framed !== i) { this.framed = i; const L = new Strokes(), w = this.half + .03, [lo, hi] = this.range; for (let v = lo; v <= hi; v++) if (v < 0 || v > 1) { const y = (v - .5) * STORY; L.path([[-w, y, -w], [w, y, -w], [w, y, w], [-w, y, w]], C.orange, .5, 1.1, true); } this.world.setLines(line('levels'), L.data); }
  }
  // A corner that has fallen can end up behind the lights that stay. Its label would seem to belong to them.
  get covered() {
    const m = this.n % COUNT, {world} = this; if (FALLS[m] === TESTS.length || this.p < .8) return false; const q = world.project(...this.spot(m)); if (!q) return true;
    return STAY.some(c => { const g = world.project(...this.spot(c)); return g && abs(g.x - q.x) < 36 && g.y < q.y + 5 && g.y > q.y - 44; });
  }
  tags(p) {
    const {u} = this.turn, [lo, hi] = this.range, out = this.covered ? [] : [{key: 'you', cls: 'you', text: fmt(this.n), at: this.spot(this.n % COUNT)}], h = this.half + .05;
    for (let v = lo; v <= hi; v++) { const ok = v === 0 || v === 1; if (ok || p > .04 && u > .15 && u < .9) out.push({key: 'v' + v, cls: ok ? 'floor' : 'floor out', text: minus(v), at: [h, (v - .5) * STORY, h]}); }
    return out;
  }
  tell(m) { if (m < 0) return ''; const {i, u} = this.turn, f = FALLS[m], v = j => minus(VALUE[j][m]); return `${bits(m)} · ${f < i || f === i && u > .66 ? `test ${f + 1} gives ${v(f)}, removed` : `test ${i + 1} gives ${v(i)}`}`; }
  pose(p, v) { const e = smooth(p), w = this.half + .04; return compose([...box(w, SEA, STORY * .5), [-w, STORY * 1.5, -w], [w, STORY * 1.5, -w]], {yaw: lerp(-.62, -.34, e), pitch: lerp(.5, .42, e), room: [0, 58, 0, 0]}, v); }
  look() { const w = this.half + .03, glass = y => ({o: [0, y, 0], u: [w, 0, 0], v: [0, 0, w], color: C.sky, alpha: .15 * smooth(this.p * 14)}); return {planes: [glass(-.5 * STORY), glass(.5 * STORY)], lines: [{name: line('levels'), alpha: smooth(min(this.turn.up, 1 - this.turn.drop))}], blur: 2, glow: .19, gain: 1.05, mark: this.n % COUNT, markGrow: 3.4}; }
}

// ==== Step 2. A test with r numbers, seen in the (r + 1)-cube of inputs and answers. Floor j holds the corners with j ones.
// Signs are flipped as in the paper, so all weights are positive. Gold are the inputs together with their right answer.
const TALL = 2.06, FAT = 1.3, direction = (i, N) => { const a = Math.PI * i / N + (i % 2 ? Math.PI : 0); return [cos(a), sin(a)]; }, breadth = (N, j) => FAT * sqrt(choose(N, j) / 2 ** N * 8 / 3), pearl = N => clamp(FAT * sqrt(8 / 3 / 2 ** N) * .5, .0115, .17);
export class Spindle extends Scene {
  build() { this.adopt(new Cloud()); this.maps = new Map(); this.rims = new Map(); this.golds = new Map(); this.uneven = false; this.size = 3; this.seed = 7; this.run = 1; this.turns = 0; this.shuffle(); for (let N = 3; N <= 14; N++) this.map(N); this.dirty = true; }
  // Where the corners of the N-cube stand. Floors are discs with an area in proportion to their number of corners.
  map(N) {
    if (this.maps.has(N)) return this.maps.get(N); const all = 1 << N, core = new Float32Array(all * 3), rows = Array.from({length: N + 1}, () => []), D = Array.from({length: N}, (_, i) => direction(i, N));
    for (let c = 0; c < all; c++) { const j = pop[c]; let x = 0, z = 0; for (let i = 0; i < N; i++) { const w = (c >> i & 1) - j / N; x += w * D[i][0]; z += w * D[i][1]; } rows[j].push({c, r: hypot(x, z), a: atan2(z, x)}); }
    this.rims.set(N, []); rows.forEach((row, j) => {
      const m = row.length, R = breadth(N, j), rings = m < 2 ? 0 : m < 16 ? 1 : round(sqrt(m / 3.4)); row.sort((p, q) => p.r - q.r || p.a - q.a); let i = 0;
      for (let q = 0; q < max(1, rings); q++) {
        const end = rings ? round(m * ((q + 1) / rings) ** 2) : m, part = row.slice(i, end).sort((p, q) => p.a - q.a), n = part.length, rad = rings ? R * sqrt((q * q + (q + 1) ** 2) / 2) / rings : 0; this.rims.get(N)[j] = rad; let x = 0, z = 0; part.forEach((e, t) => { x += cos(e.a - TAU * t / n); z += sin(e.a - TAU * t / n); });
        const turn = atan2(z, x); part.forEach((e, t) => { const a = turn + TAU * t / n; core[e.c * 3] = rad * cos(a); core[e.c * 3 + 1] = (j / N - .5) * TALL; core[e.c * 3 + 2] = rad * sin(a); }); i = end;
      }
    }); this.maps.set(N, core); return core;
  }
  // Weights of the test after flipping. The last one belongs to the answer and is always 1.
  weights(N) { return Array.from({length: N}, (_, i) => i === N - 1 || !this.uneven ? 1 : 1 + i % 3); }
  gold(N) {
    const key = N + (this.uneven ? 'u' : 'e'); if (this.golds.has(key)) return this.golds.get(key); const s = values(this.weights(N), N), tally = new Map(), floors = Array(N + 1).fill(0), on = new Uint8Array(1 << N); for (const v of s) tally.set(v, (tally.get(v) ?? 0) + 1);
    let goal = 1; for (const [v, n] of tally) if (v > 0 && (n > (tally.get(goal) ?? 0) || n === tally.get(goal) && v < goal)) goal = v; let pass = 0, chance = 0; for (let c = 0; c < s.length; c++) if (s[c] === goal) { on[c] = 1; pass++; floors[pop[c]]++; } floors.forEach((n, j) => chance += n / choose(N, j));
    const out = {on, pass, floors, chance, goal, inputs: 1 << N - 1}; this.golds.set(key, out); return out;
  }
  get N() { return round(this.size); }
  get facts() { const g = this.gold(this.N); return {r: this.N - 1, ...g, best: choose(this.N, floor(this.N / 2)), met: this.path().filter(c => g.on[c]).length}; }
  shuffle() { const o = Array.from({length: BITS}, (_, i) => i); for (let i = BITS - 1; i > 0; i--) { this.seed = Math.imul(this.seed, 1103515245) + 12345 >>> 0; const j = (this.seed >>> 8) % (i + 1); [o[i], o[j]] = [o[j], o[i]]; } this.order = o; this.turns++; }
  path() { let c = 0; return [0, ...this.order.filter(i => i < this.N).map(i => c |= 1 << i)]; }
  climb() { this.shuffle(); this.run = this.rest = 0; this.started = this.dirty = true; }
  choose(uneven) { this.uneven = uneven; this.dirty = true; }
  long(r) { this.scrub = false; this.goal = r + 1; this.dirty = true; }
  at(p) { this.p = p; if (this.scrub === false) return; const t = clamp((p - .1) / .72, 0, 1) * 11, i = floor(t); this.goal = this.size = 3 + min(11, i + smooth((t - i - .35) / .65)); this.dirty = true; }
  step(dt, now) { let busy = false; if (this.goal !== undefined && this.size !== this.goal) { this.size = ease(this.size, this.goal, dt, now, 6); this.dirty = busy = true; } if (this.started) { this.run = now ? 1 : min(1, this.run + dt / 2.2); if (this.run >= 1) this.started = false; this.dirty = busy = true; } return busy; }
  frame(time, dt) { if (!this.started) { this.rest = (this.rest ?? 0) + dt; if (this.rest > 2.6) this.climb(); } return true; }                    // one climb after another
  // One ball for each corner. While the cube gains a bit, every ball splits in two.
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, lo = floor(this.size), f = this.size - lo, hi = min(14, lo + 1), A = this.map(lo), B = this.map(hi), a = (1 << lo) - 1, b = (1 << hi) - 1, G = this.gold(lo).on, H = this.gold(hi).on, s0 = pearl(lo), s1 = pearl(hi), {blue, sky, gold, aqua} = C, calm = mix(blue, sky, .25), big = 1 - smooth((this.size - 8) / 5), dark = lerp(.24, .5, big), bright = lerp(.96, .8, big);
    for (let m = 0; m < COUNT; m++) { const o = m * 4, i = (m & a) * 3, j = (m & b) * 3, g = lerp(G[m & a], H[m & b], f); for (let q = 0; q < 3; q++) { P[o + q] = A[i + q] + (B[j + q] - A[i + q]) * f; K[o + q] = lerp(calm[q], gold[q], g) * 255; } P[o + 3] = m <= a ? lerp(s0, s1, f) * lerp(.8, 1.06, g) : m <= b && f ? s1 * sqrt(f) * lerp(.8, 1.06, g) : 0; K[o + 3] = lerp(dark, bright, g) * 63.75; }
    // One climb: from no ones to all ones, one bit at a time.
    const L = new Strokes(), way = this.path(), n = way.length - 1, on = this.gold(this.N).on, spot = c => [0, 1, 2].map(q => lerp(A[(c & a) * 3 + q], B[(c & b) * 3 + q], f)); for (let j = 0; j < n; j++) L.seg(spot(way[j]), spot(way[j + 1]), C.teal, .95, 2.4, j / n); this.world.setLines(line('climb'), L.data);
    way.forEach((c, j) => { if (this.run * n < j - .02) return; const o = c * 4, hit = on[c], q = hit ? gold : aqua; P[o + 3] = max(P[o + 3], hit ? .036 : .016) * (hit ? 1.12 : 1); K[o] = q[0] * 255; K[o + 1] = q[1] * 255; K[o + 2] = q[2] * 255; K[o + 3] = hit ? min(235, K[o + 3] * 2) : lerp(120, 60, big); });
    if (this.size < 6.4) { const T = new Strokes(), k = this.N; for (let c = 0; c < 1 << k; c++) for (let j = 0; j < k; j++) if (!(c >> j & 1)) T.seg(spot(c), spot(c | 1 << j), C.sky, k < 5 ? .34 : .22, 1); this.world.setLines(line('tip'), T.data); }
    this.send();
  }
  // The number of gold lights stands at the edge of their floor.
  tags() { const N = this.N, {pass, floors} = this.gold(N); if (this.uneven || abs(this.size - N) > .02) return []; const j = floors.indexOf(max(...floors)), a = this.yaw0 ?? 0, r = this.rims.get(N)[j] + pearl(N) / 2 + .05; return [{key: 'gold', cls: 'gold sum left', text: fmt(pass), at: [-r * cos(a), (j / N - .5) * TALL, r * sin(a)]}]; }
  tell(m) { if (m < 0) return ''; const N = this.N, c = m & (1 << N) - 1; return `${pop[c]} of ${N} ones · ${this.gold(N).on[c] ? 'right answer' : 'wrong answer'}`; }
  pose(p, v) { this.yaw0 = lerp(.42, .1, smooth(p)); return {yaw: this.yaw0, pitch: lerp(.16, .3, smooth(p)), dist: fit(1.36, 1.2, v), ty: 0, fov: FOV}; }
  look() { return {lines: [{name: line('climb'), alpha: 1, draw: this.run, step: 1 / this.N}, {name: line('tip'), alpha: clamp((6.4 - this.size) * 1.6, 0, 1)}], blur: 2.2, fog: .3, glow: .2, mark: -1}; }
}

// ==== Step 3. Four bits are fixed, so the 14-cube falls apart into 16 branches with 1,024 corners each.
// The other tests see at most one free bit. They keep a branch, halve it or empty it. In the end the branches line up as a sum.
const PARTS = [[.03, .17], [.2, .33], [.36, .45], [.47, .56], [.58, .67], [.69, .77], [.8, .96]], BLOCK = .4, SIDE = .66, LONG = .74, GROUND = -.42, OPEN = [5, 6, 7, 8, 9, 10, 11, 12, 13, 14];
export class Branches extends Scene {
  build() {
    this.adopt(new Cloud()); const free = this.free = [], tests = [[], [0, 1], [2], [3], [4], [5], []];
    // free[s][b] lists the inputs that are still free in branch b after stage s, or null when the branch is empty.
    for (let s = 0; s < PARTS.length; s++) { const last = s ? free[s - 1] : Array.from({length: 16}, () => OPEN); free.push(last.map((list, b) => {
      if (!list) return null; let out = [...list]; for (const t of tests[s]) { const w = TESTS[t]; let base = 0; for (let i = 1; i <= 4; i++) base += w[i - 1] * (b >> 4 - i & 1); const h = w.findIndex((v, i) => i > 3 && v); if (h < 0) { if (base !== 0 && base !== 1) return null; continue; } const ok = [base, base + w[h]].map(v => v === 0 || v === 1); if (!ok[0] && !ok[1]) return null; if (!ok[0] || !ok[1]) out = out.filter(i => i !== h + 1); } return out; })); }
    this.sizes = free.map(f => f.map(l => l ? 2 ** l.length : 0)); need(this.sizes.at(-1).reduce((a, b) => a + b) === LEFT.at(-1) && this.sizes[2].reduce((a, b) => a + b) === LEFT[3], 'branches');
    this.alive = [0, 2, 3, 4, 5, 6, 6].map(done => Uint8Array.from({length: COUNT}, (_, m) => FALLS[m] >= done ? 1 : 0));
    // The sum: the seven branches that are left, from large to small in two rows. Each has a place [x, z, y], y is the height of its lower side.
    const end = this.sizes.at(-1), order = end.map((n, b) => b).filter(b => end[b]).sort((a, b) => end[b] - end[a] || a - b), GAP = .3; let at = 0, y = .36; this.row = []; need(order.length === 7, 'seven branches');
    for (const n of [3, 4]) { const line = order.slice(at, at += n), A = line.map(b => this.side(end[b], LONG)); let x = -(A.reduce((p, q) => p + q) + GAP * (n - 1)) / 2; y -= A[0]; line.forEach((b, j) => { this.row[b] = [x + A[j] / 2, 0, y]; x += A[j] + GAP; }); y -= .39; }
    this.shelf = order.flatMap(b => { const a = this.side(end[b], LONG) / 2 + .02, [x, z, y] = this.row[b]; return box(a, y, y + 2 * a).map(([i, h, k]) => [x + i, h, z + k]); });
    this.plan = gap => b => [((b >> 3 & 1) * 2 + (b >> 1 & 1) - 1.5) * gap, -((b >> 2 & 1) * 2 + (b & 1) - 1.5) * gap];          // x₁ and x₃ choose the column, x₂ and x₄ the line
    this.pos = [this.layout(Array(16).fill(OPEN), BLOCK, this.plan(BLOCK))]; for (let s = 0; s < PARTS.length; s++) this.pos.push(s < PARTS.length - 1 ? this.layout(free[s], BLOCK, this.plan(SIDE), s) : this.layout(free[s], LONG, b => this.row[b], s)); this.dirty = true;
  }
  number(n) { this.n = n; this.dirty = true; }
  side(n, full) { return full * (n / 1024) ** (1 / 3); }
  layout(free, full, center, s = -1) {
    const at = new Float32Array(COUNT * 3), last = this.pos?.at(-1); for (let m = 0; m < COUNT; m++) {
      const b = m >> 10, list = free[b], o = m * 3; if (s >= 0 && !this.alive[s][m]) { at.set(last.subarray(o, o + 3), o); continue; } const a = this.side(2 ** list.length, full), n = [0, 0, 0], v = [0, 0, 0]; list.forEach((i, t) => { v[t % 3] = v[t % 3] * 2 + input(m, i); n[t % 3]++; });
      const [x, z, y = GROUND] = center(b), c = q => ((v[q] + .5) / 2 ** n[q] - .5) * a; at[o] = x + c(0); at[o + 1] = y + a / 2 + c(1); at[o + 2] = z + c(2);
    } return at;
  }
  at(p) { this.p = p; this.dirty = true; }
  get turn() { let s = 0; while (s < PARTS.length - 1 && this.p >= PARTS[s + 1][0]) s++; return {s, f: smooth((this.p - PARTS[s][0]) / (PARTS[s][1] - PARTS[s][0]))}; }
  // How many corners each branch has now.
  get now() { const {s, f} = this.turn; return this.sizes[f > .6 || !s ? s : s - 1]; }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, {s, f} = this.turn, A = this.pos[s], B = this.pos[s + 1], here = this.alive[s], before = s ? this.alive[s - 1] : null, last = s === PARTS.length - 1, c = !s ? C.sky : s === 1 ? mix(C.sky, C.teal, f) : last ? mix(C.teal, C.gold, f) : C.teal, age = (s + f) / PARTS.length, size = lerp(.0076, .0108, age), glow = lerp(.44, .86, age);
    for (let m = 0; m < COUNT; m++) {
      const o = m * 4, i = m * 3; if (before && !before[m]) { P[o + 3] = 0; K[o + 3] = 0; continue; } const gone = !here[m], q = gone ? mix(s > 1 ? C.teal : C.sky, C.orange, smooth(f * 3)) : c;
      for (let a = 0; a < 3; a++) { P[o + a] = A[i + a] + (B[i + a] - A[i + a]) * f; K[o + a] = q[a] * 255; } if (gone) P[o + 1] -= f * f * .25; P[o + 3] = gone ? size * (1 - f) : size; K[o + 3] = (gone ? (glow + .3) * (1 - f) : glow) * 63.75;
    }
    this.send(); this.world.setLines(line('frames'), this.frames(s, f, c));
  }
  // Where branch b stands now and how long its side is.
  stand(b, s = this.turn.s, f = this.turn.f) { const gap = s ? SIDE : lerp(BLOCK, SIDE, f), [x, z] = this.plan(gap)(b), n0 = s ? this.sizes[s - 1][b] : 1024, n1 = this.sizes[s][b] || n0, last = s === PARTS.length - 1, a = lerp(this.side(n0, BLOCK), this.side(n1, last ? LONG : BLOCK), f), to = last && this.row[b]; return to ? [lerp(x, to[0], f), lerp(z, to[1], f), a, lerp(GROUND, to[2], f)] : [x, z, a, GROUND]; }
  frames(s, f, color) {
    const L = new Strokes(), last = s === PARTS.length - 1, open = s ? 1 : f, tiles = last ? 1 - f : open, gap = s ? SIDE : lerp(BLOCK, SIDE, f), h = gap / 2 * .93;
    for (let b = 0; b < 16; b++) {
      if (tiles > .02) { const [x, z] = this.plan(gap)(b), y = GROUND - .01; L.path([[x - h, y, z - h], [x + h, y, z - h], [x + h, y, z + h], [x - h, y, z + h]], C.dim, .42 * tiles, 1, true); }
      if (s && !this.sizes[s - 1][b]) continue; const k = (this.sizes[s][b] ? 1 : 1 - f) * open; if (k < .02) continue; const [x, z, a, y] = this.stand(b, s, f), r = a / 2 + .012, q = (i, j, l) => [x + i * r, y + (l + 1) * r - .008, z + j * r];
      for (const i of [-1, 1]) for (const j of [-1, 1]) { L.seg(q(-1, i, j), q(1, i, j), color, .55 * k, 1.1); L.seg(q(i, -1, j), q(i, 1, j), color, .55 * k, 1.1); L.seg(q(i, j, -1), q(i, j, 1), color, .55 * k, 1.1); }
    } return L.data;
  }
  // The corner whose binary digits are the visitor's number, as long as it is there.
  get white() { const m = this.n % COUNT, {s, f} = this.turn; return this.p > .16 && (this.alive[s][m] || s && this.alive[s - 1][m] && f < .8) ? m : -1; }
  // The middle of the upper edge that is higher on the screen, for a cube with its lower side at height y.
  crown(x, z, r, y) { const [a, b] = [-r, r].map(d => { const at = [x, y + 2 * r, z + d]; return {at, h: this.world.project(...at)?.y ?? 1e9}; }); return a.h < b.h ? a.at : b.at; }
  tags(p) {
    const {s, f} = this.turn, tall = this.act?.view.tall, out = [], n = this.now, early = p < PARTS[1][0] + .02, end = s === PARTS.length - 1, m = this.white; if (p < .12 || end && f > .1 && f < .86) return out;
    if (m >= 0 && !early) { const o = m * 4, P = this.cloud.pos; out.push({key: 'you', cls: 'you', text: fmt(this.n), at: [P[o], P[o + 1], P[o + 2]]}); }
    for (let b = 0; b < 16; b++) { if (!n[b]) continue; const [x, z, a, y] = this.stand(b, s, f), r = a / 2 + .012, at = [x - r, y + 2 * r, z - r]; if (early) { if (!tall) out.push({key: 'b' + b, cls: 'small over', text: b.toString(2).padStart(4, '0'), at}); } else if (end && f > .5) out.push({key: 'b' + b, cls: 'gold sum over', text: fmt(n[b]), at: this.crown(x, z, r, y)}); else if (!tall) out.push({key: 'b' + b, cls: 'gold over', text: fmt(n[b]), at}); }
    return airy(this, out, end ? 40 : 54);
  }
  tell(m) { if (m < 0) return ''; const b = m >> 10, n = this.now[b]; return `Branch ${b.toString(2).padStart(4, '0')} · ${n ? `${fmt(n)} corners` : 'empty'}`; }
  pose(p, v) {
    const {s, f} = this.turn, e = smooth(p / .78), last = s === PARTS.length - 1, w = (s ? SIDE : lerp(BLOCK, SIDE, f)) * 2, grid = compose(box(w, GROUND, GROUND + BLOCK), {yaw: lerp(.5, .3, e), pitch: lerp(.62, .56, e), room: [20, 0, 0, 0]}, v);
    return last ? between(grid, compose(this.shelf, {yaw: .27, pitch: .2, fov: .74, room: [44, 0, 0, 0]}, v), f) : grid;
  }
  look() { return {lines: [{name: line('frames'), alpha: 1}], blur: 2, glow: .19, mark: this.white, markGrow: 3}; }
}

// ==== Step 4. The race. A road of light: one edge is the number of doublings in 2^k, the other the number of doublings in the bound (k + 2)^u.
// The road leans toward the smaller side and lies flat where both are equal. Below each edge hangs one light for every doubling.
// In the end the road folds, so both edges stand in one plane and cross where they really are equal.
export const LAST = 160;
export const doublings = (k, u) => u * log2(k + 2);
// The first k from which the bound stays below 2^k. Exact, with whole numbers.
export const crossing = u => { let last = 0; for (let k = 1; k <= 400; k++) if (BigInt(k + 2) ** BigInt(u) >= 1n << BigInt(k)) last = k; return last + 1; };
const FROM = 12;
export class Race extends Scene {
  build() { this.count = CAPACITY; this.slots = 16; this.bank = .3; this.adopt(new Cloud()); this.lay(); }
  x(k) { return (k - 82) * .0212; }
  y(v) { return -.95 + v * .0116; }
  lay() {
    const {cloud} = this, col = this.column = new Uint8Array(CAPACITY), glow = this.glow = new Float32Array(CAPACITY), apart = this.apart = new Float32Array(CAPACITY), u = this.slots; let at = 0;
    const put = (k, j, h, c, other) => { const under = h - 1 - j; col[at] = k; glow[at] = .06 + 1.25 * exp(-under / 7) + .18 * exp(-under / 34); apart[at] = j >= other ? .3 + .6 * exp(-under / 9) : h < other ? .075 : 0; cloud.put(at, this.x(k), this.y(j + .5), 0, .0092, c, glow[at]); at++; };
    for (let k = 1; k <= LAST; k++) for (let j = 0; j < k; j++) put(k, j, k, C.teal, doublings(k, u)); this.first = at; for (let k = 1; k <= LAST; k++) { const h = floor(doublings(k, u)); for (let j = 0; j < h; j++) put(k, j, h, C.gold, k); }
    this.used = at; for (; at < CAPACITY; at++) { col[at] = 0; glow[at] = 0; cloud.put(at, 0, -1, 0, 0, C.dim, 0); } this.cross = crossing(u); this.shown = this.bent = -1; this.at(this.p ?? 0);
  }
  // Both walls stand at the distance bank from the middle.
  bend(bank) {
    if (bank === this.bent) return false; this.bent = this.bank = bank; const P = this.cloud.pos; for (let i = 0; i < this.used; i++) P[i * 4 + 2] = i < this.first ? -bank : bank;
    const L = new Strokes(), R = new Strokes(), n = LAST - 1, u = this.slots; for (let k = 1; k <= LAST; k++) { const a = [this.x(k), this.y(k), -bank], b = [this.x(k), this.y(doublings(k, u)), bank], half = mix(a, b, .5), t = (k - 1) / n, flat = k === this.cross; if (k < LAST) { L.seg(a, [this.x(k + 1), this.y(k + 1), -bank], C.teal, 1, 2.2, t); L.seg(b, [this.x(k + 1), this.y(doublings(k + 1, u)), bank], C.gold, 1, 2.2, t); } R.seg(a, half, C.teal, flat ? 1 : .3, flat ? 2.4 : 1, t); R.seg(b, half, C.gold, flat ? 1 : .3, flat ? 2.4 : 1, t); }
    this.world.setLines(line('edges'), L.data); this.world.setLines(line('road'), R.data); return true;
  }
  use(u) { if (u === this.slots) return; this.slots = u; this.lay(); }
  get k() { return round(this.front); }
  get folded() { return smooth((this.p - .7) / .2); }
  at(p) {
    this.p = p; if (!this.column) return; const f = this.front = lerp(FROM, LAST, clamp((p - .03) / .8, 0, 1)), bent = this.bend(lerp(.3, .004, this.folded)); if (f === this.shown && !bent) return; this.shown = f; const K = this.cloud.col, e = this.folded, {glow, apart, column} = this;
    for (let i = 0; i < this.used; i++) { const d = f - column[i]; K[i * 4 + 3] = d < -.5 ? 0 : min(255, (glow[i] + (apart[i] - glow[i]) * e) * 63.75 * smooth(d + .5) * (1 + 1.6 * exp(-d * d * .1))); } this.send(3, 128);
  }
  tags(p) {
    const k = this.front, h = doublings(k, this.slots), far = this.folded > .5, b = this.bank, out = [{key: 'two', cls: `teal sum ${far ? 'side' : 'left'}`, html: '2<sup><i>k</i></sup>', at: [this.x(k) + (far ? .05 : 0), this.y(k), -b - (far ? 0 : .04)]}, {key: 'bound', cls: `gold sum ${far || !this.near ? 'side' : 'over'}`, html: `(<i>k</i> + 2)<sup>${this.slots}</sup>`, at: [this.x(k) + (far ? .05 : 0), this.y(h) + (far || !this.near ? 0 : .02), b + (far || this.near ? 0 : .04)]}];
    if (k >= this.cross + 3) out.push({key: 'cross', cls: 'sum over', html: `<i>k</i> = ${this.cross}`, at: [this.x(this.cross) - (this.act?.view.tall ? .36 : .16) * this.folded, this.y(this.cross) + .025, 0]}); return out;
  }
  tell(i) { if (i < 0 || i >= this.used) return ''; const k = this.column[i]; return i < this.first ? `k = ${k}: 2 to the power ${k} numbers` : `k = ${k}: the bound is about 2 to the power ${doublings(k, this.slots).toFixed(1)}`; }
  pose(p, v) {
    const f = this.front ?? FROM, back = smooth((p - .6) / .14), t = smooth((p - .66) / .32), b = this.bank, q = lerp(max(1, f - 16), 1, back), hi = k => this.y(doublings(k, this.slots)), low = lerp(this.y(f) - .5, this.y(0), back), at = (k, y, z) => [this.x(k), y, z];
    this.near = v.tall || inner(v) > .5;                                             // here the gold wall fills the space beside its label
    const aside = v.tall ? 0 : 190 * clamp((this.y(f) - hi(f)) / .5, 0, 1) * (1 - back) * (1 - inner(v));       // a teal wall that is much higher keeps away from the text
    return compose([at(f, this.y(f), -b), at(f, low, -b), at(f, hi(f), b), at(f, low, b), at(q, this.y(q), -b), at(q, hi(q), b), at(q, lerp(this.y(q), this.y(0), back), 0)], {yaw: lerp(lerp(-1.3, -1.56, inner(v)), .92, t), pitch: lerp(.17, .12, t), fov: lerp(.8, .7, t), room: [this.near ? 76 : 50, 138, 0, lerp(50, 0, back) + aside]}, v);
  }
  look() { const draw = (this.front - 1) / (LAST - 1); return {lines: [{name: line('road'), alpha: 1 - .8 * this.folded, draw, step: 1 / LAST}, {name: line('edges'), alpha: 1, draw, step: 1 / LAST}], blur: 2, fog: .34, glow: .2, mark: -1, shadeText: lerp(1.2, .7, this.folded)}; }
}
