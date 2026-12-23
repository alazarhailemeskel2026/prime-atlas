// Prime Atlas · arrangements of the 16,384 points.
// Point m keeps its number in every arrangement. Each builder returns coordinates computed from the result it shows.
import {CAPACITY} from './engine.js';
import * as M from './math.js';

const {COUNT, pop, guesses, reach} = M, TAU = Math.PI * 2, {sin, cos, sqrt, abs, min, max, log10} = Math;
export const hex = h => { const n = parseInt(h.slice(1), 16); return [n >> 16 & 255, n >> 8 & 255, n & 255].map(v => (v / 255) ** 1.1); };
export const C = {
  teal: hex('#45e0cd'), aqua: hex('#8de1e1'), sky: hex('#5aa9ff'), blue: hex('#3b6fd8'), deep: hex('#274a86'), violet: hex('#a98bff'),
  gold: hex('#ffbf77'), amber: hex('#ff9d42'), orange: hex('#ff7a3c'), rose: hex('#ff6f8b'), white: hex('#f2fbff'), dim: hex('#4d6f92')
};
const mix = (a, b, t) => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t];
const ramp = (stops, t) => { t = min(.99999, max(0, t)) * (stops.length - 1); const i = t | 0; return mix(stops[i], stops[i + 1], t - i); };
const noise = i => { let n = Math.imul(i + 1, 747796405) + 2891336453 | 0; n = Math.imul((n >>> ((n >>> 28) + 4)) ^ n, 277803737); n = (n >>> 22) ^ n; return (n >>> 0) / 4294967296; };
// A repeatable direction on the unit sphere.
const dirOf = i => { const y = 1 - 2 * noise(i * 3 + 1), a = TAU * noise(i * 3 + 2), r = sqrt(max(0, 1 - y * y)); return [r * cos(a), y, r * sin(a)]; };

export class Cloud {
  constructor() { this.pos = new Float32Array(CAPACITY * 4); this.col = new Uint8Array(CAPACITY * 4); }
  put(i, x, y, z, size, c, glow) {
    const o = i * 4, P = this.pos, K = this.col;
    P[o] = x; P[o + 1] = y; P[o + 2] = z; P[o + 3] = size;
    K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, max(0, glow * 63.75));
  }
  tint(i, c, glow, size) {
    const o = i * 4, K = this.col; K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, max(0, glow * 63.75));
    if (size !== undefined) this.pos[o + 3] = size;
  }
  // The second half of the buffer stays folded onto the first until the prime cube splits it.
  fold() { for (let i = 0; i < COUNT; i++) { const a = i * 4, b = a + COUNT * 4; for (let k = 0; k < 3; k++) { this.pos[b + k] = this.pos[a + k]; this.col[b + k] = this.col[a + k]; } this.pos[b + 3] = 0; this.col[b + 3] = 0; } return this; }
}
export class Strokes {
  constructor() { this.v = []; }
  seg(a, b, c, alpha = 1, width = 1, phase = 0, dash = 0, fade = 0) { this.v.push(a[0], a[1], a[2], b[0], b[1], b[2], c[0], c[1], c[2], alpha, width, phase, dash, fade); return this; }
  path(pts, c, alpha = 1, width = 1, closed = false, dash = 0) { const n = pts.length; for (let i = 0; i < n - (closed ? 0 : 1); i++) this.seg(pts[i], pts[(i + 1) % n], c, alpha, width, i / n, dash); return this; }
  get data() { return new Float32Array(this.v); }
}

// ---- 0 · Prime patterns. Distance from the axis is log10 of the example prime, height is the number of primes among the 14 offsets.
export function patterns(D) {
  const out = new Cloud(), lg = D.anchors.map(a => log10(Number(a)));
  const stops = [C.blue, C.sky, C.teal, C.gold, C.orange];
  for (let m = 0; m < COUNT; m++) {
    const k = pop[m]; let f = 0; for (let j = 0; j < 14; j++) if (m >> j & 1) f += 2 ** -(j + 1);     // the word read as a binary fraction
    const a = f * TAU, r = ((lg[m] - 3.4) / 13.4) ** 1.05 * 1.75;
    const y = (k - 6.2) * .105;
    out.put(m, r * cos(a), y, r * sin(a), .0072 + .0009 * k, ramp(stops, (k - 1) / 12), .75 + .05 * k);
  }
  return {cloud: out.fold(), radius: 1.35, cam: {yaw: .5, pitch: .42, ty: -.02}, log: lg};
}

// ---- 1 · Census. 4,096 intervals of 2^41 integers, four points on each.
export const censusRank = D => { const rank = new Float32Array(4096); [...D.counts.keys()].sort((a, b) => D.counts[a] - D.counts[b]).forEach((i, r) => rank[i] = r / 4095); return rank; };
const heat = [[97,106,248],[97,172,255],[82,231,217],[255,224,149],[255,142,73]].map(c => c.map(v => (v / 255) ** 1.1));
export function census(D, shape = 'torus') {
  const out = new Cloud(), rank = censusRank(D);
  for (let m = 0; m < COUNT; m++) {
    const i = m >> 2, q = m & 3, du = ((q & 1) - .5) * .5, dv = ((q >> 1) - .5) * .5; let p;
    if (shape === 'torus') {
      const a = i % 128, b = i >> 7, u = TAU * (a + (b % 2) * .32 + du) / 128, v = TAU * (b + dv) / 32 + 3 * u;
      const r = .682 + .24 * cos(v) + .048 * sin(u * 3 - .8), h = .30 * sin(v) + .09 * sin(2 * u + .6); p = [r * cos(u), h, r * sin(u)].map(x => x * 1.16);
    } else if (shape === 'sphere') {
      const y = 1 - 2 * (i + .5) / 4096, s = i * 2.399963229728653, r = sqrt(1 - y * y), e = .012; p = [r * cos(s) + du * e, y + dv * e, r * sin(s) + (q - 1.5) * e * .3];
    } else { const c = D.places[i]; p = [(c[0] - 7.5) * .098 + du * .03, (c[1] - 7.5) * .098 + dv * .03, (c[2] - 7.5) * .098 + (q % 3 - 1) * .012]; }
    out.put(m, p[0], p[1], p[2], .0088, ramp(heat, rank[i]), .62);
  }
  return {cloud: out.fold(), radius: 1.12, cam: {yaw: -.3, pitch: .62}, rank};
}

// ---- 2 · Dainiak. Two rings of vertices, points streaming along every edge, gold for one maximal independent set.
// source is a target count, or a graph that is already built. place(i, n, top) puts the vertices somewhere other than on two rings.
export function graph(source, setNumber, {place: put, ball = 1} = {}) {
  const G = typeof source === 'object' ? source : M.dainiak(source), {n, edges} = G, out = new Cloud(), lines = new Strokes(), V = 2 * n, E = edges.length;
  const place = Array.from({length: V}, (_, i) => { if (put) return put(i % n, n, i < n); const a = TAU * (i % n) / n, R = n < 2 ? 0 : n < 4 ? .45 : 1; return [R * cos(a), i < n ? .62 : -.62, R * sin(a)]; });
  const per = V ? max(18, min(90, Math.floor(COUNT * .3 / V))) : 0, onV = min(COUNT, V * per), rest = COUNT - onV;
  const hot = new Uint16Array(COUNT), lane = new Float32Array(COUNT), kind = new Uint8Array(COUNT), dir = new Float32Array(COUNT * 3), level = new Float32Array(V), ring = [1, 1, 1];
  for (let m = 0; m < COUNT; m++) {
    if (m < onV) { hot[m] = m % V; lane[m] = noise(m); dir.set(dirOf(m), m * 3); }
    else if (E) { const e = (m - onV) % E; hot[m] = e; kind[m] = 1; lane[m] = (((m - onV) / E | 0) + noise(e + 77)) / Math.ceil(rest / E); }
    else kind[m] = 2;
  }
  // level: how far each vertex has turned gold. ring: light on the top ring, the bottom ring and the edges. near: the vertex under the pointer.
  const state = {G, place, hot, lane, kind, level, ring, near: -1, dim: 0, wait: 0, chosen: new Uint8Array(V), number: 0n, cloud: out, clock: 0};
  state.pick = number => { state.number = BigInt(number); state.chosen = G.set(number); };
  // While wait is above zero only the top ring changes. The bottom ring follows.
  state.ease = dt => { const late = dt > 0 && state.wait > 0; let busy = late; if (late) state.wait -= dt; const q = dt ? 1 - Math.exp(-dt * 12) : 1, ch = state.chosen; for (let v = 0; v < (late ? n : V); v++) { const d = ch[v] - level[v]; if (abs(d) > .004) { level[v] += d * q; busy = true; } else level[v] = ch[v]; } return busy && dt > 0; };
  state.flow = dt => { state.clock += dt; for (let m = onV; m < COUNT; m++) if (kind[m] === 1) { const e = edges[hot[m]], s = level[e[0]] - level[n + e[1]]; if (s) { const u = lane[m] + s * dt * .045; lane[m] = u - Math.floor(u); } } };
  // Points leave the chosen end of an edge and fade before they reach the other side.
  state.paint = () => {
    const P = out.pos, K = out.col, t = state.clock, near = state.near, hold = near < 0 ? 0 : state.dim, side = near < n ? 0 : 1, own = near % max(1, n);
    for (let m = 0; m < COUNT; m++) {
      const o = m * 4; let c, g;
      if (kind[m] === 2) { P[o + 3] = 0; K[o + 3] = 0; continue; }
      if (!kind[m]) {
        const v = hot[m], p = place[v], L = level[v], r = (.025 + .009 * L + (v === near ? .02 * hold : 0)) * ball * (.35 + .65 * lane[m]), s = t * .4 + lane[m] * 6, d = m * 3, cs = cos(s), sn = sin(s);
        P[o] = p[0] + (dir[d] * cs - dir[d + 2] * sn) * r; P[o + 1] = p[1] + dir[d + 1] * r; P[o + 2] = p[2] + (dir[d] * sn + dir[d + 2] * cs) * r; P[o + 3] = .0075 + .003 * L;
        c = mix(C.teal, C.gold, L); g = (.5 + L) * ring[v < n ? 0 : 1];
      } else {
        const e = edges[hot[m]], a = place[e[0]], b = place[n + e[1]], u = lane[m], top = level[e[0]], low = level[n + e[1]], lit = max(top, low), w = top >= low ? u : 1 - u, mine = e[side] === own;
        P[o] = a[0] + (b[0] - a[0]) * u; P[o + 1] = a[1] + (b[1] - a[1]) * u; P[o + 2] = a[2] + (b[2] - a[2]) * u; P[o + 3] = .0052 + .001 * lit;
        c = mix(C.sky, mix(C.gold, C.teal, M_smooth(w)), lit); g = (.22 + (.73 - .6 * w) * lit) * ring[2]; if (hold) g *= mine ? 1 + 1.4 * hold : 1 - .8 * hold;
      }
      K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, g * 63.75);
    }
  };
  for (let i = 0; i < n; i++) lines.seg(place[i], place[n + i], C.sky, .34, 1.1);     // the two copies of one vertex are joined
  for (const y of [.62, -.62]) if (n >= 4 && !put) lines.path(Array.from({length: 120}, (_, i) => [cos(TAU * i / 120), y, sin(TAU * i / 120)]), C.dim, .35, 1, true);
  state.pick(setNumber ?? (G.k + 1n) / 2n); state.ease(0); state.paint(); out.fold();
  return Object.assign(state, {radius: 1.18, cam: {yaw: .3, pitch: .3}, lines: lines.data});
}
const M_smooth = t => t * t * (3 - 2 * t);

// ---- 3 · Conjecture C. A linear picture of the 14-cube: seven coordinates choose the column, seven the row, and the height is a·x.
// Every vertex gets its own place on a 128 x 128 lattice. Vertices with a·x = 0 share one level.
const HALF = [0, 2, 4, 6, 8, 10, 12];           // coordinates 1, 3, 5, ... set the column and 2, 4, 6, ... set the row
export const plan = m => { let x = 0, z = 0; for (let j = 0; j < 7; j++) { x = x * 2 + (m >> HALF[j] & 1); z = z * 2 + (m >> (HALF[j] + 1) & 1); } return [(x - 63.5) * .0158, (z - 63.5) * .0158]; };
const PLAN = Array.from({length: COUNT}, (_, m) => plan(m));
export function slices(a, out = new Cloud()) {
  const S = M.slice(a), span = max(1, S.max - S.min), gap = min(.3, 1.5 / span), mid = (S.max + S.min) / 2;
  for (let m = 0; m < COUNT; m++) {
    const [x, z] = PLAN[m], L = S.level[m], on = L === 0;
    out.put(m, x, (L - mid * .5) * gap, z, on ? .0112 : .0066, on ? C.gold : L > 0 ? mix(C.teal, C.sky, L / max(1, S.max)) : mix(C.violet, C.blue, L / min(-1, S.min)), on ? .95 : .3);
  }
  return {cloud: out.fold(), radius: 1.3, cam: {yaw: .62, pitch: .4}, slice: S, gap, level0: -mid * .5 * gap};
}
// ---- 4 · Covering. Each string is pulled toward the guesses it resembles. The 688 misses are left near the middle.
const HUB = Array.from({length: 16}, (_, g) => { const y = 1 - 2 * (g + .5) / 16, a = g * 2.399963229728653 + .4, r = sqrt(1 - y * y); return [r * cos(a), y * .92, r * sin(a)]; });
export function code(extra = -1, out = new Cloud()) {
  const cover = [C.white, C.aqua, C.teal, C.sky, C.blue]; let missed = 0;
  for (let m = 0; m < COUNT; m++) {
    let W = 0, x = 0, y = 0, z = 0; const near = reach[m];
    for (let g = 0; g < 16; g++) { const d = pop[m ^ guesses[g]], w = Math.exp(-1.25 * (d - near)) * (d > 4 ? .8 : 1); W += w; x += w * HUB[g][0]; y += w * HUB[g][1]; z += w * HUB[g][2]; }
    x /= W; y /= W; z /= W;
    const e = dirOf(m), r = near === 0 ? 0 : .03 + .052 * near; x = x * 1.04 + e[0] * r; y = y * 1.04 + e[1] * r; z = z * 1.04 + e[2] * r;
    const miss = near > 4 && (extra < 0 || pop[m ^ extra] > 4), saved = near > 4 && !miss;
    if (miss) missed++;
    if (near === 0) out.put(m, x, y, z, .05, C.white, 2.2);
    else if (miss) out.put(m, x, y, z, .0145, C.orange, 1.7);
    else if (saved) out.put(m, x, y, z, .0125, C.gold, 1.5);
    else out.put(m, x, y, z, .0064, cover[near], .5);
  }
  return {cloud: out.fold(), radius: 1.24, cam: {yaw: .2, pitch: .22}, missed, hubs: HUB};
}

// ---- 5 · Conjecture 4.9. Four forms as four bowls. Height is the value of the form, color is the sign of an admissible point.
// The two bowls behind stand higher. From every place of the camera all four are apart, so a light is never seen in a bowl it does not belong to.
export function bowls() {
  const out = new Cloud(), B = M.bowls(), lines = new Strokes(), spots = [[-.74, .52], [.74, .52], [-.74, -.52], [.74, -.52]];
  B.forEach((b, s) => {
    const top = b.top, sx = .62 / sqrt(top / b.r), sy = .62 / sqrt(top / b.c), [cx, cz] = spots[s];
    // One scale for both axes, so the level curves keep their true proportions.
    const k = min(sx, sy); b.at = [cx, cz]; b.k = k; b.base = s < 2 ? -.4 : .02;
    b.pts.forEach((p, i) => {
      const lit = p.sign !== 0, y = p.u / top * .72 + b.base;
      out.put(s * 4096 + i, cx + p.x * k, y, cz + p.y * k, lit ? .0125 : .0052, lit ? p.sign > 0 ? C.teal : C.gold : C.dim, lit ? 1.35 : .3);
    });
    for (const f of [.25, .5, .75, 1]) { const ring = Array.from({length: 96}, (_, i) => { const a = TAU * i / 96; return [cx + cos(a) * sqrt(f * top / b.r) * k, f * .72 + b.base, cz + sin(a) * sqrt(f * top / b.c) * k]; }); lines.path(ring, b.sign > 0 ? C.teal : C.gold, f === 1 ? .5 : .2, 1, true); }
  });
  return {cloud: out.fold(), radius: 1.5, cam: {yaw: .42, pitch: .5}, bowls: B, lines: lines.data};
}

// ---- 6 · Cube roots. T runs from the outer ring to g(T) mod 27 on the inner ring. Gold paths end at zero.
export function clock(n = -8, s = 218) {
  const out = new Cloud(), g = M.residues(n, s), lines = new Strokes();
  // The colours of the result page: gold at zero, teal at 9 or 18, blue-grey otherwise.
  const hues = [C.dim, mix(C.dim, C.teal, .42), C.teal, C.gold], glow = [.42, .5, .72, 1.15], level = v => v === 0 ? 3 : v % 9 === 0 ? 2 : v % 3 === 0 ? 1 : 0;
  const at = (t, r, y) => { const a = TAU * t / 27 - Math.PI / 2; return [r * cos(a), y, r * sin(a)]; };
  const curve = (T, u, side, lift) => {
    const z = g[T], sgn = T % 3 === 1 ? -1 : 1, e = M_smooth(u), swing = sin(Math.PI * u) * sgn * 4.6;
    let to = z - T; to = M.mod(to + 13.5, 27) - 13.5;                        // the shorter way round
    const t = T + to * e + swing * (1 - .35 * e) + side * (1 - u) * .5, r = 1.18 - .72 * e + .05 * sin(Math.PI * u) * lift;
    return at(t, r, .34 * (1 - e) - .3 * e + .16 * sin(Math.PI * u) * lift);
  };
  const T0 = new Uint8Array(COUNT), lane = new Float32Array(COUNT), side = new Float32Array(COUNT), lift = new Float32Array(COUNT);
  for (let m = 0; m < COUNT; m++) { T0[m] = m % 27; lane[m] = ((m / 27 | 0) + noise(m)) / 607; const k = (m / 27 | 0) % 11 - 5; side[m] = k / 5; lift[m] = 1 - (k / 5) ** 2; lane[m] = ((m / 297 | 0) + noise(m % 297)) / 55.2; }
  const state = {cloud: out, g, lines: null, radius: 1.26, cam: {yaw: 0, pitch: .78}, n, s, route: (m, u) => curve(T0[m], u, side[m], lift[m])};      // route: where point m is after the share u of its way
  state.animate = t => {
    for (let m = 0; m < COUNT; m++) {
      const T = T0[m], k = level(g[T]), root = k === 3; let u = lane[m] + t * .028; u -= Math.floor(u);
      const p = curve(T, u, side[m], lift[m]);
      out.put(m, p[0], p[1], p[2], root ? .0082 : .0056, hues[k], glow[k] * (.45 + .55 * sin(Math.PI * min(1, u * 1.04))) + (u > .97 && root ? .8 : 0));
    }
  };
  for (const [r, y, w] of [[1.18, .34, .5], [.46, -.3, .7]]) lines.path(Array.from({length: 162}, (_, i) => at(i / 6, r, y)), C.dim, w, 1, true);
  for (let t = 0; t < 27; t++) { lines.seg(at(t, 1.2, .34), at(t, 1.26, .34), g[t] ? C.dim : C.gold, .9, 1.4); }
  state.lines = lines.data; state.animate(0); out.fold();
  return state;
}

// ---- 7 · First gap. The floor holds one cell for each integer from 0 to 6,911, 128 to a row, filled from the back.
// Above it stand the 6,911 ideals of the 17-point order, sorted by size. The full set is the single gold point on top.
export function gap() {
  const out = new Cloud(), I = M.ideals17(), W = 128, sx = .0172, floor = -.78;
  const cellAt = k => [((k % W) - 63.5) * sx, floor, ((k / W | 0) - 26.5) * sx * 1.25 + .1];
  const wall = 6912, order = I.map((s, i) => [M.popcount(s), i]).sort((a, b) => a[0] - b[0] || a[1] - b[1]).map(v => v[1]);
  for (let k = 0; k < wall; k++) {
    const [x, y, z] = cellAt(k), used = k >= 2 && k <= 6910;
    out.put(k, x, y, z, k === 6911 ? 0 : used ? .0098 : .004, used ? mix(C.teal, C.sky, (k / W | 0) / 53) : C.dim, k === 6911 ? 0 : used ? .5 : .15);
  }
  const D17 = Array.from({length: 17}, (_, j) => [cos(Math.PI * j * 7 / 17), sin(Math.PI * j * 7 / 17)]), base = -.52, step = .088;
  for (let q = 0; q < COUNT - wall; q++) {
    const m = wall + q;
    if (q >= 6911) { out.put(m, 0, base + step * 8, 0, 0, C.dim, 0); continue; }
    const s = I[order[q]], k = M.popcount(s), full = s === 131071; let x = 0, z = 0;
    for (let j = 0; j < 16; j++) { const v = (s >> j & 1) - .5; x += v * D17[j][0]; z += v * D17[j][1]; }
    if (full) x = z = 0;
    out.put(m, x * .235, base + k * step + (full ? .1 : 0), z * .235, full ? .058 : .0084, full ? C.gold : ramp([C.violet, C.sky, C.teal], k / 16), full ? 2.6 : .55);
  }
  const hole = cellAt(6911), top = [0, base + 17 * step + .1, 0];
  return {cloud: out.fold(), radius: 1.32, cam: {yaw: -.42, pitch: .3, ty: .08}, hole, top, order, cellAt};
}
// ---- 8 · Sun. The 16,384 forms of discriminant -128 with the smallest A + C, one color for each class.
// Equal-area picture of the hyperbolic plane: distance from the middle depends only on A + C.
export const formAt = ([A, B, C2]) => {
  const x = -B / (2 * A), y = sqrt(128) / (2 * A);                         // the root in the upper half plane
  const dx = x * x + y * y - 1, dy = -2 * x, den = x * x + (y + 1) * (y + 1);  // Cayley map sending i to 0
  const wx = dx / den, wy = dy / den, r2 = wx * wx + wy * wy, s = 1 / sqrt(max(1e-12, 1 - r2));
  return [wx * s, wy * s];                                                 // multiplied by sinh(d/2)/tanh(d/2)
};
// A form as a lattice. Light (x, y) stands at x·u + y·v, and the square of its distance from the middle is ax² + Bxy + cy².
// The cell with the sides u and v has the area √32 for every form of discriminant −128.
export const LATTICE = (() => {
  const AREA = Math.sqrt(32), basis = ([a, B]) => { const r = Math.sqrt(a); return [r, B / (2 * r), AREA / r]; }, value = ([a, B, c], x, y) => a * x * x + B * x * y + c * y * y;      // u = (r, 0), v = (s, h)
  // The lights closest to the middle, in whole circles, at most `most` of them: [x, y, value].
  const nearest = (f, most) => {
    const top = most * AREA / Math.PI * 1.04, out = [], [a, B] = f; for (let y = -Math.floor(Math.sqrt(a * top / 32)); y * y <= a * top / 32; y++) { const m = -B * y / (2 * a), w = Math.sqrt(Math.max(0, top / a - 32 * y * y / (a * a))); for (let x = Math.ceil(m - w); x <= m + w; x++) out.push([x, y, value(f, x, y)]); }
    out.sort((p, q) => p[2] - q[2] || p[1] - q[1] || p[0] - q[0]); let n = Math.min(most, out.length); if (n < out.length) while (out[n - 1][2] === out[n][2]) n--; return out.slice(0, n);
  };
  return {AREA, basis, value, nearest};
})();
export function modular(list) {
  const out = new Cloud(), hue = [C.gold, C.violet, C.sky, C.teal], F = list ?? M.allForms(); let R = 0; const spot = [];
  F.forEach(({f}, m) => { const p = formAt(f); spot[m] = p; R = max(R, Math.hypot(...p)); });
  const scale = 1.28 / R ** .5, tally = [0, 0, 0, 0];
  const warp = ([x, y]) => { const r = Math.hypot(x, y), k = r > 1e-9 ? r ** .5 * scale / r : 0; return [x * k, y * k, r / R]; };
  F.forEach(({id}, m) => { const [x, z, q] = warp(spot[m]); tally[id]++; out.put(m, x, .16 * (q ** .5) ** 2 * 2 - .2, z, .0105 - .0045 * q, hue[id], .95 - .3 * q); });
  return {cloud: out.fold(), radius: 1.24, cam: {yaw: 0, pitch: .92}, list: F, tally, warp, at: f => { const [x, z, q] = warp(formAt(f)); return [x, .32 * q - .2, z]; }};
}

// ---- 9 · Prime cube. Every pattern has two starting primes. They agree through +89 and differ at +90.
export function cube(split = 1) {
  const out = new Cloud(), s = .0535;
  for (let m = 0; m < COUNT; m++) {
    const [x, y, z] = M.cell(m), mid = 2 * z + .5;
    for (const end of [0, 1]) {
      const i = m + end * COUNT, h = mid + (M.childZ(z, end) - mid) * split;
      out.put(i, (x - 15.5) * s, (h - 15.5) * s, (y - 15.5) * s, .0105, end ? C.teal : C.gold, .42);
    }
  }
  return {cloud: out, radius: 1.42, cam: {yaw: .72, pitch: .5}};
}

// ---- 10 · Views. The points gather into one tile for each of the 939 views.
export function tiles(count = 939, columns = 43) {
  const out = new Cloud(), rows = Math.ceil(count / columns), w = .084, h = .058;
  for (let m = 0; m < COUNT; m++) {
    const t = m % count, c = t % columns, r = t / columns | 0, u = noise(m * 5 + 1) - .5, v = noise(m * 5 + 2) - .5;
    const x = (c - (columns - 1) / 2) * w, y = ((rows - 1) / 2 - r) * h, bend = x * x * .16;
    out.put(m, x + u * w * .74, y + v * h * .7, bend, .0062, ramp([C.sky, C.teal, C.gold, C.violet], noise(t * 13)), .5);
  }
  return {cloud: out.fold(), radius: 1.7, cam: {yaw: 0, pitch: .05}};
}

// ==== The number line, wound at 210 numbers to a turn. n + 210 sits directly under n, so primes other than 2, 3, 5 and 7 keep to 48 columns.
export const TURN = 210, STEP = TAU / TURN, ROW = .0262;
export function drum() {
  const out = new Cloud(), mid = COUNT / 2 / TURN * ROW, y = n => mid - n / TURN * ROW, angle = n => STEP * n;
  for (let n = 0; n < COUNT; n++) {
    const p = M.prime[n], a = angle(n);
    out.put(n, sin(a), y(n), cos(a), p ? .0135 : .0042, p ? C.gold : C.dim, p ? 1.05 : .42);
  }
  const home = out.pos.slice(0, COUNT * 4);
  // u = 0 is the straight number line through m, u = 1 the finished drum. In between 210 / u numbers make one turn,
  // so the primes shear past each other and line up only when u reaches 1.
  const wind = (u, m) => {
    const P = out.pos, a0 = angle(m), c0 = cos(a0), s0 = sin(a0), k = max(u, 1e-5), climb = M_smooth(min(1, u / .72));
    for (let n = 0; n < COUNT; n++) {
      const d = n - m, t = d * STEP * k, x = sin(t) / k, z = 1 - (1 - cos(t)) / k, o = n * 4;
      P[o] = x * c0 + z * s0; P[o + 1] = y(m) - d / TURN * ROW * climb; P[o + 2] = z * c0 - x * s0;
    }
  };
  return {cloud: out.fold(), radius: 1.3, cam: {yaw: 0, pitch: .16}, y, angle, wind, home};
}

// ==== Conjecture C as an amphitheater. Tier k holds the counts from 2^(k-1) + 1 to 2^k in order, once around.
// A seat is lit when a k-dimensional subspace can contain exactly that many vertices of a cube. Point 0 stands for 16,384.
export function seats() {
  const out = new Cloud(), R = 1.42, r0 = .16, edge = k => sqrt(r0 * r0 + (R * R - r0 * r0) * 2 ** (k - 14)), at = []; let lit = 0;
  const pitch = sqrt(Math.PI * (R * R - r0 * r0) / COUNT);
  for (let n = 1; n <= COUNT; n++) {
    const k = M.dimension(n), half = k ? 2 ** (k - 1) : 1, i = k ? n - half - 1 : 0, a = k ? edge(k - 1) : 0, b = edge(k);
    const rows = max(1, Math.round((b - a) / pitch * .94)), cols = Math.ceil(half / rows), row = i % rows, col = Math.floor(i / rows);
    const th = TAU * (col + .5) / cols, r = k ? a + (b - a) * (row + .62) / rows : 0;
    const y = .62 * (r / R) ** 2.1 + .012 * k - .34, on = M.attainable(n), m = n % COUNT; if (on) lit++;
    at[m] = [r * sin(th), y, r * cos(th)];
    out.put(m, ...at[m], on ? .019 : .0074, on ? C.gold : mix(C.teal, C.blue, (k - 6) / 8), on ? 2.3 : .3);
  }
  return {cloud: out.fold(), radius: 1.34, cam: {yaw: -.5, pitch: .62, ty: -.05}, lit, at};
}

// ==== The covering problem as a tower: 128 floors, 32 windows on each of 4 sides, one window for each 14-bit string.
// Neighboring windows, across, up or around a corner, differ in one bit. A guess lights every window within four errors.
const gray = i => i ^ i >> 1, AROUND = [0, 2, 4, 6, 8, 10, 12], UP = [1, 3, 5, 7, 9, 11, 13];
const spread = (v, at) => at.reduce((s, b, j) => s | (v >> j & 1) << b, 0);
export const PANE = [.0088, .0074];
export function tower() {
  const out = new Cloud(), px = .0212, py = .0186, half = 16 * px + .004, at = [], spot = new Uint16Array(COUNT);
  for (let f = 0; f < 128; f++) for (let p = 0; p < 128; p++) {
    const m = spread(gray(p), AROUND) | spread(gray(f), UP), side = p >> 5, w = ((p & 31) - 15.5) * px, y = (f - 63.5) * py;
    at[m] = side === 0 ? [w, y, half] : side === 1 ? [half, y, -w] : side === 2 ? [-w, y, -half] : [-half, y, w]; spot[m] = f << 7 | p;
    out.put(m, ...at[m], .01, C.dim, 0);
  }
  const lamp = [hex('#ffc56e'), hex('#ffe2b0'), hex('#ffcf8a'), hex('#e9b36b'), hex('#b98a55')], power = [3.2, 1.25, .95, .72, .5];
  // reach[m] = errors in the closest guess. Windows farther than four stay dark, apart from a small ember.
  const light = (reach, only) => { let dark = 0; for (let m = 0; m < COUNT; m++) { const d = reach[m]; if (d > 4) { dark++; out.tint(m, C.orange, only ? 0 : .5, .0034); } else out.tint(m, lamp[d], power[d], .01); } return dark; };
  const state = {cloud: out, radius: 1.3, cam: {yaw: .66, pitch: -.1}, light, at, spot, wall: 1, pane: PANE};
  state.dark = light(M.reach); out.fold(); return state;
}

// ==== All 16,384 subsets of 14 elements as a lantern. The height is the number of elements, and each element pushes its sets in its own direction.
// The binary digits of a number, read from the left, say which elements belong to its set. In every layer the sets keep their direction and their
// order from the middle, and they are spread evenly, so the area of a layer shows how many sets it holds.
export const LANTERN = {step: .162, dir: Array.from({length: 14}, (_, i) => { const a = TAU * i / 14, r = i % 2 ? .62 : 1; return [r * cos(a), r * sin(a)]; }), y: k => (k - 7) * .162, r: k => sqrt([1, 14, 91, 364, 1001, 2002, 3003, 3432][min(k, 14 - k)] / 3432)};
export function lantern() {
  const out = new Cloud(), at = [], layer = Array.from({length: 15}, () => []);
  for (let m = 0; m < COUNT; m++) { let x = 0, z = 0; for (let i = 0; i < 14; i++) { const s = (m >> 13 - i & 1) - .5; x += s * LANTERN.dir[i][0]; z += s * LANTERN.dir[i][1]; } layer[pop[m]].push({m, x, z, d: Math.hypot(x, z)}); }
  layer.forEach((L, k) => {
    L.sort((a, b) => a.d - b.d); for (let i = 0, j; i < L.length; i = j) {                         // sets with the same distance keep one distance
      for (j = i + 1; j < L.length && L[j].d - L[i].d < 1e-7; j++); const mid = L[i].d < 1e-7, r = mid && j - i < 2 ? 0 : LANTERN.r(k) * sqrt((i + j) / 2 / L.length);
      for (let q = i; q < j; q++) { const {m, x, z, d} = L[q], a = TAU * (q - i) / (j - i); at[m] = [r * (mid ? cos(a) : x / d), LANTERN.y(k), r * (mid ? sin(a) : z / d)]; out.put(m, ...at[m], .0095, C.dim, .6); }
    }
  });
  return {cloud: out.fold(), at};
}

// ==== The first gap as a harp. String n is as tall as the number of points in an example with exactly n open sets.
// The string for 6,911 is missing: it needs a seventeenth point. Beyond it nothing is claimed.
export const HARP = {dx: .034, step: .078, floor: -.62, x: n => (n - 6911) * .034, top: n => -.62 + M.orderSize(n) * .078};
export function harp(mine = -1, seventeen = false) {
  const out = new Cloud(), lines = new Strokes(), {x, top, floor} = HARP;
  for (let n = 0; n < COUNT; n++) {
    if (n === 0) { out.put(0, x(0), floor, 0, .004, C.dim, 0); continue; }
    if (n > 6911) { out.put(n, x(n), floor, 0, .0085, C.dim, .5); continue; }
    if (n === 6911) { out.put(n, 0, seventeen ? top(n) : floor, 0, seventeen ? .03 : 0, C.gold, seventeen ? 2.4 : 0); lines.seg([0, floor, 0], [0, top(n), 0], C.gold, seventeen ? 1 : .55, seventeen ? 2.6 : 1.3, 0, seventeen ? 0 : 13); continue; }
    const me = n === mine; out.put(n, x(n), top(n), 0, .013, me ? C.white : C.teal, 1.2);
    lines.seg([x(n), floor, 0], [x(n), top(n), 0], me ? C.white : C.teal, me ? 1 : .7, me ? 2.4 : 1.15, 0, 0, me ? .5 : .9);
  }
  return {cloud: out.fold(), radius: 1.2, cam: {yaw: .95, pitch: .06}, lines: lines.data};
}
