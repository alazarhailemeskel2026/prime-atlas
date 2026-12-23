// Prime Atlas · The first gap on 16 points · the pictures of the proof
// Every light is computed from the paper: from the orders in orders.json, from the 32 choices on page 2,
// from the table of the exclusion on page 4, or from minimum-points.csv. Nothing is drawn by hand.
import {CAPACITY, clamp, lerp, smooth} from '../world/engine.js';
import * as M from '../world/math.js';
import * as F from '../world/forms.js';
import {Scene, FOV, fit} from '../world/scenes.js';
import {FEWEST, fewest} from './fewest.js';
import {HEIGHTS, NEAR} from './search.js';

const {COUNT, fmt, popcount: size} = M, {C, Cloud, Strokes} = F, TAU = Math.PI * 2, TURN = TAU * .3819660112501051;      // the golden angle
const {sin, cos, sqrt, min, max, floor, ceil, abs, exp, atan2, hypot} = Math;
const mix = (a, b, t) => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t];
const need = (ok, why) => { if (!ok) throw Error('Check failed: ' + why); };
const paint = (K, o, c, glow) => { K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, max(0, glow * 63.75)); };
export const members = m => { const out = []; for (let j = 0; m >> j; j++) if (m >> j & 1) out.push(j); return out; };
export const many = (n, one, more = one + 's') => `${fmt(n)} ${n === 1 ? one : more}`;
export const list = a => a.length < 2 ? a.map(fmt).join('') : a.slice(0, -1).map(fmt).join(', ') + ' and ' + fmt(a.at(-1));
// Labels in order of importance. One that would lie on an earlier one is left out. A label already shown keeps its place a little longer.
const spread = (scene, tags) => {
  if (!scene.world.shift) return tags;                                                            // the very first frame has no camera yet
  const kept = [], was = scene.shown ?? new Set(), out = tags.filter(t => {
    const q = scene.world.project(...t.at); if (!q) return false; const big = /loud|name|list/.test(t.cls), w = (t.text ?? t.html.replace(/<[^>]+>/g, '')).length * (big ? 15 : 3.9) + 4, h = big ? 30 : 8, dx = /side|loud/.test(t.cls) && !/top/.test(t.cls) ? w + 10 : /back/.test(t.cls) ? -w - 10 : 0, dy = /tick|side|back|loud/.test(t.cls) ? 0 : /under/.test(t.cls) ? 14 : -18, f = was.has(t.key) ? .82 : 1;
    if (!big && (q.x + dx < w || q.x + dx > scene.world.width - w)) return false;                // no label cut off by the edge of the screen
    if (kept.some(k => abs(k.x - q.x - dx) < (k.w + w) * f && abs(k.y - q.y - dy) < (k.h + h) * f)) return false; kept.push({x: q.x + dx, y: q.y + dy, w, h}); return true;
  }); scene.shown = new Set(out.map(t => t.key)); return out;
};
export const GAP = 6911, FULL16 = M.order17.slice(0, 16);

// Distance from which every given place stays in the free part of the screen.
const frame = (places, {yaw, pitch, ty = 0}, v) => {
  const t = Math.tan(FOV / 2), cy = cos(yaw), sy = sin(yaw), cp = cos(pitch), sp = sin(pitch);
  return max(...places.map(([x, y, z]) => { const near = sy * x + cy * z, h = y - ty; return sp * h + cp * near + max(abs(cy * x - sy * z) / (t * v.asp * v.aw), abs(cp * h - sp * near) / (t * v.ah)); }));
};
// The same where every place has a limit of its own: how far up or down on the screen it may lie, in half heights of the picture. It finds the best height to look at, too.
const hang = (tops, feet, {yaw, pitch}) => {
  const t = Math.tan(FOV / 2), cy = cos(yaw), sy = sin(yaw), cp = cos(pitch), sp = sin(pitch), away = (s, ty) => ([x, y, z, limit]) => { const near = sy * x + cy * z, h = y - ty; return sp * h + cp * near + s * (cp * h - sp * near) / (t * limit); };
  const dist = ty => max(...tops.map(away(1, ty)), ...feet.map(away(-1, ty))); let a = -1.6, b = .6;
  for (let i = 0; i < 26; i++) { const m = (2 * a + b) / 3, n = (a + 2 * b) / 3; if (dist(m) < dist(n)) b = n; else a = m; } return {ty: a, dist: dist(a)};
};

// ==== Orders and their open sets
// down[j] holds point j and every point below it, one bit for each point. Lower points come first.
export class Order16 {
  constructor(down) {
    const n = this.n = down.length; this.down = down;
    down.forEach((d, j) => { need(d >> j === 1, 'label of a point'); for (const i of members(d)) need((down[i] & ~d) === 0, 'transitive order'); });
    this.up = down.map((_, i) => down.reduce((s, d, j) => d >> i & 1 ? s | 1 << j : s, 0));
    this.covers = down.map((d, j) => this.maxima(d ^ 1 << j));                                  // the points directly below each point
    const ok = new Uint8Array(1 << n), sets = [0]; ok[0] = 1;
    for (let s = 1; s < 1 << n; s++) { const j = 31 - Math.clz32(s); if (ok[s ^ 1 << j] && (down[j] & s) === down[j]) { ok[s] = 1; sets.push(s); } }
    this.sets = Int32Array.from(sets); this.k = sets.length; this.cliques = this.sets.map(s => this.maxima(s));
  }
  maxima(s) { for (let i = this.n - 1; i >= 0; i--) if (s >> i & 1) s &= ~(this.down[i] ^ 1 << i); return s; }
  close(s) { return members(s).reduce((a, j) => a | this.down[j], 0); }                          // a set of points and everything below them
  rank(s) { let a = 0, b = this.k - 1; while (a < b) { const m = a + b >> 1; if (this.sets[m] < s) a = m + 1; else b = m; } need(this.sets[a] === s, 'number of a set'); return a + 1; }
  // Switch one point of an open set, or one vertex of its clique. Both return an open set.
  flip(s, j) { return s >> j & 1 ? s & ~this.up[j] : s | this.down[j]; }
  flipClique(s, j) { const c = this.maxima(s); return this.close(c >> j & 1 ? c ^ 1 << j : c & ~(this.up[j] | this.down[j]) | 1 << j); }
}

// ==== The opening. String n is as long as the number of points in a recorded example with exactly n open sets.
// Upper strings: open sets. Lower strings: the cliques of the graph of the same example, equally many on equally many points.
const DX = .024, UNIT = .045, X = n => (n - GAP) * DX;
export class Strings extends Scene {
  build() {
    this.count = CAPACITY; const out = new Cloud(), L = new Strokes(), tone = n => mix(C.sky, C.teal, .55 + .45 * M.orderSize(n) / 16);
    for (let n = 1; n < GAP; n++) {
      const h = M.orderSize(n) * UNIT, x = X(n), c = tone(n); out.put(n, x, h, 0, .0115, c, 1.2); out.put(COUNT + n, x, -h, 0, .0115, c, 1.2);
      if (h) L.seg([x, 0, 0], [x, h, 0], c, .72, 1.1, 0, 0, .93).seg([x, 0, 0], [x, -h, 0], c, .72, 1.1, 0, 0, .93);
    }
    for (let n = GAP; n < COUNT; n++) out.put(n, X(n), 0, 0, 0, C.dim, 0);                       // nothing is claimed beyond the gap
    this.adopt(out); this.world.setLines('first-gap-strings', L.data);
    const top = 17 * UNIT; this.world.setLines('first-gap-missing', new Strokes().seg([0, 0, 0], [0, top, 0], C.gold, .62, 1.4, 0, 13).seg([0, 0, 0], [0, -top, 0], C.gold, .62, 1.4, 0, 13).data);
    this.world.setLines('first-gap-seventeen', new Strokes().seg([0, 0, 0], [0, top, 0], C.gold, 1, 2.8, 1).seg([0, 0, 0], [0, -top, 0], C.gold, 1, 2.8, 1).data);
    this.crown = -1; this.number(this.n);
  }
  number(n) {
    const {cloud} = this, put = (m, c) => { if (m > 0 && m < GAP) for (const i of [m, COUNT + m]) cloud.tint(i, c ?? mix(C.sky, C.teal, .55 + .45 * M.orderSize(m) / 16), 1.2, c ? .019 : .0115); };
    put(this.n); this.n = n; put(n, C.white); const L = new Strokes();
    if (n < GAP) { const h = M.orderSize(n) * UNIT; L.seg([X(n), 0, 0], [X(n), h, 0], C.white, 1, 2, 0, 0, .3).seg([X(n), 0, 0], [X(n), -h, 0], C.white, 1, 2, 0, 0, .3); }
    this.world.setLines('first-gap-you', L.data); this.send(3, 128);
  }
  at(p) {
    this.p = p; const e = smooth((p - .62) / .26); if (e === this.crown) return; this.crown = e;
    for (const [i, s] of [[GAP, 1], [COUNT + GAP, -1]]) this.cloud.put(i, 0, s * 17 * UNIT * smooth(e), 0, .034 * smooth(e * 3), C.gold, 2.4 * smooth(e * 3)); this.send(3, 128);
  }
  pose(p, v) {
    const e = smooth(p), t = v.tall;
    return {yaw: lerp(t ? 1.36 : 1.2, t ? 1.02 : .86, e), pitch: lerp(.05, .03, e), dist: lerp(3.45, 3.3, e) * (t ? 1.1 : 1 + .58 * max(0, 1.78 - v.asp)), tx: lerp(-.35, -.25, e), ty: .02, fov: FOV};
  }
  look() { return {lines: [{name: 'first-gap-strings', alpha: 1, thin: 2.8}, {name: 'first-gap-missing', alpha: 1 - this.crown}, {name: 'first-gap-seventeen', alpha: this.crown > 0 ? 1 : 0, draw: this.crown, step: 1}, {name: 'first-gap-you', alpha: 1}], fog: lerp(.004, .02, smooth(this.p)), blur: 1.3, glow: .2, shadeText: 1.05, mark: this.n >= GAP ? this.n : -1}; }
  tags(p) {
    const n = this.n, out = [{key: 'gap', cls: 'gold loud', text: '6,911', at: [0, 0, 0]}, {key: 'open', cls: 'side list', text: 'open sets', at: [0, 9.5 * UNIT, 0]}, {key: 'clique', cls: 'side list', text: 'cliques', at: [0, -9.5 * UNIT, 0]}];
    if (n < GAP) out.push({key: 'you', cls: 'you', text: fmt(n), at: [X(n), M.orderSize(n) * UNIT + .04, 0]});
    if (this.crown > .96) out.push({key: 'top', cls: 'side gold', text: '17 points', at: [.03, 17 * UNIT, 0]});
    return spread(this, out);
  }
  tell(i) {
    if (i < 1) return ''; const low = i >= COUNT, n = low ? i - COUNT : i; if (n === GAP) return `6,911 ${low ? 'cliques need a seventeenth vertex' : 'open sets need a seventeenth point'}`; if (n > GAP) return `${fmt(n)} · beyond the first gap, nothing claimed here`;
    const s = M.orderSize(n); return `${fmt(n)} ${low ? n === 1 ? 'clique' : 'cliques' : n === 1 ? 'open set' : 'open sets'} · an example on ${s} ${s === 1 ? low ? 'vertex' : 'point' : low ? 'vertices' : 'points'}`;
  }
}

// ==== One order with all of its open sets
// The points stand on rings, lower points on the lowest ring. Inside hangs one light for each open set: it starts at the empty set
// and moves one step up, and toward the point, for every point it contains. In the clique graph it does the same for the points of its clique.
const LOW = -.8, TALL = 1.5, WIDE = .5, SPOTS = 17;
export const SAMPLE = 1 << 3 | 1 << 8 | 1 << 11 | 1 << 13;                                          // the four gold points of step 1
function arrange(P) {
  const {n, covers} = P, level = []; for (let j = 0; j < n; j++) level[j] = 1 + max(-1, ...members(covers[j]).map(i => level[i]));
  const special = P.k === GAP || P.k === GAP - 1; if (special) level[15] = 1;                    // the fifth added point stands with the other four
  const rings = []; for (let j = 0; j < n; j++) (rings[level[j]] ??= []).push(j);
  const top = n > 1 && P.down[n - 1] === 2 ** n - 1 ? n - 1 : -1, tiers = rings.length - (top >= 0 ? 1 : 0);
  // Turn and reorder the rings until the lines are short.
  const a = new Float64Array(n), links = covers.flatMap((c, j) => j === top ? [] : members(c).map(i => [i, j]));
  const cost = () => links.reduce((s, [i, j]) => s + 1 - cos(a[i] - a[j]), 0);
  const seat = (r, turn) => rings[r].forEach((j, i) => a[j] = turn + TAU * i / rings[r].length);
  if (special) rings[0] = [0, 1, 2, 9, 10, 3, 4, 5, 8, 6, 7], rings[1] = [11, 12, 14, 13, 15];
  rings.forEach((_, r) => seat(r, 0));
  const settle = r => { let best = 1e9, at = 0; for (let i = 0; i < 72; i++) { seat(r, TAU * i / 72); const c = cost(); if (c < best - 1e-9) { best = c; at = i; } } seat(r, TAU * at / 72); return best; };
  for (let round = 0; round < 5; round++) { let moved = false; for (let r = 0; r < tiers; r++) {
    let now = r || rings[r].length > 1 ? settle(r) : cost(); if (special) continue; const R = rings[r];
    for (let x = 0; x < R.length; x++) for (let y = x + 1; y < R.length; y++) { const t = a[R[x]]; a[R[x]] = a[R[y]]; a[R[y]] = t; const c = cost(); if (c < now - 1e-9) { now = c; [R[x], R[y]] = [R[y], R[x]]; moved = true; } else { a[R[y]] = a[R[x]]; a[R[x]] = t; } }
  } if (!moved && round) break; }
  const radius = r => tiers < 2 ? 1 : lerp(1.02, tiers < 3 ? .66 : .5, r / (tiers - 1)), height = r => tiers < 2 ? -.1 : lerp(-.52, .34, r / (tiers - 1));
  P.top = top; P.level = level; P.angle = a;
  P.place = level.map((r, j) => j === top ? [0, 1.02, 0] : n === 1 ? [0, -.1, 0] : [radius(r) * sin(a[j]), height(r), radius(r) * cos(a[j])]);
  // The step of each point. Slightly different lengths keep every open set at a place of its own.
  const step = level.map((_, j) => j === top || n === 1 ? [0, 0] : [sin(a[j]) * (1 + .17 * sin(j * 2.4 + .7)), cos(a[j]) * (1 + .17 * sin(j * 2.4 + .7))]), m = step.length - (top >= 0 ? 1 : 0) || 1, sum = step.reduce((s, q) => [s[0] + q[0], s[1] + q[1]], [0, 0]);
  step.forEach((q, j) => { if (j !== top && m > 1) { q[0] -= sum[0] / m; q[1] -= sum[1] / m; } });
  const walk = s => { let x = 0, z = 0; for (let j = 0; s >> j; j++) if (s >> j & 1) { x += step[j][0]; z += step[j][1]; } return [x, z]; };
  let far = 1e-9; for (const s of P.sets) { const [x, z] = walk(s); far = max(far, hypot(x, z)); }
  const scale = WIDE / far * (n > 1 ? 1 : 0), rise = TALL / (P.k === GAP - 1 ? 17 : max(1, n)); P.step = step.map(q => [q[0] * scale, rise, q[1] * scale]);
  const lay = masks => { const out = new Float32Array(3 * P.k + 3); masks.forEach((s, i) => { let y = LOW, x = 0, z = 0; for (let j = 0; s >> j; j++) if (s >> j & 1) { x += P.step[j][0]; y += rise; z += P.step[j][2]; } out.set([x, y, z], 3 * i + 3); }); return out; };
  P.home = [lay(P.sets), lay(P.cliques)];
  P.dot = .0082 * min(4.2, (GAP / P.k) ** .24);
  // For small counts every step from one open set to the next is drawn as a line, too.
  P.links = [[], []]; if (P.k <= 420) for (const [q, masks] of [P.sets, P.cliques].entries()) { const at = new Map(); masks.forEach((s, i) => at.set(s, i + 1)); masks.forEach((s, i) => { for (let j = 0; j < n; j++) if (!(s >> j & 1) && at.has(s | 1 << j)) P.links[q].push(i + 1, at.get(s | 1 << j)); }); }
  return P;
}
const kept = new Map();
export function order(down) { const key = down.join(); if (!kept.has(key)) { if (kept.size > 24) kept.delete(kept.keys().next().value); kept.set(key, arrange(new Order16(down))); } return kept.get(key); }

export class Lantern extends Scene {
  build() {
    this.count = CAPACITY; this.adopt(new Cloud()); this.spot = new Float32Array(3 * COUNT); this.lit = new Float32Array(COUNT); this.on = new Float32Array(COUNT); this.ball = new Float32Array(3 * SPOTS); this.tone = new Float32Array(3 * SPOTS);
    this.turn = 0; this.want = 0; this.fade = 1; this.near = -1; this.bench = [M.order17, GAP, 0]; const P = order(FULL16); this.example = [FULL16, P.rank(P.close(SAMPLE)), 0]; this.show(...this.bench, true);
  }
  number(n) { this.n = n; this.dirty = true; }
  get set() { return this.P.sets[this.rank - 1]; }
  get clique() { return this.P.cliques[this.rank - 1]; }
  // Another order, another open set, or the other way of looking at it.
  show(down, rank, clique = this.want, now = false) {
    const P = order(down); need(rank >= 1 && rank <= P.k, 'number of a set');
    if (P !== this.P) { this.past = this.P && !now ? {k: this.P.k, n: this.P.n, spot: this.spot.slice(), ball: this.ball.slice()} : null; this.P = P; this.fade = this.past ? 0 : 1; }
    this.rank = rank; this.want = clique; if (now) this.turn = clique; this.told = ''; this.dirty = this.redraw = true; if (now) this.step(0, true);
  }
  // The explorer keeps its own order and set. The proof always starts with the same example.
  bring(...state) { this.bench = state; if (this.variant === 'lab') this.show(...state); }
  turnTo(rank, clique) { this.scrub = false; this.show(this.P.down, rank, clique); }
  at(p, variant) {
    this.p = p; const first = !this.variant && variant; if (variant && (variant !== this.variant || this.scrub === true)) { this.variant = variant; this.scrub = undefined; this.show(...variant === 'lab' ? this.bench : this.example, !!first); }
    if (variant === 'two' && this.scrub !== false) { const c = p > .3 && p < .78 ? 1 : 0; if (c !== this.want) { this.want = c; this.dirty = true; } }
  }
  step(dt, now) {
    const {P} = this; let busy = false; const go = (v, to, rate) => { const d = to - v; if (abs(d) < .003) return to; busy = true; return v + d * (now ? 1 : 1 - exp(-dt * rate)); };
    if (this.fade < 1) { this.fade = now ? 1 : min(1, this.fade + dt / 1.05); busy = true; }
    if (this.turn !== this.want) { const d = this.want - this.turn; this.turn = now ? this.want : this.turn + clamp(d, -dt / 1.25, dt / 1.25); busy = true; }
    const S = this.set, Q = this.clique, e = this.turn > .5;
    for (let j = 0; j < SPOTS; j++) { const has = j < P.n; this.tone[j * 3] = go(this.tone[j * 3], has && S >> j & 1 ? 1 : 0, 9); this.tone[j * 3 + 1] = go(this.tone[j * 3 + 1], has && Q >> j & 1 ? 1 : 0, 9); this.tone[j * 3 + 2] = go(this.tone[j * 3 + 2], j === this.near ? 1 : 0, 12); }
    const top = max(P.k, this.past && this.fade < 1 ? this.past.k : 0), masks = e ? P.cliques : P.sets, whole = e ? Q : S, near = this.near;
    for (let i = 1; i <= top; i++) { const m = i <= P.k ? masks[i - 1] : 0, inside = i <= P.k && (near >= 0 ? m >> near & 1 : (m & ~whole) === 0); this.lit[i] = go(this.lit[i], inside ? 1 : 0, 8); this.on[i] = go(this.on[i], i <= P.k ? 1 : 0, 6); }
    if (busy) this.dirty = this.redraw = true; return busy;
  }
  hot(i) { const j = i >= COUNT && i < COUNT + this.P.n ? i - COUNT : -1; if (j !== this.near) { this.near = j; this.dirty = true; } }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {P, past, cloud} = this, {pos: A, col: K} = cloud, e = smooth(this.turn), f = smooth(this.fade), [U, V] = P.home, top = max(P.k, past?.k ?? 0), big = this.act?.view.tall ? 1.5 : 1, calm = min(1, (2600 / P.k) ** .42);
    for (let i = 1; i <= top; i++) {
      const o = i * 3, q = i * 4; if (i <= P.k) for (let x = 0; x < 3; x++) { const to = U[o + x] + (V[o + x] - U[o + x]) * e; this.spot[o + x] = past && f < 1 && i <= past.k ? past.spot[o + x] + (to - past.spot[o + x]) * f : to; }
      A[q] = this.spot[o]; A[q + 1] = this.spot[o + 1]; A[q + 2] = this.spot[o + 2]; const lit = this.lit[i], on = this.on[i], me = i === this.rank;
      A[q + 3] = me ? max(.024, P.dot * 1.5) * big : P.dot * (1 + .3 * lit) * on; const t = clamp((this.spot[o + 1] - LOW) / TALL, 0, 1);
      paint(K, q, me ? C.gold : mix(mix(C.deep, C.blue, t), C.teal, .35 + .65 * lit), me ? 2.4 : (.3 + .62 * lit * calm) * on);
    }
    for (let i = top + 1; i < COUNT; i++) if (A[i * 4 + 3]) A[i * 4 + 3] = K[i * 4 + 3] = 0;
    for (let j = 0; j < SPOTS; j++) {
      const q = (COUNT + j) * 4, has = j < P.n, had = past && j < past.n, to = has ? P.place[j] : [0, 1.02, 0], from = had ? [past.ball[j * 3], past.ball[j * 3 + 1], past.ball[j * 3 + 2]] : [to[0], to[1] + .5, to[2]], on = has ? had || !past ? 1 : f : had ? 1 - f : 0;
      for (let x = 0; x < 3; x++) A[q + x] = this.ball[j * 3 + x] = has ? past ? lerp(from[x], to[x], f) : to[x] : this.ball[j * 3 + x];
      const s = this.tone[j * 3], g = this.tone[j * 3 + 1], h = this.tone[j * 3 + 2], below = s * (1 - g) * (1 - e);          // in the clique graph only the clique is lit
      A[q + 3] = (.05 + .014 * g + .006 * below + .012 * h) * big * on; paint(K, q, mix(mix(C.dim, C.teal, below), C.gold, g), (.75 + .75 * below + 1.15 * g + .4 * h) * on);
    }
    if (this.redraw) { this.redraw = false; this.strokes(e); } this.send(3, 128);
  }
  strokes(e) {
    const {P, world} = this, S = this.set, Q = this.clique, at = j => [this.ball[j * 3], this.ball[j * 3 + 1], this.ball[j * 3 + 2]], spot = i => [this.spot[i * 3], this.spot[i * 3 + 1], this.spot[i * 3 + 2]];
    const reach = (a, b, L, ...rest) => { const d = hypot(b[0] - a[0], b[1] - a[1], b[2] - a[2]), t = d ? .034 / d : 0; L.seg(mix(a, b, t), mix(b, a, t), ...rest); };
    const below = new Strokes(), pairs = new Strokes(), thread = new Strokes(), web = new Strokes();
    for (let j = 0; j < P.n; j++) for (const i of members(P.covers[j])) { const on = S >> j & 1, gold = j === P.top && on; reach(at(i), at(j), below, gold ? C.gold : on ? C.teal : C.dim, on ? .85 : .62, on ? 1.7 : 1.2); }
    for (let j = 0; j < P.n; j++) for (let i = 0; i < j; i++) if (!(P.down[j] >> i & 1)) { const on = Q >> i & 1 && Q >> j & 1; reach(at(i), at(j), pairs, on ? C.gold : C.dim, on ? 1 : .34, on ? 2.1 : 1); }
    let q = [0, LOW, 0], gone = 0; const all = size(S); for (const j of members(S)) { const w = Q >> j & 1 ? 1 : 1 - e, d = P.step[j], b = [q[0] + d[0] * w, q[1] + d[1] * w, q[2] + d[2] * w]; thread.seg(q, b, C.gold, .8, 1.5, gone++ / all); q = b; }
    P.links.forEach((ends, m) => { const a = m ? e : 1 - e; if (a > .02) for (let i = 0; i < ends.length; i += 2) { const w = min(this.lit[ends[i]], this.lit[ends[i + 1]]); web.seg(spot(ends[i]), spot(ends[i + 1]), mix(C.blue, C.teal, w), (.34 + .3 * w) * a / (1 + P.k / 190), 1 + .4 * w); } });
    world.setLines('first-gap-below', below.data); world.setLines('first-gap-pairs', pairs.data); world.setLines('first-gap-thread', thread.data); world.setLines('first-gap-web', web.data);
  }
  pose(p, v, variant) {
    const e = smooth(this.turn), w = v.tall ? 1.1 : 1, yaw = variant === 'two' ? lerp(-.5, .55, p) : lerp(-.42, .1, smooth(p));
    return {yaw, pitch: lerp(.17, 1.22, e), dist: lerp(fit((variant === 'two' ? 1.3 : 1.22) * w, 1.14, v), fit(1.18 * w, 1.16, v), e), ty: lerp(.1, -.1, e), fov: FOV};
  }
  look() { const e = smooth(this.turn), f = this.fade < 1 ? smooth(this.fade) : 1; return {lines: [{name: 'first-gap-below', alpha: (1 - e) * f}, {name: 'first-gap-pairs', alpha: e * f}, {name: 'first-gap-thread', alpha: .9}, {name: 'first-gap-web', alpha: f}], blur: 1.8, fog: .1, glow: .2, gain: 1, mark: this.n <= this.P.k ? this.n : -1, markGrow: 2.4}; }
  tags(p, variant) {
    const {P} = this, few = this.act?.view.tall, S = this.set, Q = this.clique, clique = this.want, out = [], e = smooth(this.turn), beside = j => { const [x, y, z] = this.ball.subarray(j * 3), r = hypot(x, z), q = .095 * e; return r > .05 ? [x + x / r * q, y - .075 * (1 - e), z + z / r * q] : [x, y - .075 * (1 - e), z + q]; };
    if (this.n <= P.k && this.n !== this.rank) out.push({key: 'you', cls: 'you', text: fmt(this.n), at: [this.spot[this.n * 3], this.spot[this.n * 3 + 1], this.spot[this.n * 3 + 2]]});
    for (let j = P.n - 1; j >= 0; j--) { const gold = Q >> j & 1, teal = !clique && S >> j & 1; if (!few || gold) out.push({key: 'p' + j, cls: 'tick spot soft' + (gold ? ' gold' : teal ? ' teal' : ''), text: String(j), at: beside(j), first: gold}); }
    return spread(this, out.sort((a, b) => !!b.first - !!a.first));
  }
  tell(i) {
    const {P} = this; if (i < 1) return ''; const word = this.want ? 'Clique' : 'Open set';
    if (i < COUNT) { if (i > P.k) return ''; const m = (this.want ? P.cliques : P.sets)[i - 1], s = size(m); return `${word} ${fmt(i)} of ${fmt(P.k)} · ${s ? `${s} ${s === 1 ? 'point' : 'points'}` : 'empty'}`; }
    const j = i - COUNT, under = members(P.covers[j]), masks = this.want ? P.cliques : P.sets; let c = 0; for (const m of masks) c += m >> j & 1;
    return `Point ${j} · ${under.length ? 'directly above ' + list(under) : 'nothing below it'} · in ${fmt(c)} of ${fmt(P.k)} ${this.want ? 'cliques' : 'open sets'}`;
  }
}

// ==== From 6,910 to 6,911. One block for each choice of the five added points.
// Points below a chosen one are forced. The r free points that remain give a block of 2^r open sets.
export const LOWER = [1543, 1592, 192, 1280, 0], ALL11 = 2047;
export const free = (D, S) => 11 - size(D.reduce((u, d, i) => S >> i & 1 ? u | d : u, 0));
export const total = D => { let k = 0; for (let S = 0; S < 32; S++) k += 2 ** free(D, S); return k; };
need(total(LOWER) === GAP - 1, 'the 32 blocks add up to 6,910');
{ const t = Array(12).fill(0); for (let S = 0; S < 32; S++) t[free(LOWER, S)]++; need(t.join() === '2,2,2,6,4,4,4,2,0,4,0,2', 'the table on page 2'); }
// Width, height and depth of a block of 2^r lights, as exponents. Up to 64 lights lie flat.
const CELL = .043, ROOM = .13, SHAPE = [[0, 0, 0], [1, 0, 0], [1, 0, 1], [2, 0, 1], [2, 0, 2], [3, 0, 2], [4, 0, 2], [3, 2, 2], [3, 2, 3], [3, 3, 3], [4, 3, 3], [4, 3, 4]];
need(SHAPE.every((q, r) => q[0] + q[1] + q[2] === r), 'shape of a block');
export class Blocks extends Scene {
  build() {
    this.count = CAPACITY; this.adopt(new Cloud()); this.start = new Float32Array(3 * CAPACITY); this.goal = new Float32Array(3 * CAPACITY); this.owner = new Uint8Array(CAPACITY); this.glow = new Float32Array(32); this.fade = 1; this.lift = 0; this.crown = 0; this.pick = -1; this.front = 0;
    this.lower = [...LOWER]; this.lay(); this.past = this.size; this.goal.forEach((v, i) => this.start[i] = v);
  }
  // Rows for points 11 and 12, columns for 13 and 14, and two floors for point 15.
  lay() {
    const D = this.lower, r = this.r = Array.from({length: 32}, (_, S) => free(D, S)); this.sum = r.reduce((s, q) => s + 2 ** q, 0);
    this.per = this.sum > CAPACITY - 8 ? 4 : 1; const lights = r.map(q => this.per > 1 ? max(0, q - 2) : q), half = S => SHAPE[lights[S]].map(q => (2 ** q - 1) * CELL / 2), wide = [0, 0, 0, 0], deep = [0, 0, 0, 0], high = [0, 0];
    for (let S = 0; S < 32; S++) { const [x, y, z] = half(S); wide[S >> 2 & 3] = max(wide[S >> 2 & 3], x); deep[S & 3] = max(deep[S & 3], z); high[S >> 4] = max(high[S >> 4], 2 * y); }
    const run = a => { const all = a.reduce((s, h) => s + 2 * h + CELL + ROOM, -ROOM); let at = -all / 2; return a.map(h => { const m = at + h + CELL / 2; at += 2 * h + CELL + ROOM; return m; }); }, xs = run(wide), zs = run(deep);
    this.size = [max(...xs) + wide[3] + CELL, max(...zs) + deep[3] + CELL, high[0], high[1]]; this.mid = Array.from({length: 32}, (_, S) => [xs[S >> 2 & 3], zs[S & 3], ...half(S)]); let at = 1;
    for (let S = 0; S < 32; S++) {
      const [a, , c] = SHAPE[lights[S]], [cx, cz, hx, , hz] = this.mid[S], n = 2 ** lights[S];
      for (let i = 0; i < n; i++, at++) { const o = at * 3; this.owner[at] = S; this.goal[o] = cx - hx + (i & 2 ** a - 1) * CELL; this.goal[o + 2] = cz - hz + (i >> a & 2 ** c - 1) * CELL; this.goal[o + 1] = (i >> a + c) * CELL; }
    }
    this.last = at; this.dirty = true;                                                             // light number at is the whole space, once a greatest point is there
  }
  // The visitor changes one entry: point 11 + i above lower point j, or not.
  change(D, top) { this.scrub = false; this.top = top; if (D.join() === this.lower.join() && this.front === 32) return; const {pos} = this.cloud; for (let i = 1; i < CAPACITY; i++) { this.start[i * 3] = pos[i * 4]; this.start[i * 3 + 1] = pos[i * 4 + 1]; this.start[i * 3 + 2] = pos[i * 4 + 2]; } this.past = this.room; this.lower = D; this.fade = 0; this.lay(); this.front = 32; this.up = 1; }
  number(n) { this.n = n; this.dirty = true; }
  at(p) {
    this.p = p; if (this.scrub === false) return; if (this.lower.some((d, i) => d !== LOWER[i])) { this.lower = [...LOWER]; this.fade = 1; this.lay(); }
    this.front = clamp((p - .05) / .4, 0, 1) * 16; this.up = smooth((p - .5) / .18); this.crowned = smooth((p - .76) / .14); this.dirty = true;
  }
  get room() { const f = smooth(this.fade); return this.size.map((q, i) => lerp(this.past[i], q, f)); }
  get counted() { let k = 0; const f = floor(this.front + 1e-6); for (let S = 0; S < min(16, f); S++) k += 2 ** this.r[S]; if (this.up > .5) for (let S = 16; S < 32; S++) k += 2 ** this.r[S]; return k + (this.crowned > .5 ? 1 : 0); }
  get current() { const f = floor(this.front + 1e-6); return this.pick >= 0 ? this.pick : f > 0 && f < 16 ? f - 1 : -1; }
  step(dt, now) {
    let busy = false; if (this.fade < 1) { this.fade = now ? 1 : min(1, this.fade + dt / .8); busy = true; }
    if (this.scrub === false) { const d = (this.top ? 1 : 0) - this.crowned; if (d) { this.crowned = now || abs(d) < .01 ? this.crowned + d : this.crowned + d * (1 - exp(-dt * 6)); busy = true; } }
    for (let S = 0; S < 32; S++) { const to = (S < 16 ? S < this.front - .001 : this.up > .02) ? S === this.current ? 1.45 : 1 : 0, d = to - this.glow[S]; if (abs(d) > .004) { this.glow[S] += d * (now ? 1 : 1 - exp(-dt * 7)); busy = true; } else this.glow[S] = to; }
    if (busy) this.dirty = true; return busy;
  }
  floor(S) { return S < 16 ? -.78 : lerp(-.78, .02, this.up); }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: A, col: K} = this.cloud, f = smooth(this.fade), {goal, start} = this;
    for (let i = 1; i < this.last; i++) { const S = this.owner[i], o = i * 3, q = i * 4, g = this.glow[S], y = goal[o + 1] + this.floor(S); A[q] = lerp(start[o], goal[o], f); A[q + 1] = f < 1 ? lerp(start[o + 1], y, f) : y; A[q + 2] = lerp(start[o + 2], goal[o + 2], f); A[q + 3] = .0078 + .0018 * min(1, g); paint(K, q, mix(mix(C.deep, C.blue, .6), C.teal, min(1, g)), .3 + .62 * g); }
    const e = this.crowned, q = this.last * 4; A[q] = 0; A[q + 1] = lerp(1.5, .86, e); A[q + 2] = 0; A[q + 3] = .034 * min(1, e * 4); paint(K, q, C.gold, 2.6 * min(1, e * 4));
    for (let i = this.last + 1; i < CAPACITY; i++) if (A[i * 4 + 3]) A[i * 4 + 3] = K[i * 4 + 3] = 0; this.send(3, 128);
  }
  pose(p, v) {
    const e = smooth(p), u = this.up, [w, d, h0, h1] = this.room, q = {yaw: lerp(-.62, -.3, e), pitch: lerp(.62, .34, e), ty: lerp(-.6, .06, u), fov: FOV}, top = lerp(h0 - .7, max(h1 + .1, .98), u);
    return {...q, dist: frame([-w, w].flatMap(x => [-d, d].flatMap(z => [[x, -.8, z], [x, lerp(h0 - .7, h1 + .1, u), z]])).concat([[0, top, 0]]), q, v) * 1.03};
  }
  look() { return {blur: 1.8, fog: .1, glow: .19, gain: 1.05, mark: this.per === 1 && this.n < this.last ? this.n : -1, markGrow: 2.6}; }
  tags() {
    const few = this.act?.view.tall, out = [], crowd = this.r.filter(r => r > 6).length > 12;
    for (let S = 0; S < 32; S++) { const r = this.r[S], [x, z, , hy, hz] = this.mid[S]; if (this.glow[S] < .5 || r < 7 || crowd || (S > 15 && this.up < .9) || (few && S > 15)) continue; out.push({key: 'b' + S, cls: S === this.pick ? 'gold' : 'teal small', text: fmt(2 ** r), at: [x, this.floor(S) + 2 * hy + .02, z - hz]}); }
    if (this.crowned > .6) out.unshift({key: 'one', cls: 'gold name', text: '+1', at: [0, .9, 0]});
    return spread(this, out);
  }
  tell(i) { if (i < 1 || i > this.last) return ''; if (i === this.last) return 'The whole space, the only open set with the greatest point'; const S = this.owner[i], on = members(S).map(j => j + 11); return `${on.length ? `With ${list(on)}` : 'None of the five added points'} · ${this.r[S]} free · ${fmt(2 ** this.r[S])} open sets`; }
}

// ==== Why 16 points fall short. One axis for the whole search: the height of a light is a number of independent sets, the gold level is 6,911.
// First 16,384 lights for the 1,919,646 matrices, each at the upper bound of one of them. Then one light for each pair that comes within 7 of 6,911.
export const SEARCH = [{t: 4, all: 7389, upper: 2851, exact: 215, pairs: 13760}, {t: 5, all: 44360, upper: 3362, exact: 711, pairs: 728064}, {t: 6, all: 878680, upper: 416, exact: 276, pairs: 9043968}, {t: 7, all: 989217, upper: 0, exact: 0, pairs: 0}];
export const MATRICES = SEARCH.reduce((s, h) => s + h.all, 0), PAIRS = SEARCH.reduce((s, h) => s + h.pairs, 0), LEFT = [SEARCH.reduce((s, h) => s + h.upper, 0), SEARCH.reduce((s, h) => s + h.exact, 0)];
need(MATRICES === 1919646 && PAIRS === 9785792 && LEFT.join() === '6629,1202' && SEARCH.every(h => h.pairs === h.exact * 2 ** (h.t * (h.t - 1) / 2)), 'the table of the exclusion');
export const PER = MATRICES / COUNT, SPAN = 7, hits = k => NEAR[k].reduce((s, n) => s + n, 0);
need(hits(GAP) === 0 && HEIGHTS.reduce((s, z) => s + z.h.length, 0) === COUNT && HEIGHTS.every((z, i) => z.h.filter(k => k >= GAP).length === Math.round(SEARCH[i].upper / PER) && z.passed.length === Math.round(SEARCH[i].exact / PER)), 'lights of the search');
const AXIS = [1 / 2900, .128], SPIRE = .0056, PLATE = .58, SEED = .0136;
export class Search extends Scene {
  build() {
    this.count = CAPACITY; this.adopt(new Cloud()); this.zone = new Uint8Array(CAPACITY); this.value = new Float32Array(CAPACITY); this.fate = new Uint8Array(COUNT); this.foot = new Float32Array(2 * CAPACITY); this.from = new Uint16Array(CAPACITY); this.late = new Float32Array(CAPACITY);
    const wide = HEIGHTS.map(z => SPIRE * sqrt(z.h.length)), all = wide.reduce((s, r) => s + 2 * r, 3 * .14); let at = 0, x = -all / 2;
    this.rows = HEIGHTS.map(({t, h, passed}, z) => {
      const first = at, r = wide[z], cx = x + r; x += 2 * r + .14; h.forEach((k, i) => { const a = i * TURN, q = SPIRE * sqrt(i + .5), m = at++; this.zone[m] = z; this.value[m] = k; this.fate[m] = k < GAP ? 0 : passed.includes(i) ? 2 : 1; this.foot[m * 2] = cx + q * cos(a); this.foot[m * 2 + 1] = q * sin(a); this.late[m] = m * .6180339887 % 1; });
      return {t, x: cx, r, low: h.at(-1), first, passed: passed.map(i => first + i)};
    });
    this.wide = all / 2; this.floors = [];
    for (let k = GAP - SPAN; k <= GAP + SPAN; k++) { let i = 0; this.floors.push(k); NEAR[k].forEach((n, z) => { for (let j = 0; j < n; j++, i++, at++) { const a = i * TURN, q = SEED * sqrt(i + .5); this.zone[at] = z; this.value[at] = k; this.foot[at * 2] = q * cos(a); this.foot[at * 2 + 1] = q * sin(a); this.from[at] = this.rows[z].passed[j % this.rows[z].passed.length]; this.late[at] = at * .6180339887 % 1; } }); }
    this.last = at; this.only = -1; this.seen = -1; const {pos: A} = this.cloud, low = mix(C.deep, C.blue, .75); this.tone = new Float32Array(3 * COUNT);
    for (let m = 0; m < COUNT; m++) { const k = this.value[m]; A[m * 4] = this.foot[m * 2]; A[m * 4 + 1] = (k - GAP) * AXIS[0]; A[m * 4 + 2] = this.foot[m * 2 + 1]; this.tone.set(mix(low, C.aqua, clamp((k - 2339) / 5000, 0, 1)), m * 3); }
    this.at(0);
  }
  at(p) { this.p = p; if (p === this.seen) return; this.seen = p; this.dirty = true; }
  choose(z) { this.only = z === this.only ? -1 : z; this.dirty = true; }
  get stage() { const {p} = this; return p < .06 ? 0 : p < .36 ? 1 : p < .5 ? 2 : p < .72 ? 3 : 4; }
  // The axis is stretched at the end, so that every count near 6,911 gets a floor of its own.
  get unit() { return lerp(...AXIS, smooth((this.p - .66) / .24)); }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: A, col: K} = this.cloud, {p, only, unit, foot, value, zone, fate, late, tone} = this, u = clamp((p - .05) / .29, 0, 1), level = 2300 + 4611 * u ** 1.6, here = 1 - smooth((p - .61) / .07), big = this.act?.view.tall ? 1.35 : 1, seen = u < 1 ? 0 : smooth((p - .34) / .04), {white, dim: grey, orange, aqua, sky} = C;
    // The lights of the matrices keep their places. Only size and color change, and nothing at all once they are gone.
    if (here || this.dark !== 0) for (let m = 0; m < COUNT; m++) {
      const q = m * 4, f = fate[m], bright = f ? seen : 0, out = !f ? clamp((level - value[m]) / 260, 0, 1) : f < 2 ? smooth((p - .4 - .06 * late[m]) / .05) : 0, flash = out > 0 && out < 1 ? sin(Math.PI * out) : 0, dim = only >= 0 && zone[m] !== only ? .3 : 1;
      for (let c = 0; c < 3; c++) { let v = tone[m * 3 + c]; v += (white[c] - v) * bright * .25; v += (grey[c] - v) * out; v += (orange[c] - v) * flash; K[q + c] = v * 255; }
      K[q + 3] = min(255, (lerp(.62 + .7 * bright, .17, out) + 1.2 * flash) * dim * here * 63.75); A[q + 3] = (.0086 + .0085 * bright * (1 - out) + .005 * flash) * here * big;
    }
    this.dark = here;
    for (let i = COUNT; i < this.last; i++) {
      const q = i * 4, m = this.from[i], d = value[i] - GAP, e = smooth((p - .5 - .08 * late[i]) / .085), y = d * unit, off = clamp((abs(y) - .008) / .1, 0, 1), dim = only >= 0 && zone[i] !== only ? .16 : 1, r = 1 + .25 * sin(Math.PI * e);
      A[q] = lerp(foot[m * 2], foot[i * 2], e) * r; A[q + 1] = lerp((value[m] - GAP) * AXIS[0], y, e) + .16 * sin(Math.PI * e); A[q + 2] = lerp(foot[m * 2 + 1], foot[i * 2 + 1], e) * r;
      const s = sin(Math.PI * off), on = min(1, e * 6); for (let c = 0; c < 3; c++) { let v = aqua[c]; v += (sky[c] - v) * off; v += (orange[c] - v) * s * .9; K[q + c] = v * 255; }
      A[q + 3] = .0104 * on * big; K[q + 3] = min(255, on * (.95 + .8 * s) * dim * 63.75);
    }
    this.rings(smooth((p - .5) / .14)); this.send(3, 128);
  }
  rings(e) {
    const key = [e, this.unit, smooth((this.p - .7) / .12)].join(); if (key === this.drawn) return; this.drawn = key;
    const L = new Strokes(), G = new Strokes(), oval = (S, rx, rz, y, c, a, w) => S.path(Array.from({length: 96}, (_, i) => [rx * cos(TAU * i / 96), y, rz * sin(TAU * i / 96)]), c, a, w, true), {unit} = this, open = smooth((this.p - .7) / .12);
    if (open > 0) for (const k of this.floors) if (k !== GAP) oval(L, PLATE, PLATE, (k - GAP) * unit, C.dim, .55 * open, 1);
    oval(G, lerp(this.wide + .12, PLATE, e), lerp(.66, PLATE, e), 0, C.gold, 1, lerp(1.5, 2.4, e)); this.world.setLines('first-gap-floors', L.data); this.world.setLines('first-gap-level', G.data);
  }
  // On tall screens the four spires and their labels hang between the header and the button in the corner. On phones the last label stays over that button.
  upright(v, eye) {
    const {rows} = this, {width, height} = this.world, half = height / 2, mid = half * (1 - v.sy), foot = room => (2 * half - room - mid) / half, wide = fit(this.wide + .16, .1, v);
    const q = hang([[rows[1].x, (HEIGHTS[1].h[0] - GAP) * AXIS[0], 0, (mid - 76) / half]], rows.map((r, z) => [r.x, (r.low - GAP) * AXIS[0] - .02, r.r * .9, foot(z === 3 && width < 600 ? 92 : 44)]), eye); return {...q, dist: max(q.dist, wide)};
  }
  pose(p, v) { const e = smooth((p - .5) / .4), slope = {pitch: v.tall ? .21 : .15}, a = {...slope, ...(v.tall ? this.upright(v, {yaw: this.turned, ...slope}) : {dist: fit(this.wide + .16, 1.25, v), ty: -.47})}, b = {pitch: .23, dist: fit(v.tall ? 1.14 : 1.12 + .3 * max(0, 1.6 - v.asp), 1.13, v), ty: .02}, x = v.tall ? .12 : .3, yaw = this.turned; return {yaw, tx: x * cos(yaw) * e, tz: -x * sin(yaw) * e, pitch: lerp(a.pitch, b.pitch, e), dist: lerp(a.dist, b.dist, e), ty: lerp(a.ty, b.ty, e), fov: FOV}; }
  look() { return {lines: [{name: 'first-gap-floors', alpha: 1}, {name: 'first-gap-level', alpha: 1}], blur: 1.6, fog: .1, glow: .2, gain: 1.05, mark: -1}; }
  tags(p) {
    const few = this.act?.view.tall, out = [];
    if (p < .62) { if (p < (few ? .53 : .62)) for (const [z, r] of this.rows.entries()) out.push({key: 't' + z, cls: 'under' + (this.only === z ? ' gold' : ''), html: `<i>t</i> = ${r.t}`, at: [r.x, (r.low - GAP) * AXIS[0] - .02, r.r * .9]}); out.push({key: 'gap', cls: 'gold name', text: '6,911', at: [this.rows[3].x, .02, 0]}); return out; }
    if (p < .78) return out; const {unit} = this;
    const rim = (d, side) => [side * PLATE * cos(this.turned), d * unit, -side * PLATE * sin(this.turned)];
    const [q0, q1] = [0, 1].map(d => this.world.project(...rim(d, 1))), gap = q0 && q1 ? q0.y - q1.y : 0;      // labels come when the floors are far enough apart
    for (const k of this.floors) { const d = k - GAP; if (d && (!few && gap > 15 || abs(d) === SPAN)) out.push({key: 'k' + k, cls: 'side', text: fmt(k), at: rim(d, 1)}); if (!d || abs(d) < 2 && gap > 13.5) out.push({key: 'n' + k, cls: 'back' + (d ? '' : ' gold'), text: d ? many(hits(k), 'pair') : 'no pair', at: rim(d, -1)}); }
    out.push({key: 'gap', cls: 'gold loud' + (few ? '' : ' far'), text: '6,911', at: rim(0, 1)}); return out;
  }
  get turned() { return lerp(-.3, .38, smooth(this.p)); }                                         // labels stand at the rim that points to the right of the screen
  tell(i) {
    if (i < 0 || i >= this.last) return ''; const k = this.value[i]; if (i >= COUNT) return `${fmt(k)} independent sets · ${many(hits(k), 'pair')} of 9,785,792`;
    return `t = ${SEARCH[this.zone[i]].t} · a matrix with the upper bound ${fmt(k)}`;
  }
}

// ==== When you need one more point. Step m holds every count from 1 to 6,911 whose smallest topology has m points.
export const STEPS = Array.from({length: 18}, () => []); for (let k = 1; k <= GAP; k++) STEPS[fewest(k)].push(k);
export const FIRST = STEPS.map(s => s[0]);
need(FIRST.join() === '1,2,3,5,7,11,19,29,47,79,127,191,379,635,1267,2047,3583,6911' && STEPS[16].length === 1185 && STEPS.every((s, m) => s.every((k, i) => !i || k > s[i - 1])) && FEWEST.length === GAP, 'first counts of the steps');
const PITCH = .0142, HUB = .1, ARC = .74, WIND = .84, RISE = .112, BASE = -.98, MAST = .2;
export class Stairs extends Scene {
  build() {
    this.adopt(new Cloud()); this.on = new Uint8Array(COUNT); this.a = new Float32Array(COUNT); this.r = new Float32Array(COUNT); this.rim = []; const L = new Strokes(), corner = this.corner = [];
    STEPS.forEach((s, m) => {
      const N = s.length, R = this.rim[m] = sqrt(HUB * HUB + 2 * N * PITCH * PITCH / ARC), a0 = m * WIND, y = this.y(m), cols = max(1, Math.round(sqrt(N * ARC * (R + HUB) / 2 / max(PITCH, R - HUB)))), at = (a, r, h = y) => [r * sin(a), h, r * cos(a)];
      s.forEach((k, i) => { const col = floor(i * cols / N), lo = ceil(col * N / cols), n = ceil((col + 1) * N / cols) - lo; this.on[k] = m; this.r[k] = sqrt(lerp(R * R, HUB * HUB, (i - lo + .5) / n)); this.a[k] = ARC * (col + .5) / cols; });
      const edge = (r, c, al, w) => { for (let i = 0; i < 24; i++) L.seg(at(a0 + ARC * i / 24, r), at(a0 + ARC * (i + 1) / 24, r), c, al, w, m / 17); }, out = R + .012, seat = HUB - .012; corner[m] = at(a0 - .02, out);
      edge(out, C.dim, .9, 1.2); edge(seat, C.dim, .5, 1); L.seg(corner[m], at(a0 - .02, seat), m ? C.gold : C.dim, .8, 1.4, m / 17).seg(at(a0 + ARC, out), at(a0 + ARC, seat), C.dim, .55, 1, m / 17); if (m) L.seg(at(a0 - .02, out, this.y(m - 1)), corner[m], C.gold, .8, 1.4, m / 17);
    });
    this.widest = this.rim.map((_, m) => max(...this.rim.slice(0, m + 1)));                        // the camera never comes back for a smaller step
    const [x, y, z] = this.spot(GAP, 17); this.mast = [x, y + MAST, z]; L.seg([x, y, z], this.mast, C.gold, 1, 1.6, 1); this.world.setLines('first-gap-steps', L.data); this.goal = null; this.at(0);
  }
  y(m) { return BASE + m * RISE; }
  at(p) { this.p = p; if (this.scrub === false) return; this.goal = null; this.front = this.rise; this.whole = smooth((p - .8) / .2); this.dirty = true; }
  // Scrolling climbs the stairs. The slider under the text goes to one step.
  climb(m) { this.scrub = false; this.goal = m; }
  get rise() { return 3 + clamp(this.p / .84, 0, 1) * 14; }
  get level() { return this.goal ?? floor(this.front + .02); }
  step(dt, now) {
    if (this.goal === null) return false; const w = this.goal === 17 ? 1 : 0, d = this.goal - this.front, e = w - this.whole; if (!d && !e) return false; const f = now ? 1 : 1 - exp(-dt * 4.5);
    this.front = abs(d) < .004 ? this.goal : this.front + d * f; this.whole = abs(e) < .002 ? w : this.whole + e * f; this.dirty = true; return true;
  }
  number(n) { this.n = n; this.dirty = true; }
  spot(k, f = this.front) { const m = this.on[k], e = smooth(f - m + 1), a = m * WIND + this.a[k] * e, r = this.r[k]; return [r * sin(a), this.y(m) - RISE * (1 - e), r * cos(a), e]; }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: A, col: K} = this.cloud, f = this.front, pick = this.goal;
    for (let k = 1; k <= GAP; k++) {
      const m = this.on[k], q = k * 4; if (m > f + 1) { A[q + 3] = K[q + 3] = 0; continue; } const [x, y, z, e] = this.spot(k, f), first = m && k === FIRST[m], here = pick === m ? 1.25 : pick === null ? 1 : .7;
      A[q] = x; A[q + 1] = y; A[q + 2] = z; A[q + 3] = (first ? m === 17 ? .042 : .021 : .0092) * min(1, e * 3); paint(K, q, first ? C.gold : mix(C.sky, C.teal, m / 16), (first ? 2.2 : .84 * here) * e);
    }
    this.send();
  }
  pose(p, v) {
    const f = this.front, m = clamp(floor(f), 0, 16), R = lerp(this.widest[m], this.widest[m + 1], smooth((f - m) * 1.6)), w = this.whole, near = max(.34, R * 1.12), t = v.tall ? 1.12 : 1;
    const yaw = -.5 + f * .55; return {yaw, pitch: lerp(.5, .54, w), dist: lerp(fit(near * t, near * .86, v), fit(v.tall ? 1.3 : 1.2, 1.2, v), w), tx: (v.tall ? -.22 : -.1) * w * cos(yaw), tz: (v.tall ? .22 : .1) * w * sin(yaw), ty: lerp(this.y(f) - near * .34, .17, w), fov: FOV};
  }
  look() { return {lines: [{name: 'first-gap-steps', alpha: 1, draw: this.front / 17, step: 1 / 17}], blur: 1.8, fog: .14, glow: .2, gain: 1.05, mark: this.n <= GAP && this.front > this.on[this.n] - .5 ? this.n : -1, markGrow: 3}; }
  tags() {
    const few = this.act?.view.tall, out = [], top = min(17, floor(this.front + .1)); if (top === 17) out.push({key: 'gap', cls: 'gold loud top', text: '6,911', at: this.mast});
    if (this.n < GAP && this.on[this.n] <= top && this.n !== FIRST[this.on[this.n]]) out.push({key: 'you', cls: 'you', text: fmt(this.n), at: this.spot(this.n).slice(0, 3)});
    for (let m = min(16, top); m > max(0, top - (few ? 7 : 11)); m--) out.push({key: 'f' + m, cls: 'gold soft', text: fmt(FIRST[m]), at: this.corner[m]}); return spread(this, out);
  }
  tell(i) { if (i < 1 || i > GAP) return ''; const m = this.on[i]; return `${fmt(i)} open ${i === 1 ? 'set needs' : 'sets need'} at least ${many(m, 'point')}` + (m && i === FIRST[m] ? ', the first count that does' : ''); }
}
