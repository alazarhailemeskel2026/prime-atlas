// Prime Atlas · scenes
// One scene for each result: what the points do, where the camera stands, and the exact fact under the pointer.
// The homepage plays all of them on one canvas. Every research page opens with its own.
import {CAPACITY, clamp, lerp, smooth, smoother} from './engine.js';
import * as M from './math.js';
import * as F from './forms.js';

const {COUNT, fmt} = M, TAU = Math.PI * 2, HALF = COUNT * 4, C = F.C;
export const FOV = .62;
const DEFAULT = {fog: .28, blur: 4, glow: .17, gain: 1, scale: 1, swirl: .17, front: [0, 1], square: 0, wall: 0, digits: 0, markGrow: 2.6};

// Distance at which something rx wide and ry high (half sizes) fills the free part of the screen.
// view: {asp, aw, ah, tall}, aw and ah are the free half width and half height as fractions of the screen.
export const fit = (rx, ry, v, fov = FOV) => { const t = Math.tan(fov / 2); return Math.max(rx / (t * v.asp * v.aw), ry / (t * v.ah)); };
const minus = n => String(n).replace('-', '−');
const power = {2: '²', 3: '³', 4: '⁴', 5: '⁵', 6: '⁶', 7: '⁷', 8: '⁸', 9: '⁹', 0: '⁰', 1: '¹'}, sup = n => [...String(n)].map(d => power[d]).join('');
export const product = n => { const out = []; for (const p of M.factors(n)) { const l = out.at(-1); l && l[0] === p ? l[1]++ : out.push([p, 1]); } return out.map(([p, e]) => fmt(p) + (e > 1 ? sup(e) : '')).join(' × '); };
export const bits = n => n.toString(2).padStart(14, '0');
export const triple = f => `[${f.map(minus).join(',\u00a0')}]`;          // the spaces do not break, so a form stays on one line
// The place for the name of a bowl: on its axis, as high as the far side of its rim looks from this camera. wide, deep: half the size of the rim.
export const brim = ([x, z], rim, wide, deep, {yaw, pitch}) => [x, rim + Math.tan(pitch) * Math.hypot(Math.sin(yaw) * wide, Math.cos(yaw) * deep), z];
export const formula = (r, c) => `${r === 1 ? '' : r}x² + ${c === 1 ? '' : c}y²`;

export class Scene {
  constructor(world, slot, n, options = {}) { this.world = world; this.slot = slot; this.n = n; this.options = options; this.p = 0; this.count = COUNT; this.build(); this.at(0); }
  adopt(cloud) { this.cloud = cloud; this.layer = this.world.adopt(this.slot, cloud); return cloud; }
  // change() writes a complete new state into the cloud. The screen fades to it.
  repaint(change, ms = 420) {
    const {pos, col} = this.cloud; if (!ms) { this.layer.tween = null; change(); this.world.upload(this.slot, 3, 64); return; }
    const p0 = pos.slice(0, HALF), c0 = col.slice(0, HALF); this.layer.tween = null; change();
    const p1 = pos.slice(0, HALF), c1 = col.slice(0, HALF); pos.set(p0); col.set(c0); this.world.tween(this.slot, {pos: p1, col: c1}, ms);
  }
  send(what = 3, rows = 64) { this.world.upload(this.slot, what, rows); }
  number(n) { this.n = n; }
  at(p) { this.p = p; }                          // progress through the chapter, 0 to 1
  frame() { return false; }                      // true while it moves by itself. Not called while movement is paused.
  step() { return false; }                       // true while it answers something the visitor did. Always called.
  flush() {}                                     // after both, once per frame: write the points and send them
  pose() { return {}; }
  look() { return {}; }
  tags() { return []; }
  tell() { return ''; }
  settings(v, p = this.p, variant = '') { return {...DEFAULT, ...this.look(p, v, variant)}; }
}

// ---- The opening. A straight number line through your number, then the drum with 210 numbers to a turn.
export class Drum extends Scene {
  build() { this.d = F.drum(); this.adopt(this.d.cloud); this.u = 1; this.clock = 0; }
  intro() { this.u = 0; this.clock = 0; this.d.wind(0, this.n); this.send(1); }
  finish() { if (this.u >= 1) return; this.u = 1; this.cloud.pos.set(this.d.home); this.send(1); }
  number(n) { this.n = n; if (this.u < 1) { this.d.wind(this.u, n); this.send(1); } }
  frame(time, dt) {
    if (this.u >= 1) { if (!this.flash) return false; this.flash = this.flash > .01 ? this.flash * Math.exp(-dt * 2.6) : 0; return true; }
    this.clock += dt; const u = clamp((this.clock - 1.5) / 4.6, 0, 1);
    if (u >= 1) { this.finish(); this.flash = 1; } else if (u !== this.u) { this.u = u; this.d.wind(smoother(u), this.n); this.send(1); }
    return true;
  }
  get e() { return smoother(this.u); }
  spot() { const o = this.n * 4, P = this.cloud.pos; return [P[o], P[o + 1], P[o + 2]]; }
  pose(p, v, variant) {
    if (variant === 'well') return {yaw: F.STEP * this.n - .3 + p * .7, pitch: 1.42, dist: lerp(2.35, 1.9, p), ty: -.1, fov: 1.02, ...(v.tall ? {} : {sx: v.sx + .12})};   // straight down the axis
    const e = this.e, n = this.near ?? this.n, far = fit(1.05, 1.12, v.low ? {...v, ah: v.ah - v.low} : v), d = Math.exp(lerp(Math.log(.5), Math.log(Math.max(1.4, far - .55)), e));
    return {yaw: F.STEP * n + p * .9, pitch: lerp(.035, .17, e) + p * .1, dist: 1 + d, ty: lerp(this.d.y(n), 0, e), fov: FOV, sx: lerp(v.tall ? 0 : .26, v.sx, e), sy: lerp(v.tall ? .22 : -.1, v.sy + (v.low ?? 0), e)};
  }
  look(p, v, variant) { if (variant === 'well') return {blur: 5, fog: .34, glow: .16, gain: 1.15, markGrow: 4, shadeText: 1.24}; const e = this.e; return {digits: .0104, front: [e, .035], blur: lerp(1.6, 3.4, e), fog: lerp(.5, .2, e), glow: .15 + .1 * (this.flash || 0), gain: 1 + .9 * (this.flash || 0), shadeText: lerp(1.15, .7, e), markGrow: v.tall ? lerp(2.6, 5, e) : 2.6}; }
  tags(p, variant) { return this.act?.view.tall && !variant && this.u >= 1 ? [{key: 'you', cls: 'you', text: fmt(this.n), at: this.spot()}] : []; }
  tell(i) { return i < 0 ? '' : M.prime[i] ? `${fmt(i)} is prime` : i < 2 ? fmt(i) : `${fmt(i)} = ${product(i)}`; }
}

// ---- Always. All subsets of 14 elements, colored by a rule for their sizes. The largest closed family of one color is lit.
// Needs world/rules.js, which every page with this picture passes in as options.rules.
export class Lantern extends Scene {
  build() { this.R = this.options.rules; this.spot = F.lantern(); this.adopt(this.spot.cloud); this.spot = this.spot.at; this.fresh = 1; this.rule = -1; this.show(this.R.WAY[0], 0); }
  // color(i): true for an amber set. sets and pairs: the family that is lit, and its lines. amber: the color of these lines.
  light(color, sets, pairs, amber, ms = 520) {
    const lit = this.lit = new Uint8Array(COUNT), {cloud, spot} = this, n = pairs.length, e = Math.log2(Math.max(1, sets.length)) / 14, big = lerp(.0225, .0108, e ** .8), hot = lerp(2.4, 1, e), L = new F.Strokes(), k = clamp((22 / Math.max(1, n)) ** .52, 0, 1); for (const s of sets) lit[s] = 1;
    this.repaint(() => { for (let i = 0; i < COUNT; i++) cloud.tint(i, color(i) ? C.gold : C.teal, lit[i] ? hot : .32, lit[i] ? big : .0086); }, ms);
    if (n <= 6000) for (const [i, j] of pairs) L.seg(spot[sets[i]], spot[sets[j]], amber ? C.gold : C.teal, k, 1 + 1.5 * k); this.world.setLines('lantern', L.data); this.fresh = ms ? 0 : 1;
  }
  // Give every size its color. Of two largest families with equally many sets the amber one is lit.
  show(rule, ms) {
    if (rule === this.rule) return; const {R} = this, [a, m] = R.score(rule), amber = a >= m; this.rule = rule; this.score = [a, m]; this.best = Math.max(a, m); this.amber = amber; this.fam = R.family(amber ? rule : R.EVERY ^ rule, this.n);
    this.light(i => rule >> M.pop[i] & 1, this.fam.sets, this.fam.pairs, amber, ms); this.changed?.(this);
  }
  flip(size) { this.scrub = false; this.show(this.rule ^ 1 << size); }
  number(n) { this.n = n; const r = this.rule; this.rule = -1; this.show(r, 0); }
  // One size after another turns mint, until no rule can do better.
  at(p) { this.p = p; if (this.scrub === false) return; const W = this.R.WAY; this.show(W[Math.min(W.length - 1, Math.floor(p * 1.28 * W.length))]); }
  step(dt, now) { if (this.fresh >= 1) return false; this.fresh = now ? 1 : Math.min(1, this.fresh + dt / .55); return true; }
  pose(p, v) { return {yaw: .3 + p * .8, pitch: lerp(.15, .085, smooth(p)), dist: fit(1.1, 1.27, v), fov: FOV}; }
  look() { return {lines: [{name: 'lantern', alpha: smooth(this.fresh)}], blur: 2.2, glow: .18, fog: .2, mark: this.n, markGrow: 3}; }
  // A place beside layer k, always at the right edge as you see it.
  beside(k, gap = .09) { const v = this.world.view, h = Math.hypot(v[0], v[8]) || 1, r = F.LANTERN.r(k) + gap; return [v[0] / h * r, F.LANTERN.y(k), v[8] / h * r]; }
  tags() { return [{key: 'you', cls: 'you', text: fmt(this.n), at: this.spot[this.n]}]; }
  tell(i) { if (i < 0) return ''; const k = M.pop[i]; return `${this.R.name(i)} · ${k} ${k === 1 ? 'element' : 'elements'}${this.lit[i] ? ' · in the family' : ''}`; }
}

// ---- Every. A graph with exactly n maximal independent sets, counting through all of them.
export class Graph extends Scene {
  build() { this.target = this.options.target ?? this.n; this.make(); }
  get lines() { return 'graph'; }
  graph() { return F.graph(this.target, 1); }
  make() {
    const g = this.g = this.graph(); this.set = 1; this.rank = 1n; this.adopt(g.cloud); this.world.setLines(this.lines, g.lines);
    this.size = {vertices: 2 * g.G.n, edges: g.G.edges.length, sets: Number(g.G.k)};
  }
  number(n) { this.n = n; if (!this.options.target) { this.target = n; this.make(); this.pick(this.part(this.p)); } }
  aim(target) { this.options.target = target; this.target = target ?? this.n; this.make(); this.pick(this.part(this.p)); }
  // The set a given part of the way through the list, exact for targets of any size.
  part(p) { return 1n + (this.g.G.k - 1n) * BigInt(Math.round(clamp(p, 0, 1) * 1e9)) / 1000000000n; }
  // Bring one set forward. Sets are numbered from 1 to the target, as ordinary numbers or as BigInt.
  pick(k) { k = typeof k === 'bigint' ? k : BigInt(clamp(k, 1, this.size.sets)); if (k === this.rank) return; this.rank = k; this.set = Number(k); this.g.pick(k); this.dirty = true; }
  at(p) { this.p = p; if (this.scrub !== false) this.pick(this.part(smooth(p * 1.12))); }
  step(dt, now) { const busy = this.g.ease(now ? 0 : dt); if (busy) this.dirty = true; return busy; }
  frame(time, dt) { this.g.flow(dt); this.dirty = true; return true; }
  flush() { if (!this.dirty) return; this.dirty = false; this.g.paint(); this.send(); }
  pose(p, v) { return {yaw: .25 + p * 1.15, pitch: .3 - p * .14, dist: fit(1.16, 1.0, v), fov: FOV}; }
  look() { return {lines: [{name: this.lines, alpha: 1}], blur: 3, glow: .2, mark: -1}; }
  tags() { return this.g.G.n ? [] : [{key: 'none', cls: 'gold loud', text: 'no vertices', at: [0, 0, 0]}]; }      // the graph for one set
  vertex(i) { return this.g.kind[i] ? -1 : this.g.hot[i]; }                   // the vertex a point belongs to
  tell(i) {
    const {G, kind, hot, chosen} = this.g, n = G.n; if (i < 0 || kind[i] > 1) return ''; const v = hot[i];
    if (!kind[i]) return `${v < n ? 'Top' : 'Bottom'} vertex ${v % n + 1} · ${chosen[v] ? 'in the set' : 'outside the set'}`;
    const [a, b] = G.edges[v]; return `Edge from top vertex ${a + 1} to bottom vertex ${b + 1} · ${chosen[a] || chosen[n + b] ? 'one end' : 'neither end'} in the set`;
  }
}

// ---- Almost none. One seat for each count, one tier for each dimension.
export class Seats extends Scene {
  build() { this.s = F.seats(); this.adopt(this.s.cloud); this.home = this.cloud.col.slice(0, HALF); this.k = 0; }
  static in(k) { let n = 0; for (let c = k ? 2 ** (k - 1) + 1 : 1; c <= 2 ** k; c++) if (M.attainable(c)) n++; return {can: n, of: k ? 2 ** (k - 1) : 1}; }
  // Bring one tier forward. 0 shows all of them.
  tier(k, ms = 300) {
    if (k === this.k) return; this.k = k; const {col} = this.cloud, H = this.home;
    this.repaint(() => { col.set(H); if (k) for (let n = 1; n <= COUNT; n++) { const o = (n % COUNT) * 4 + 3, here = M.dimension(n) === k; col[o] = here ? Math.min(255, H[o] * 1.9) : H[o] * .42; } }, ms);
  }
  at(p) { this.p = p; if (this.scrub !== false) this.tier(p < .06 ? 0 : p > .94 ? 0 : 6 + Math.min(8, Math.floor((p - .06) / .88 * 9))); }
  seat(n = this.n) { return this.s.at[n % COUNT]; }
  // The closest counts that can happen in the same dimension.
  static near(n) { const k = M.dimension(n), lo = 2 ** (k - 1) + 1, hi = 2 ** k; let a = n - 1, b = n + 1; while (a >= lo && !M.attainable(a)) a--; while (b <= hi && !M.attainable(b)) b++; return [a >= lo ? a : null, b <= hi ? b : null]; }
  pose(p, v) {
    const [x, , z] = this.seat(), th = Math.atan2(x, z), e = smooth(p);
    return {yaw: th + .62 - .42 * e, pitch: lerp(.86, .6, e), dist: fit(1.5, 1.24, v) * lerp(1, .84, e), tx: x * .16 * e, tz: z * .16 * e, ty: -.02, fov: FOV};
  }
  look() { return {blur: 2.6, glow: .2, gain: 1.35, scale: 1.1, mark: this.n, markGrow: 3.6}; }
  tags(p) {
    const out = [{key: 'you', cls: 'you', text: fmt(this.n), at: this.seat()}];
    if (!M.attainable(this.n)) for (const [i, c] of Seats.near(this.n).entries()) if (c) out.push({key: 'near' + i, cls: i ? 'gold under' : 'gold', text: fmt(c), at: this.seat(c)});
    return out;
  }
  tell(i) { if (i < 0) return ''; const n = i || COUNT, k = M.dimension(n); return `${fmt(n)} ${n === 1 ? 'vertex' : 'vertices'} · ${M.attainable(n) ? 'possible' : 'impossible'} in dimension ${k}`; }
}

// ---- At least. The tower with one window for each 14-bit string.
export class Tower extends Scene {
  build() { this.t = F.tower(); this.list = []; this.adopt(this.t.cloud); this.dark = COUNT; this.show(M.guesses, 0); }
  show(list, ms = 420) {
    this.list = [...list]; this.reach = M.reachOf(this.list);
    this.repaint(() => { this.dark = this.t.light(this.reach); if (!this.list.length) for (let m = 0; m < COUNT; m++) this.cloud.tint(m, C.dim, .62, .0074); }, ms);
    this.changed?.(this);
  }
  guess(m) { if (!this.list.includes(m)) this.show([...this.list, m]); }
  at(p) { this.p = p; if (this.scrub === false) return; const g = Math.min(16, Math.floor(p * 1.45 * 17)); if (g !== this.list.length || !this.list.every((v, i) => v === M.guesses[i])) this.show(M.guesses.slice(0, g), 260); }
  side() { return (this.t.spot[this.n] & 127) >> 5; }
  pose(p, v) {
    const e = smooth(p * 1.1), whole = fit(.56, 1.3, v, .72);
    return {yaw: this.side() * Math.PI / 2 + lerp(.95, .52, e), pitch: lerp(-.5, -.06, e), dist: lerp(whole * .66, whole, e), ty: lerp(.3, 0, e), fov: lerp(.92, .72, e)};
  }
  look() { return {wall: 1, square: 1, front: [1, 0], blur: 0, fog: .1, glow: .19, pane: F.PANE, mark: this.n, markGrow: 1.6}; }
  tags() { return [{key: 'you', cls: 'you', text: bits(this.n), at: this.t.at[this.n]}]; }
  nearest(m) { let best = 15, at = -1; this.list.forEach((g, i) => { const d = M.pop[g ^ m]; if (d < best) { best = d; at = i; } }); return {errors: best, guess: at + 1}; }
  tell(i) { if (i < 0) return ''; if (!this.list.length) return bits(i); const {errors, guess} = this.nearest(i); return errors ? `${bits(i)} · ${errors} ${errors === 1 ? 'error' : 'errors'} from guess ${guess}, ${errors > 4 ? 'missed' : 'covered'}` : `${bits(i)} · guess ${guess}`; }
}

// ---- Either. Four forms as four bowls.
export class Bowls extends Scene {
  build() { this.b = F.bowls(); this.adopt(this.b.cloud); this.world.setLines('bowls', this.b.lines); this.lit = 4; this.home = this.cloud.col.slice(0, HALF); this.show(0, 0); this.number(this.n); }
  // The admissible value closest to your number is a light in one of the bowls, unless it lies above their rims.
  number(n) { this.n = n; const a = M.nearest33(n), s = this.b.bowls.findIndex(b => b.r === a.r && b.c === a.c), i = this.b.bowls[s].pts.findIndex(p => p.x === a.x && p.y === a.y); this.you = i < 0 ? -1 : s * 4096 + i; this.value = a.u; }
  // Color the first k bowls. The rest keep grey points until their turn.
  show(k, ms = 500) {
    if (k === this.lit) return; this.lit = k; const {col} = this.cloud, H = this.home, grey = C.dim;
    this.repaint(() => { col.set(H); for (let i = k * 4096; i < COUNT; i++) if (this.b.bowls[i >> 12].pts[i & 4095].sign) this.cloud.tint(i, grey, .9); }, ms);
  }
  at(p) { this.p = p; if (this.scrub !== false) this.show(clamp(Math.floor(p * 5.4), 0, 4)); }
  pose(p, v) { return {yaw: lerp(.5, .08, smooth(p)), pitch: lerp(.44, .6, p), dist: fit(1.55, 1.1, v), ty: .17, fov: FOV}; }
  look() { return {lines: [{name: 'bowls', alpha: .8}], blur: 3, glow: .2, scale: 1.08, mark: this.you, markGrow: 3.2}; }
  tags() {
    const out = this.b.bowls.map((b, i) => ({key: 'b' + i, cls: (i < 2 ? 'under' : '') + (this.lit > i ? b.sign > 0 ? ' teal' : ' gold' : ''), text: formula(b.r, b.c), at: i < 2 ? [b.at[0], b.base - .02, b.at[1]] : brim(b.at, b.base + .72, Math.sqrt(b.top / b.r) * b.k, Math.sqrt(b.top / b.c) * b.k, this.pose(this.p, this.act?.view ?? {asp: 1.6, aw: .5, ah: .84}))})), P = this.cloud.pos, o = this.you * 4;
    if (this.you >= 0 && !this.act?.view.tall) out.push({key: 'you', cls: 'you', text: fmt(this.value), at: [P[o], P[o + 1], P[o + 2]]}); return out;
  }
  tell(i) {
    if (i < 0) return ''; const b = this.b.bowls[i >> 12], q = b.pts[i & 4095], v = `${b.r === 1 ? '' : b.r + '·'}${minus(q.x < 0 ? `(${q.x})` : q.x)}² + ${b.c}·${minus(q.y < 0 ? `(${q.y})` : q.y)}² = ${fmt(q.u)}`;
    return q.sign ? `${v} · sign ${q.sign > 0 ? '+1' : '−1'}` : `${v} · not admissible`;
  }
}

// ---- Exactly when. Paths from T to g(T) modulo 27.
export const DIALS = [{n: -8, s: 218, name: '109 + 27√17', inside: true, m: 1, c: 2, d: 17}, {n: -8, s: 20, name: '10 + 6√17', inside: false, m: 3, c: 2, d: 17}];
export class Dial extends Scene {
  build() { this.which = 0; this.mix = 1; this.now = F.clock(DIALS[0].n, DIALS[0].s); this.adopt(this.now.cloud); this.world.setLines('dial', this.now.lines); this.mine(); }
  number(n) { this.n = n; this.mine(); }
  // The way of your number, from its remainder on the outer ring to its end on the inner ring. Your light runs along it.
  mine(e = 1) {
    const from = this.from, L = new F.Strokes(); L.path(Array.from({length: 49}, (_, i) => { const b = this.route(this.now, i / 48); if (e >= 1 || !from) return b; const a = this.route(from, i / 48); return b.map((x, k) => a[k] + (x - a[k]) * e); }), F.C.white, .5, 1.5, false);
    this.world.setLines('dial-you', L.data);
  }
  route(state, u) { return state.route(this.n, u); }
  // Its end has a name too. Close to zero the name moves to the middle of the ring.
  static end(v) { return {key: 'mine', cls: 'you', text: v ? `ends at ${v}` : 'ends at zero', at: Dial.place(v, Math.min(v, 27 - v) < 4 ? .03 : .25, -.3)}; }
  use(i) { if (i === this.which) return; this.which = i; this.from = this.now; this.now = F.clock(DIALS[i].n, DIALS[i].s); this.mix = 0; this.dirty = true; this.world.setLines('dial', this.now.lines); this.mine(0); this.changed?.(this); }
  value(T) { return this.now.g[M.mod(T, 27)]; }
  // Changing the dial is the visitor's doing, so it also plays while self-running movement is paused.
  step(dt, now) { if (this.mix >= 1) return false; this.mix = now ? 1 : Math.min(1, this.mix + dt / 1.1); this.dirty = true; return true; }
  frame(time) { this.time = time; this.dirty = true; return true; }
  flush() { if (this.dirty) { this.dirty = false; this.paint(); } }
  paint() {
    const time = this.time ?? 0, L = this.cloud; this.now.animate(time);
    if (this.from && (this.mix < 1 || !this.still)) { this.mine(smoother(this.mix)); this.still = this.mix >= 1; }
    if (this.mix < 1) { this.from.animate(time); const e = smoother(this.mix), A = this.from.cloud, B = this.now.cloud; for (let i = 0; i < HALF; i++) { L.pos[i] = A.pos[i] + (B.pos[i] - A.pos[i]) * e; L.col[i] = A.col[i] + (B.col[i] - A.col[i]) * e; } }
    else if (this.now.cloud !== L) { L.pos.set(this.now.cloud.pos.subarray(0, HALF)); L.col.set(this.now.cloud.col.subarray(0, HALF)); }
    this.send();
  }
  at(p) { this.p = p; }
  static place(t, r, y) { const a = TAU * t / 27 - Math.PI / 2; return [r * Math.cos(a), y, r * Math.sin(a)]; }
  pose(p, v) { return {yaw: lerp(-.22, .06, p), pitch: lerp(.68, 1.16, smooth(p)), dist: fit(v.tall ? 1.36 : 1.5, 1.3, v), ty: .02, fov: FOV}; }
  look() { return {lines: [{name: 'dial', alpha: 1}, {name: 'dial-you', alpha: 1}], blur: 2.6, glow: .18, mark: this.n, markGrow: 3.4}; }
  tags() { const out = []; for (let t = 0; t < 27; t++) out.push({key: 't' + t, cls: 'tick' + (this.now.g[t] ? '' : ' gold') + (t === this.n % 27 ? ' you' : ''), text: String(t), at: Dial.place(t, 1.33, .34)}); const v = this.value(this.n); if (v) out.push(Dial.end(v)); out.push({key: 'zero', cls: 'gold', text: 'zero', at: Dial.place(0, .36, -.3)}); return out; }
  tell(i) { if (i < 0) return ''; const T = i % 27; return `From ${T} to ${this.now.g[T]}`; }
}

// ---- The first. One string for each count.
export class Harp extends Scene {
  build() { this.extra = false; this.go = 0; this.make(); }
  make() { const h = F.harp(this.n, this.extra); this.adopt(h.cloud); this.world.setLines('harp', h.lines); }
  number(n) { this.n = n; this.make(); }
  add(on = true) { if (on === this.extra) return; this.extra = on; this.make(); this.changed?.(this); }
  // Where the camera is, as a count. It waits at your string first, and the ride slows down before the gap.
  // go: the way there without scrolling, 0 to 1.
  get at_() { return lerp(this.p, 1, smooth(this.go)); }
  get count_() { const e = this.ride ?? 1 - (1 - clamp((this.at_ - .13) / .77, 0, 1) ** 1.6) ** 3; return lerp(this.n > 6911 ? 1000 : this.n, 6911, e); }          // beyond the gap nothing is drawn, so for such a number the ride begins at 1,000
  ahead() { this.want = true; }
  stay() { this.want = false; this.go = 0; }
  step(dt, now) { if (!this.want) return false; this.go = now || this.passing >= 6911 ? 1 : Math.min(1, this.go + dt / 2.6); if (this.go >= 1) { this.want = false; this.add(true); } return true; }
  get passing() { return Math.round(this.count_); }
  pose(p, v) {
    const near = smooth((this.at_ - .55) / .45), x = F.HARP.x(this.count_);
    return {yaw: lerp(1.02, .56, near), pitch: lerp(.05, .035, near), dist: lerp(2.5, 2.15, near) * (v.tall ? 1.25 : 1), tx: x - (v.tall ? .2 : lerp(.62, .02, near)), ty: lerp(.02, .06, near), fov: FOV, sx: v.tall ? 0 : lerp(.28, v.sx, near)};
  }
  look() { return {lines: [{name: 'harp', alpha: 1, thin: 2.6}], fog: .004, blur: 1.4, glow: .2, shadeText: 1.1, mark: this.n === 6911 || this.n > 6911 ? this.n : -1}; }
  tags() {
    const {x, top, floor} = F.HARP, out = [], n = this.n;
    if (n < 6911) out.push({key: 'you', cls: 'you', text: fmt(n), at: [x(n), top(n) + .05, 0]}); else if (n > 6911) out.push({key: 'you', cls: 'you', text: fmt(n), at: [x(n), floor + .06, 0]});
    const close = this.at_ > .5; out.push({key: 'gap', cls: close ? 'gold loud' : 'gold', text: '6,911', at: [0, close ? lerp(floor, top(6911), .5) : top(6911) + .05, 0]});
    return out;
  }
  tell(i) { if (i < 1) return ''; if (i > 6911) return `${fmt(i)} · beyond the first gap, nothing claimed here`; if (i === 6911) return '6,911 open sets need a seventeenth point'; const s = M.orderSize(i); return `${fmt(i)} open ${i === 1 ? 'set' : 'sets'} · an example on ${s} ${s === 1 ? 'point' : 'points'}`; }
}

// ---- Not every. The forms of discriminant -128, four classes, four colors.
export const CLASS_NAMES = ['gold', 'violet', 'blue', 'teal'];
export class Forms extends Scene {
  build() { this.m = F.modular(); this.adopt(this.m.cloud); this.number(this.n); }
  form(i = this.n) { return this.m.list[i].f; }
  number(n) {
    this.n = n; const r = M.reduceForm(...this.form()), pts = r.path.map(f => { const [x, y, z] = this.m.at(f); return [x, y + .012, z]; }); this.path = r.path; this.id = r.id;
    const s = new F.Strokes(); if (pts.length > 1) pts.slice(1).forEach((q, i) => s.seg(pts[i], q, C.white, .95, 2, i / (pts.length - 1))); this.world.setLines('walk', s.data);
  }
  get walked() { return smooth((this.p - .12) / .6); }
  pose(p, v) { const pitch = lerp(.8, 1.28, smooth(p)); return {yaw: lerp(-.3, .12, p), pitch, dist: fit(1.36, 1.36 * Math.sin(pitch) + .12, v), ty: -.05, fov: FOV}; }
  look() { return {lines: [{name: 'walk', alpha: 1, draw: this.walked}], blur: 2.4, glow: .16, gain: 1.1, mark: this.n, markGrow: 4}; }
  // Your form and the reduced form it arrives at.
  tags() { const {cloud} = this, o = this.n * 4, [x, y, z] = this.m.at(M.classes128[this.id]), out = [{key: 'you', cls: 'you', text: fmt(this.n), at: [cloud.pos[o], cloud.pos[o + 1], cloud.pos[o + 2]]}]; if (this.walked > .9) out.push({key: 'end', cls: 'under ' + CLASS_NAMES[this.id], text: triple(M.classes128[this.id]), at: [x, y, z]}); return out; }
  tell(i) { if (i < 0) return ''; const {f, id} = this.m.list[i]; return `${triple(f)} · ${M.classes128[id].join() === f.join() ? 'one of the four reduced forms' : `same class as ${triple(M.classes128[id])}`}`; }
}

// ---- Not every, to its end. The lights of the disc gather in four coins, one for each class. One eighth of four coins is half a coin.
const HALL = [1.42, 1.25], COIN = .5, SEAT = [[-1, 1], [1, 1], [-1, -1], [1, -1]].map(([x, y]) => [x * HALL[0] / 2, y * HALL[1] / 2]);
export class Eighth extends Forms {
  build() {
    super.build(); const {basis, nearest} = F.LATTICE, team = [[], [], [], []]; this.m.list.forEach(({id}, m) => team[id].push(m)); this.coin = new Float32Array(COUNT * 4);
    this.disc = this.cloud.pos.slice(0, HALF); this.tone = Float32Array.from({length: COUNT}, (_, m) => this.cloud.col[m * 4 + 3]); this.s = this.want = 0; this.dirty = false;
    // The face of a coin shows the lattice of its reduced form, and the edge takes every light that is left.
    M.classes128.forEach((f, k) => {
      const T = team[k], L = nearest(f, 1100), [r, s, h] = basis(f), z = COIN * .95 / (Math.sqrt(L.at(-1)[2]) + 1), rest = T.length - L.length, rows = 9;
      L.forEach(([x, y], i) => this.coin.set([(x * r + y * s) * z, y * h * z, .06, 1], T[i] * 4));
      for (let j = 0; j < rest; j++) { const q = j % rows, w = TAU * (j / rows + (q % 2) / 2) / (rest / rows); this.coin.set([COIN * Math.cos(w), COIN * Math.sin(w), lerp(.06, -.06, q / (rows - 1)), 0], T[L.length + j] * 4); }
    });
  }
  // want: how far the coins have come, 0 the disc, 1 half a coin in its box. Scrolling leads there, and so does the button.
  at(p) { this.p = p; if (this.scrub !== false) this.want = clamp((p - .4) / .44, 0, 1); }
  take(on) { this.scrub = false; this.want = on ? 1 : 0; }
  get coins() { return (this.scrub === false ? this.want : this.s) > .4; }
  get walked() { return smooth((this.p - .05) / .3); }
  step(dt, now) {
    const d = this.want - this.s; if (!d) return false; this.dirty = true;
    this.s = now || Math.abs(d) < .0015 ? this.want : this.s + (this.scrub === false ? Math.sign(d) * Math.min(Math.abs(d), dt / 2.6) : d * (1 - Math.exp(-dt * 9))); return true;
  }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, {coin: Q, disc: D, s} = this, cut = smooth((s - .52) / .2), half = smooth((s - .74) / .2), gap = .125 * cut;
    for (let m = 0; m < COUNT; m++) {
      const o = m * 4, k = this.m.list[m].id, left = Q[o] < 0, own = !k && left ? half : 0, e = smooth(s / .5 * 1.4 - m * .618034 % 1 * .4);      // not all of them leave at once
      P[o] = lerp(D[o], SEAT[k][0] + Q[o] + (left ? -gap : gap), e); P[o + 1] = lerp(D[o + 1], SEAT[k][1] + Q[o + 1], e); P[o + 2] = lerp(D[o + 2], Q[o + 2] + .16 * own, e); P[o + 3] = lerp(D[o + 3], Q[o + 3] ? .0128 : .0112, e);
      K[o + 3] = Math.min(255, lerp(this.tone[m], (Q[o + 3] ? 47 : 32) * (own ? 1 + .9 * own : 1 - .78 * half), e));
    }
    this.send(); const S = new F.Strokes(), [x, y] = HALL;
    if (cut > .01) { for (let i = -2; i <= 2; i++) S.seg([i * x / 2, -y, 0], [i * x / 2, lerp(-y, y, cut), 0], C.sky, .5 * cut, 1.2); for (let j = -1; j <= 1; j++) S.seg([-x, j * y, 0], [lerp(-x, x, cut), j * y, 0], C.sky, .5 * cut, 1.2); }
    if (half > .01) S.path([[-x, 0, .02], [-x / 2, 0, .02], [-x / 2, y, .02], [-x, y, .02]], C.gold, half, 2.4, true); this.world.setLines('eighth', S.data);
  }
  pose(p, v) {
    const e = smooth(this.s / .55), q = clamp(p / .5, 0, 1), pitch = lerp(.8, 1.28, smooth(q)), far = [fit(1.36, 1.36 * Math.sin(pitch) + .12, v), fit(HALL[0] + .1, HALL[1] + .16, v)];
    return {yaw: lerp(lerp(-.3, .12, q), lerp(-.46, -.14, clamp((p - .4) / .6, 0, 1)), e), pitch: lerp(pitch, .1, e), dist: Math.exp(lerp(Math.log(far[0]), Math.log(far[1]), e)), ty: lerp(-.05, 0, e), fov: FOV};
  }
  look() { const e = smooth(this.s / .5); return {lines: [{name: 'walk', alpha: clamp(1 - this.s * 5, 0, 1), draw: this.walked}, {name: 'eighth', alpha: 1}], blur: lerp(2.4, 1.4, e), glow: .16, gain: lerp(1.1, 1, e), fog: lerp(.28, .2, e), mark: this.n, markGrow: lerp(4, 2.6, e)}; }
  tags() {
    if (this.s < .06) return super.tags(); const P = this.cloud.pos, o = this.n * 4, out = [{key: 'you', cls: 'you', text: fmt(this.n), at: [P[o], P[o + 1], P[o + 2]]}];
    if (this.s > .86) out.push({key: 'half', cls: 'gold count', text: '½', at: [-HALL[0] * .75, HALL[1], 0]}); return out;
  }
}

// ---- The prime map. Needs census.js (window.PRIME_DATA).
export class Census extends Scene {
  build() { this.D = window.PRIME_DATA; this.shape = 'torus'; const c = F.census(this.D); this.rank = c.rank; this.adopt(c.cloud); this.turned = 0; this.spot = c.cloud.pos; this.number(this.n); }
  // The points 4k to 4k + 3 stand for interval k + 1. Your light starts in its own interval, and you can walk it to any other.
  number(n) { this.n = n; this.k = n >> 2; }
  pick(k) { this.k = (k + 4096) % 4096; this.changed?.(this); }
  get light() { return this.k === this.n >> 2 ? this.n : this.k * 4; }
  form(shape, ms = 1100) { if (shape === this.shape) return; this.shape = shape; const c = F.census(this.D, shape); this.spot = c.cloud.pos; this.world.tween(this.slot, {pos: c.cloud.pos.slice(0, HALF)}, ms); this.changed?.(this); }
  frame(time, dt) { this.turned += dt * .045; return true; }
  pose(p, v) { const flat = this.shape === 'torus'; return {yaw: -.3 + this.turned + p * .7, pitch: lerp(.66, .4, p) * (flat ? 1 : .55), dist: fit(1.18, flat ? .92 : 1.16, v), fov: FOV}; }
  look() { return {blur: 3.4, glow: .16, mark: this.light, markGrow: 3.4}; }
  tags() { const o = this.light * 4; return [{key: 'interval', cls: 'you', text: `interval ${fmt(this.k + 1)}`, at: [this.spot[o], this.spot[o + 1], this.spot[o + 2]]}]; }
  tell(i) { if (i < 0) return ''; const k = i >> 2; return `Interval ${fmt(k + 1)} of 4,096 · ${fmt(this.D.counts[k])} primes`; }
}

// ---- The prime cube. Every pattern has two endings.
export class Cube extends Scene {
  build() { this.count = CAPACITY; const c = F.cube(0); this.adopt(c.cloud); this.high = F.cube(1).cloud.pos; this.low = c.cloud.pos.slice(); this.split = 0; }
  // 0 both endings at the parent, 1 the 32 x 32 x 32 cube, 2 the two endings apart
  open(s) {
    if (s === this.split) return; this.split = s; const P = this.cloud.pos, a = Math.min(1, s), b = Math.max(0, s - 1) * .5;
    for (let i = 0; i < CAPACITY; i++) { const o = i * 4 + 1; P[o] = lerp(this.low[o], this.high[o], a); P[o - 1] = this.low[o - 1] + (i >= COUNT ? b : -b) * 1.9; }
    this.send(1, 128); this.pair();
  }
  pair() { const q = i => { const o = i * 4, P = this.cloud.pos; return [P[o], P[o + 1], P[o + 2]]; }; this.ends = [q(this.n), q(this.n + COUNT)]; this.world.setLines('pair', new F.Strokes().seg(...this.ends, C.white, .9, 1.8).data); }
  number(n) { this.n = n; this.pair(); }
  at(p) { this.p = p; if (!this.ends) this.pair(); if (this.scrub !== false) this.open(2 * smooth(p * 1.15)); }
  pose(p, v) { const w = Math.max(0, this.split - 1); return {yaw: lerp(.72, .34, p), pitch: lerp(.5, .3, p), dist: fit(1.24 + w * .72, 1.3 - w * .16, v), fov: FOV}; }
  look() { return {lines: [{name: 'pair', alpha: 1}], blur: 3, glow: .15, gain: 1.05, scale: 1.05, mark: this.n, markGrow: 3.4}; }
  tags() { const w = this.split - 1; return w < .5 ? [] : [{key: 'no', cls: 'gold', text: 'composite at +90', at: [-.95 * w * 1, 1.02, 0]}, {key: 'yes', cls: 'teal', text: 'prime at +90', at: [.95 * w, 1.02, 0]}]; }
  tell(i) { if (i < 0) return ''; const m = i % COUNT, s = this.starts?.[i]; return `Pattern ${fmt(m)} · ${i >= COUNT ? 'prime' : 'composite'} at +90${s ? ` · starts at ${BigInt(s).toLocaleString('en-US')}` : ''}`; }
}

// ---- The 939 views. You stand inside a drum of pictures. Needs options {data, image}.
export class Views extends Scene {
  build() {
    const {data, image} = this.options, V = data.views, rows = 11, columns = Math.ceil(V.length / rows), R = 3.2, step = TAU / columns, w = R * step * .47, h = w * data.tile[1] / data.tile[0], out = new F.Cloud(), D = new Float32Array(V.length * 8);
    this.turned = 0; this.goal = null; this.rows = rows; this.columns = columns; this.R = R; this.V = V; this.home = D;
    V.forEach((v, i) => { const c = Math.floor(i / rows), r = i % rows, a = c * step, y = ((rows - 1) / 2 - r) * h * 2.13; D.set([R * Math.sin(a), y, -R * Math.cos(a), 1, w, h, i, a], i * 8); });
    for (let m = 0; m < COUNT; m++) {
      const i = m % V.length, o = i * 8, u = (m * .61803398875 % 1 - .5) * 2, q = (m * .7548776662 % 1 - .5) * 2, a = D[o + 7];
      out.put(m, D[o] + Math.cos(a) * u * w, D[o + 1] + q * h, D[o + 2] + Math.sin(a) * u * w, .012, [.55, .8, .86], .5);
    }
    this.adopt(out.fold()); this.world.setCards(D.slice(), {image, columns: data.columns, rows: data.size[1] / data.tile[1], width: data.size[0], height: data.size[1]}); this.half = [w, h];
  }
  // Pictures that match stay bright, the others step back.
  only(set) { this.set = set; this.lay(); }
  // A picture under the pointer comes toward you. The eye is at the center, so it grows without leaving its place.
  hot(i) { this.near = i; this.lift ??= new Map(); if (i >= 0 && !this.lift.has(i)) this.lift.set(i, 0); }
  lay() { const c = this.world.cards.data, H = this.home; for (let i = 0; i < this.V.length; i++) { const o = i * 8, e = smooth(this.lift?.get(i) ?? 0), k = 1 - .3 * e, on = !this.set || this.set.has(i) ? 1 : .07; c[o] = H[o] * k; c[o + 1] = H[o + 1] * k; c[o + 2] = H[o + 2] * k; c[o + 3] = on * (1 + e); } this.world.setCards(c); }
  // Turn toward one picture, or back to the slow way round.
  aim(i) { this.goal = i == null ? null : -this.home[i * 8 + 7]; }
  step(dt, now) {                                                             // answers to the visitor, so this also runs while the motion is paused
    let busy = false, changed = false; for (const [i, v] of this.lift ?? []) { const to = i === this.near ? 1 : 0; if (v === 1 && to) continue; const w = now ? to : v + (to - v) * (1 - Math.exp(-dt * 11)), done = Math.abs(w - to) < .004; changed = true; busy ||= !done; if (done && !to) this.lift.delete(i); else this.lift.set(i, done ? 1 : w); } if (changed) this.lay();
    const to = this.goal ?? 0, d = ((to - this.turned) % TAU + TAU * 1.5) % TAU - Math.PI; if (Math.abs(d) < .001) return busy; this.turned += now ? d : d * (1 - Math.exp(-dt * 3)); return true;
  }
  // The picture you looked for stands in the free half of the window.
  pose(p, v) { return {yaw: this.goal == null ? this.turned - .25 - p * 1.1 : this.turned - v.side * .28, pitch: 0, dist: .02, fov: v.tall ? .95 : .66, sx: 0, sy: 0, tx: 0, ty: 0, tz: 0}; }
  look(p) { const e = this.shown ?? 1; return {cards: e, grow: lerp(.9, 1, e), gain: 1 - e, blur: 0, fog: 0, glow: .05, mark: -1, shadeText: 1.2}; }
  tell(i) { return i < 0 ? '' : this.V[i][2]; }
}

export const SCENES = {drum: Drum, lantern: Lantern, graph: Graph, seats: Seats, tower: Tower, bowls: Bowls, dial: Dial, harp: Harp, forms: Eighth, census: Census, cube: Cube, views: Views};
