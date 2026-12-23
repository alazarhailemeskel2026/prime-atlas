// Prime Atlas · the 14-bit covering problem · the pictures
// Every light is one of the 16,384 strings, or one place, pair or view counted in the paper. Nothing is drawn by hand.
import {CAPACITY, clamp, lerp, smooth} from '../world/engine.js';
import * as M from '../world/math.js';
import * as F from '../world/forms.js';
import {Scene, Tower, FOV, bits} from '../world/scenes.js';
import {motion} from '../world/stage.js';
import {RINGS, choose, shared, owners, tally} from './code.js';

const {COUNT, pop, fmt, guesses} = M, {C, Cloud, Strokes, hex} = F, TAU = Math.PI * 2, {sin, cos, sqrt, min, max, floor, round, abs, exp, log1p, atan2, tan} = Math;
const mix = (a, b, t) => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t], frac = x => x - floor(x), GOLDEN = .6180339887498949;
const calm = ms => motion.reduced ? 0 : ms;                                  // no travel for visitors who asked for less motion
const many = (n, one, more = one + 's') => `${fmt(n)} ${n === 1 ? one : more}`;
const sphere = (i, n) => { const y = 1 - 2 * (i + .5) / n, a = TAU * frac(i * GOLDEN), r = sqrt(max(0, 1 - y * y)); return [r * cos(a), y, r * sin(a)]; };           // n even directions
const circle = (r, y, n = 16) => Array.from({length: n}, (_, i) => [r * sin(TAU * i / n), y, r * cos(TAU * i / n)]);
const WARM = hex('#ffe6bd'), GUESS = mix(C.gold, WARM, .25), LAMP = [hex('#ffc56e'), hex('#ffe2b0'), hex('#ffcf8a'), hex('#e9b36b'), hex('#b98a55')];
// The direction that points to the right on the screen, for labels beside a round solid.
const rightward = world => { const v = world.view, k = Math.hypot(v[0], v[8]) || 1; return [v[0] / k, v[8] / k]; };
// Where the camera has to stand so that these points just fill the free part of the screen, whatever its shape.
export const frame = (pts, v, yaw, pitch, fov = FOV) => {
  const cy = cos(yaw), sy = sin(yaw), cp = cos(pitch), sp = sin(pitch), t = tan(fov / 2), a = t * v.asp * v.aw, b = t * v.ah; let R = -1e9, L = -1e9, T = -1e9, B = -1e9, lo = 1e9, hi = -1e9;
  for (const [x, y, z] of pts) { const X = cy * x - sy * z, Y = cp * y - sp * (sy * x + cy * z), Z = cp * (sy * x + cy * z) + sp * y; R = max(R, Z + X / a); L = max(L, Z - X / a); T = max(T, Z + Y / b); B = max(B, Z - Y / b); lo = min(lo, Z); hi = max(hi, Z); }
  const X = a * (R - L) / 2, Y = b * (T - B) / 2, c = (lo + hi) / 2; return {yaw, pitch, fov, dist: max((R + L) / 2, (T + B) / 2) - c, tx: cy * X - sp * sy * Y + cp * sy * c, ty: cp * Y + sp * c, tz: -sy * X - sp * cy * Y + cp * cy * c};
};
// Room for the button in the corner, as a share of the height of the picture. It weighs more on a low screen.
const head = v => v.tall ? 0 : clamp(165 / innerHeight - .08, .05, .18);
const between = (p, q, t) => { const out = {}; for (const k in p) out[k] = k === 'dist' ? exp(lerp(Math.log(p.dist), Math.log(q.dist), t)) : lerp(p[k], q[k], t); return out; };

// ==== The opening. The tower with the best 16 guesses, and one more.
export const BEST17 = 199;
export class Night extends Tower {
  build() {
    super.build(); this.extra = null; const {light} = this.t;
    // What the 17th guess adds is teal.
    this.t.light = (reach, only) => { const dark = light(reach, only); if (this.list.length === 17) for (let m = 0; m < COUNT; m++) if (M.reach[m] > 4 && reach[m] <= 4) this.cloud.tint(m, reach[m] ? C.teal : C.aqua, reach[m] ? 1.7 : 3.4, .0116); return dark; };
  }
  add(w) { if (w === this.extra) return; this.extra = w; this.show(w === null || guesses.includes(w) ? guesses : [...guesses, w], calm(620)); }
  at(p) { this.p = p; if (this.scrub !== false) this.add(p < .34 ? null : p < .68 ? BEST17 : this.n); }
  number(n) { const mine = this.extra === this.n; this.n = n; if (mine) this.add(n); }
  // From the foot of the tower up to your own window.
  pose(p, v) {
    const e = smooth(p), turn = this.side() * Math.PI / 2, y = clamp(this.t.at[this.n][1], -.86, .8);
    return v.tall ? {yaw: turn + lerp(.62, .34, e), pitch: lerp(-.46, -.1, e), dist: lerp(2.3, 1.5, e), ty: lerp(-.02, y, e), fov: lerp(1.05, .8, e)}
      : {yaw: turn + lerp(.66, .36, e), pitch: lerp(-.6, -.1, e), dist: lerp(1.62, 1.42, e), ty: lerp(-.27, y, e), fov: lerp(1.2, .82, e)};
  }
  look() { return {...super.look(), markGrow: 1.5, shadeText: .9}; }
  tags() { return super.tags().map(t => ({...t, cls: t.cls + ' sign'})); }                   // the windows are bright, so the label gets a dark ground
}

// ==== One guess, then two. Every string stands at its true distance from both of them, measured in the 14-dimensional cube:
// the square root of the number of positions in which they differ. Strings at the same distances from both share a ring.
const SMALL = .62, ring = (d, i, j) => [sqrt(max(0, i + j - i * i / d)) * SMALL, (sqrt(d) / 2 - i / sqrt(d)) * SMALL], GLOW = [2.6, 1.6, 1.2, .86, .62], WIDE = [.036, .0136, .0128, .0122, .0116];
// Steps from 14 positions apart down to 1. The first five go quickly, because nothing is shared yet.
const STEPS = Array.from({length: 14}, (_, i) => i < 6 ? .05 * i : .25 + .75 * (i - 5) / 8);
export class Rings extends Scene {
  build() {
    this.adopt(new Cloud()); this.first = this.n; this.own = true; this.D = 14; this.second = 0; this.reach = 0; this.goal = null; this.maps = []; this.hulls = [];
    const key = Float64Array.from({length: COUNT}, (_, y) => frac(y * GOLDEN)); this.order = Uint16Array.from({length: COUNT}, (_, y) => y).sort((x, y) => key[x] - key[y]);
  }
  // Places for strings written relative to the first guess, when the second one differs in the first d positions.
  map(d) {
    if (this.maps[d]) return this.maps[d]; const out = new Float32Array(COUNT * 3), seen = new Uint16Array(225), mask = (1 << d) - 1;
    for (const y of this.order) { const i = pop[y & mask], j = pop[y] - i, s = i * 15 + j, t = TAU * ((seen[s]++ + .5) / (choose(d, i) * choose(14 - d, j)) + .381966 * s), [r, h] = ring(d, i, j); out[y * 3] = r * cos(t); out[y * 3 + 1] = h; out[y * 3 + 2] = r * sin(t); }
    return this.maps[d] = out;
  }
  // The outline of everything that is lit, and the outermost shared ring.
  hull(d) {
    if (this.hulls[d]) return this.hulls[d]; const pts = []; let gold = null, far = [0, 0];
    for (let i = 0; i <= d; i++) for (let j = 0; j <= 14 - d; j++) { const a = i + j < 5, b = d - i + j < 5; if (!a && !b && d < 13) continue; const [r, y] = ring(d, i, j); pts.push(...circle(r, y, 12)); if ((a || b) && r > far[0]) far = [r, y]; if (a && b && (!gold || r > gold[0])) gold = [r, abs(y)]; }
    pts.push([0, sqrt(d) * SMALL / 2 + .13, 0], [0, -sqrt(d) * SMALL / 2 - .1, 0]); return this.hulls[d] = {pts, gold, far};
  }
  // Scrolling chooses how many positions lie between the guesses. The strings then slide there and come to rest at a whole number.
  at(p) {
    this.p = p; if (this.scrub === false) return; const reach = clamp((p - .02) / .22, 0, 1) * 5, second = smooth((p - .3) / .06), u = clamp((p - .38) / .54, 0, 1), d = 14 - STEPS.findLastIndex(s => u >= s);
    if (d !== (this.goal ?? this.D)) this.goal = d; if (reach !== this.reach || second !== this.second) { this.reach = reach; this.second = second; this.layer.tween = null; this.paint(); }
  }
  get apart() { return round(this.D); }
  far(d) { this.scrub = false; this.goal = d; this.second = 1; this.reach = 5; }
  choose(x) { this.scrub = false; this.reach = 5; this.own = false; this.repaint(() => { this.first = x; this.write(); }, calm(1000)); }
  number(n) { this.n = n; if (this.own) this.repaint(() => { this.first = n; this.write(); }, calm(700)); }
  step(dt, now) { if (this.goal == null) return false; const d = this.goal - this.D; this.layer.tween = null; if (abs(d) < .004 || now) { this.D = this.goal; this.goal = null; } else this.D += clamp(d * (1 - exp(-dt * 8)), -dt * 9, dt * 9); this.paint(); return this.goal != null; }
  paint() { this.write(); this.send(); }
  write() {
    const {pos: P, col: K} = this.cloud, d0 = max(1, floor(this.D)), d1 = min(14, d0 + 1), e = clamp(this.D - d0, 0, 1), A = this.map(d0), B = this.map(d1), m0 = (1 << d0) - 1, m1 = (1 << d1) - 1, first = this.first, two = this.second, wide = clamp((14 - this.D) / 13, 0, 1), G = k => k < 5 ? GLOW[k] : 0, S = k => k < 5 ? WIDE[k] : 0, base = lerp(.34, .12, wide);
    for (let x = 0; x < COUNT; x++) {
      const y = x ^ first, o = x * 4, q = y * 3, k = pop[y], a = k < 5 ? clamp(this.reach - k, 0, 1) : 0, k0 = pop[y ^ m0], k1 = pop[y ^ m1], b = two * ((k0 < 5 ? 1 - e : 0) + (k1 < 5 ? e : 0)), both = a * b, one = max(a, b), g = max(a * G(k), two * lerp(G(k0), G(k1), e)), s = max(a * S(k), two * lerp(S(k0), S(k1), e));
      P[o] = A[q] + (B[q] - A[q]) * e; P[o + 1] = A[q + 1] + (B[q + 1] - A[q + 1]) * e; P[o + 2] = A[q + 2] + (B[q + 2] - A[q + 2]) * e; P[o + 3] = max(.0062, s * (1 + .16 * both));
      const c = one ? mix(mix(C.dim, C.teal, one), C.gold, both) : C.dim; K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, max(base * (1 - one), g * (1 + .3 * both)) * 63.75);
    }
  }
  pose(p, v) {
    const d0 = max(1, floor(this.D)), e = clamp(this.D - d0, 0, 1), s = (14 - this.D) / 13, yaw = .3 + p * .5, pitch = lerp(.2, .42, smooth(s * 1.2)), rx = cos(yaw), rz = -sin(yaw), room = d => { const {pts, far} = this.hull(d); return [...pts, ...(v.tall ? this.second < .5 ? [[rx * 1.5, 0, rz * 1.5]] : [] : [[rx * (far[0] + .42), 0, rz * (far[0] + .42)]])]; };
    return between(frame(room(d0), v, yaw, pitch), frame(room(min(14, d0 + 1)), v, yaw, pitch), e);
  }
  look() { return {blur: 2.2, glow: .2, fog: .2, gain: 1.05, mark: this.n, markGrow: this.first === this.n ? 1.2 : 2.6}; }
  tags() {
    const [rx, rz] = rightward(this.world), out = [], few = this.act?.view.tall, d = this.apart, root = sqrt(this.D) * SMALL / 2, at = (r, y) => [rx * r, y, rz * r], own = this.first === this.n;
    if (this.second < .3) { for (let k = 0; k < 15; k++) { if (few && k > 4) continue; const on = k < 5 && this.reach > k + .5, [r, y] = ring(14, k, 0); out.push({key: 'r' + k, cls: 'side tick' + (on ? ' lit' : ''), text: fmt(RINGS[k]), at: at(r + .09, y)}); } return out; }
    out.push({key: 'a', cls: own ? 'you' : 'teal', text: own ? fmt(this.n) : 'first guess', at: [0, root + .05, 0]}, {key: 'b', cls: 'teal under', text: 'second guess', at: [0, -root - .04, 0]});
    const both = shared(d), {gold, far} = this.hull(d); if (both && this.goal == null && !(few && d < 5)) out.push({key: 'both', cls: 'side gold', text: `${both} shared`, at: few ? at(gold[0] + .07, 0) : at(far[0] + .07, 0)});
    return out;
  }
  tell(i) { if (i < 0) return ''; const y = i ^ this.first, a = pop[y], b = pop[y ^ ((1 << this.apart) - 1)], say = (n, which) => n ? `${n} from the ${which} guess` : `the ${which} guess`; return `${bits(i)} · ${say(a, 'first')}` + (this.second > .5 ? `, ${say(b, 'second')}` : ''); }
}

// ==== All 16,384 windows on one flat wall, for lists of your own. Neighbors across or up differ in one position.
const ungray = g => { let v = 0; for (; g; g >>= 1) v ^= g; return v; }, PX = .0186, BACK = 2;
export const window_ = m => { let c = 0, r = 0; for (let j = 0; j < 7; j++) { c |= (m >> 2 * j & 1) << j; r |= (m >> 2 * j + 1 & 1) << j; } return [(ungray(c) - 63.5) * PX, (ungray(r) - 63.5) * PX]; };
export class Wall extends Scene {
  build() {
    const out = this.adopt(new Cloud()); this.from = new Float32Array(COUNT * 5); this.to = new Float32Array(COUNT * 5); this.wait = new Float32Array(COUNT); this.run = false; this.last = null;
    for (let m = 0; m < COUNT; m++) { const [x, y] = window_(m); out.put(m, x, y, BACK, .0068, C.dim, .5); } this.paintAll([], tally([]), null, true);
  }
  // Teal: reached once. Gold: reached more than once. Dark, with a small ember: missed. The change spreads from the new guess.
  paintAll(list, t, origin, now) {
    const {from, to, wait} = this, {pos: P, col: K} = this.cloud; this.list = list; this.t = t; this.last = origin;
    for (let x = 0; x < COUNT; x++) {
      const o = x * 4, q = x * 5, n = t.times[x], d = t.near[x]; for (let k = 0; k < 4; k++) from[q + k] = K[o + k]; from[q + 4] = P[o + 3]; wait[x] = origin == null ? .05 * min(5, d) : .085 * pop[x ^ origin];
      let c, g, s = .01; if (!list.length) { c = C.dim; g = .62; s = .0068; } else if (!n) { c = C.orange; g = .55; s = .0036; } else if (d === 0) { c = GUESS; g = 3.4; s = .0142; } else if (n === 1) { c = C.teal; g = [0, .98, .84, .68, .52][d]; } else { c = mix(C.gold, WARM, min(1, (n - 2) * .3)); g = [0, 0, .74, 1.05, 1.4, 1.7, 2, 2.3][min(7, n)]; }
      to[q] = c[0] * 255; to[q + 1] = c[1] * 255; to[q + 2] = c[2] * 255; to[q + 3] = min(255, g * 63.75); to[q + 4] = s;
    }
    this.clock = 0; this.run = true; if (now) { this.step(9); this.flush(); }
  }
  step(dt, now) {
    if (!this.run) return false; this.clock += now ? 9 : dt; const {from, to, wait} = this, {pos: P, col: K} = this.cloud, t = this.clock; let busy = false;
    for (let x = 0; x < COUNT; x++) { const u = clamp((t - wait[x]) * 4.2, 0, 1), o = x * 4, q = x * 5, e = u * u * (3 - 2 * u); if (u < 1) busy = true; for (let k = 0; k < 4; k++) K[o + k] = from[q + k] + (to[q + k] - from[q + k]) * e; P[o + 3] = from[q + 4] + (to[q + 4] - from[q + 4]) * e; }
    this.run = busy; this.dirty = true; return busy;
  }
  flush() { if (this.dirty) { this.dirty = false; this.send(); } }
  at(p) { this.p = p; if (this.scrub !== false) this.fill?.(clamp(floor(p * 1.5 * 17), 0, 16)); }
  pose(p, v) { const h = 64 * PX, top = h + .05 + 1.3 * head(v), e = smooth(p); return frame([[-h, -h, BACK], [h, -h, BACK], [-h, top, BACK], [h, top, BACK]], v, lerp(.5, .16, e), lerp(.16, .05, e)); }
  look() { return {wall: 1, square: 1, front: [0, 1], blur: 0, fog: .12, glow: .15, pane: [.0079, .0079], mark: this.n, markGrow: 1.5}; }
  tags() {
    const [x, y] = window_(this.n), out = [{key: 'you', cls: 'you sign', text: fmt(this.n), at: [x, y + .02, BACK]}];
    if (this.last != null && this.last !== this.n && this.list.includes(this.last)) { const [a, b] = window_(this.last), under = abs(a - x) < .5 && abs(b - y) < .16 && b <= y; out.push({key: 'last', cls: 'gold sign' + (under ? ' under' : ''), text: `guess ${this.list.indexOf(this.last) + 1}`, at: [a, b + (under ? -.02 : .02), BACK]}); }
    return out;
  }
  tell(i) {
    if (i < 0) return ''; const {list, t} = this, k = list.indexOf(i); if (k >= 0) return `${bits(i)} · guess ${k + 1}, select it to take it back`;
    const more = this.gain?.(i), n = t.times[i]; return `${bits(i)} · ${!list.length ? '' : n ? `reached by ${many(n, 'guess', 'guesses')}, ` : 'dark, '}${more ? `would light ${fmt(more)} more` : 'would light nothing new'}`;
  }
}

// ==== Step 1. The wall lies down. Each guess lights 1,471 places. A place that was lit already rises to the next sheet.
const LEVEL = [-1.12, .1, 1.02], EDGE = 64 * PX;
export class Sheets extends Scene {
  build() {
    this.count = CAPACITY; const out = this.adopt(new Cloud()); this.when = new Uint8Array(CAPACITY).fill(255); this.lift = new Uint8Array(CAPACITY); this.word = new Uint16Array(CAPACITY); let e = COUNT; const fresh = Array(16).fill(0), on = Array.from({length: 17}, () => [0, 0, 0]);
    for (let x = 0; x < COUNT; x++) { this.word[x] = x; owners[x].forEach((g, l) => { const i = l ? e++ : x; this.word[i] = x; this.when[i] = g; this.lift[i] = l; if (!l) fresh[g]++; for (let k = g + 1; k < 17; k++) on[k][l]++; }); }
    for (let i = 0; i < e; i++) { const [x, y] = window_(this.word[i]); out.put(i, x, LEVEL[this.lift[i]], -y, .01, C.dim, 0); } this.used = e; this.fresh = fresh; this.on = on; this.shown = -1;
    if (e !== COUNT + 7840 || on[16].join() !== '15696,7280,560') throw Error('Check failed: places');
  }
  at(p) { this.p = p; this.k = clamp((p - .02) / .8, 0, 1) * 16; if (this.k !== this.shown) { this.shown = this.k; this.paint(); } }
  get landed() { return min(16, floor(this.k + .5)); }
  paint() {
    const {pos: P, col: K} = this.cloud, k = this.k, end = clamp(k - 15, 0, 1);
    for (let i = 0; i < this.used; i++) {
      const o = i * 4, w = this.when[i], l = this.lift[i], u = clamp(k - w, 0, 1), e = u * u * (3 - 2 * u); let c, g, s;
      if (!l) { const miss = w === 255, on = miss ? end : e; c = mix(C.dim, miss ? C.orange : C.teal, on); g = lerp(.24, miss ? 1.7 : .5, on) + (miss ? 0 : 1.3 * u * (1 - u)); s = lerp(.0058, miss ? .0112 : .0104, on); }
      else { P[o + 1] = lerp(LEVEL[l - 1], LEVEL[l], e); c = C.gold; g = u ? lerp(.3, l > 1 ? 1.7 : .82, e) + 1.2 * u * (1 - u) : 0; s = l > 1 ? .0132 : .0106; }
      P[o + 3] = s; K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, g * 63.75);
    }
    this.send(3, 128);
  }
  pose(p, v) {
    const e = smooth(p), yaw = lerp(.86, .34, e), pitch = lerp(.72, .36, e), top = lerp(-.5, LEVEL[2], smooth(p * 1.6)), side = v.tall ? 0 : clamp(900 / innerWidth, .48, .75), pts = [];
    for (const y of [LEVEL[0], top]) for (const x of [-EDGE, EDGE]) for (const z of [-EDGE, EDGE]) pts.push([x, y, z]); for (const y of [LEVEL[1], top + 3.4 * head(v) * smooth(p * 1.6)]) for (const z of [-EDGE, EDGE]) pts.push([EDGE + side * cos(yaw), y, z - side * sin(yaw)]); return frame(pts, v, yaw, pitch);
  }
  look() { return {blur: 2, glow: .17, fog: .2, mark: this.n, markGrow: 2.2}; }
  tags() {
    if (this.act?.view.tall) return []; const n = this.on[this.landed], [rx, rz] = rightward(this.world), x = rx > 0 ? EDGE : -EDGE, z = rz > 0 ? EDGE : -EDGE, out = [], say = ['lit', 'lit again', 'a third time'];
    n.forEach((c, l) => { if (c) out.push({key: 's' + l, cls: 'side count ' + (l ? 'gold' : 'teal'), html: `<b>${fmt(c)}</b><br>${say[l]}`, at: [x + rx * .05, LEVEL[l], z + rz * .05]}); }); return out;
  }
  tell(i) { if (i < 0 || i >= this.used) return ''; const x = this.word[i], o = owners[x].map(g => g + 1); return `${bits(x)} · ${!o.length ? 'missed by all 16' : o.length === 1 ? `reached by guess ${o[0]} only` : `reached by guesses ${o.slice(0, -1).join(', ')} and ${o.at(-1)}`}`; }
}

// ==== Step 2. The 16 guesses as pillars, the 14 positions as floors. On each floor a line joins every two guesses that differ there.
const TURN = g => TAU * (g + .5) / 16, FLOOR = .176, HIGH = j => (j - 6.5) * FLOOR, PER = 17, SLOTS = 64, OUT = 1.02, LINKS = SLOTS * 14 * PER, NEED = 1080 / 64 - 1;        // each floor adds at most 64 differences, so 1,080 would be reached at this height
export class Floors extends Scene {
  build() {
    this.adopt(new Cloud()); this.on = Array.from({length: 14}, (_, j) => guesses.reduce((s, g, i) => s | (g >> j & 1) << i, 0)); this.first = [...this.on]; this.lanes = Array.from({length: 14}, () => Array(SLOTS).fill(null));
    this.aim = new Float32Array(COUNT * 3); this.tone = new Float32Array(COUNT); this.level = new Float32Array(COUNT); this.want = new Float32Array(COUNT); this.r = 0; this.pick_ = null; for (let j = 0; j < 14; j++) this.route(j); this.lay(); this.ease(0, true);
  }
  ones(j) { return pop[this.on[j]]; }
  pairs(j) { const t = this.ones(j); return t * (16 - t); }
  get total() { return this.on.reduce((s, _, j) => s + this.pairs(j), 0); }
  node(g, j, r = OUT) { return [r * sin(TURN(g)), HIGH(j), r * cos(TURN(g))]; }
  // Lines that stay keep their lights. Lights of a line that is gone move to a new one.
  route(j) {
    const s = this.lanes[j], w = this.on[j], keep = new Set(), free = []; s.forEach((q, i) => { if (q && (w >> q[0] ^ w >> q[1]) & 1) keep.add(q[0] * 16 + q[1]); else free.push(i); });
    for (let a = 0; a < 16; a++) for (let b = a + 1; b < 16; b++) if ((w >> a ^ w >> b) & 1 && !keep.has(a * 16 + b)) s[free.shift()] = [a, b]; for (const i of free) s[i] = null;
    s.forEach((q, i) => { for (let k = 0; k < PER; k++) { const m = (j * SLOTS + i) * PER + k, o = m * 3; if (!q) { this.want[m] = 0; continue; } const [a, b] = w >> q[0] & 1 ? q : [q[1], q[0]], A = this.node(a, j), B = this.node(b, j), u = (k + 1) / (PER + 1); for (let i = 0; i < 3; i++) this.aim[o + i] = A[i] + (B[i] - A[i]) * u; this.tone[m] = u; this.want[m] = 1; } });
    for (let g = 0; g < 16; g++) { const m = LINKS + j * 16 + g; this.aim.set(this.node(g, j), m * 3); this.want[m] = w >> g & 1; }
    this.moving = true;
  }
  lay() {
    const L = new Strokes(), O = new Strokes(); for (let j = 0; j < 14; j++) for (const q of this.lanes[j]) if (q) L.seg(this.node(q[0], j), this.node(q[1], j), C.teal, .085, 1, j / 14); this.world.setLines('covering-pairs', L.data);
    for (let j = 0; j < 14; j++) { const r = circle(OUT, HIGH(j), 64); r.forEach((a, i) => O.seg(a, r[(i + 1) % 64], C.dim, .5, 1, j / 14)); } for (let g = 0; g < 16; g++) for (let j = 0; j < 13; j++) O.seg(this.node(g, j), this.node(g, j + 1), C.dim, .6, 1, (j + 1) / 14); this.world.setLines('covering-pillars', O.data); this.bright(true);
    const N = new Strokes(), top = circle(OUT, HIGH(NEED), 64); top.forEach((a, i) => { if (i % 2) N.seg(a, top[(i + 1) % 64], C.orange, .95, 1.8); }); for (let g = 0; g < 16; g++) for (let k = 0; k < 7; k++) N.seg(this.node(g, 13 + (NEED - 13) * (k + .3) / 7), this.node(g, 13 + (NEED - 13) * (k + .75) / 7), C.orange, .4, 1); this.world.setLines('covering-needed', N.data);
  }
  // The floor in question gets its own bright lines.
  bright(force) { const j = this.floor_; if (!force && j === this.lit) return; this.lit = j; const L = new Strokes(), w = this.on[j]; for (const q of this.lanes[j]) if (q) { const [a, b] = w >> q[0] & 1 ? q : [q[1], q[0]]; L.seg(this.node(a, j), this.node(b, j), C.teal, .5, 1.2); } this.world.setLines('covering-floor', L.data); }
  flip(g, j) { this.scrub = false; this.on[j] ^= 1 << g; this.pick_ = {g, j}; this.route(j); this.lay(); }
  reset() { this.on = [...this.first]; this.pick_ = null; for (let j = 0; j < 14; j++) this.route(j); this.lay(); }
  at(p) { this.p = p; if (this.scrub !== false) { this.r = clamp(p / .74, 0, 1) * 14; this.dirty = true; } }
  get floor_() { return this.pick_ ? this.pick_.j : clamp(Math.ceil(this.r) - 1, 0, 13); }
  get done() { return this.pick_ ? 0 : smooth((this.p - .75) / .12); }
  step(dt, now) { if (this.r < 14 && this.scrub === false) { this.r = min(14, this.r + (now ? 14 : dt * 9)); this.dirty = true; } return this.moving ? this.ease(dt, now) : false; }
  ease(dt, now) {
    const {pos: P} = this.cloud, k = now ? 1 : 1 - exp(-dt * 7); let busy = false;
    for (let m = 0; m < COUNT; m++) { const o = m * 4, q = m * 3, d = this.want[m] - this.level[m]; for (let i = 0; i < 3; i++) { const e = this.aim[q + i] - P[o + i]; if (abs(e) > .0012) { P[o + i] += e * k; busy = true; } else P[o + i] = this.aim[q + i]; } if (abs(d) > .004) { this.level[m] += d * k; busy = true; } else this.level[m] = this.want[m]; }
    this.moving = busy; this.dirty = true; return busy;
  }
  flush() {
    this.bright(); if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, r = this.r, now = this.floor_, done = this.done;
    for (let m = 0; m < COUNT; m++) {
      const o = m * 4, chord = m < LINKS, j = chord ? floor(m / (SLOTS * PER)) : floor((m - LINKS) / 16), u = clamp(r - j, 0, 1), here = j === now ? 1 - done : 0; let c, g, s;
      if (chord) { const t = this.tone[m]; c = mix(C.gold, C.teal, smooth(t * 1.6)); g = this.level[m] * smooth(u * 1.4 - t * .4) * lerp(.1, .62, here); s = lerp(.0056, .0082, here); }
      else if (m < LINKS + 224) { const one = this.level[m]; c = mix(C.blue, C.gold, one); g = u * lerp(lerp(.6, 1.15, one), lerp(1.5, 2.5, one), max(here, done * .75)); s = lerp(.019, .024, one) * lerp(1, 1.35, max(here, done * .4)); }
      else { c = C.dim; g = 0; s = 0; }
      P[o + 3] = s; K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, g * 63.75);
    }
    this.send();
  }
  spot(i) { const m = i - LINKS; return m >= 0 && m < 224 ? {g: m % 16, j: floor(m / 16)} : null; }
  pose(p, v) {
    const r = clamp(this.r, 1, 14), y = HIGH(r - 1), yaw = .2 + p * .9, low = HIGH(max(0, r - 4.5)), near = frame([...circle(OUT * 1.1, y), ...circle(OUT, low), ...(v.tall ? [] : [[cos(yaw) * OUT * 1.55, y, -sin(yaw) * OUT * 1.55]])], v, yaw, lerp(.92, .74, p)), far = frame([...circle(OUT * 1.06, HIGH(0) - .04), ...circle(OUT * 1.06, HIGH(NEED) + .04 + 3.4 * head(v)), ...(v.tall ? [] : [[cos(yaw) * OUT * 1.62, 0, -sin(yaw) * OUT * 1.62]])], v, yaw, .17);
    return between(near, far, smooth((p - .72) / .2));
  }
  look() { const draw = clamp((this.r - 1) / 14, -.08, 1), d = this.done; return {lines: [{name: 'covering-pillars', alpha: 1, draw, step: 1 / 14}, {name: 'covering-pairs', alpha: lerp(.8, 1, d), draw, step: 1 / 14}, {name: 'covering-floor', alpha: 1 - d}, {name: 'covering-needed', alpha: d}], blur: 1.6, glow: .2, fog: .34, gain: 1.1, mark: -1}; }
  get sum() { let s = 0; for (let j = 0; j <= (this.pick_ ? 13 : this.floor_); j++) s += this.pairs(j); return s; }
  tags() {
    const few = this.act?.view.tall, short = few || innerWidth < 1200, j = this.floor_, w = this.on[j], [rx, rz] = rightward(this.world), beside = (y, r) => [rx * OUT * r, y, rz * OUT * r], out = [];
    if (this.done > .3) { out.push({key: 'sum', cls: 'side count gold', html: `<b>${fmt(this.sum)}</b>${short ? '' : '<br>differences'}`, at: beside(HIGH(13), 1.12)}, {key: 'need', cls: 'side count missed', html: `<b>1,080</b>${few ? '' : '<br>needed'}`, at: beside(HIGH(NEED), 1.12)}); return out; }
    if (few) return out; for (let g = 0; g < 16; g++) out.push({key: 'n' + g, cls: 'tick' + (w >> g & 1 ? ' gold' : ' zero'), text: String(w >> g & 1), at: this.node(g, j, OUT * 1.1)}); if (!this.pick_) out.push({key: 'sum', cls: 'side count gold', html: `<b>${fmt(this.sum)}</b>${short ? '' : '<br>differences'}`, at: beside(HIGH(j), 1.22)}); return out;
  }
  tell(i) { if (i < 0) return ''; const n = this.spot(i); if (n) return `Guess ${n.g + 1}, position ${n.j + 1}: ${this.on[n.j] >> n.g & 1}. Select it to flip this bit.`; const j = floor(i / (SLOTS * PER)), q = this.lanes[j]?.[floor(i / PER) % SLOTS]; return q ? `Guesses ${q[0] + 1} and ${q[1] + 1} differ in position ${j + 1}` : ''; }
}

// ==== Step 3. The computer-assisted part. One light for each way the other 16 guesses can lie around one guess.
// A corner stands for one kind of distance. A light sits at the mean of the corners of its 16 neighbors, so no two mixes share a place.
const R5 = 1.42, CORNER = Array.from({length: 5}, (_, a) => { const t = TAU * (a + .5) / 5; return [R5 * sin(t), R5 * cos(t)]; }), GROUND = -.92, TALL = .272;
export const KINDS = ['1 or 2', '3 or 4', '5 or 6', '7 or 8', '9 or more'], SHORT = ['1–2', '3–4', '5–6', '7–8', '9+'];
export const rise = excess => log1p(excess) * TALL;
export class Views extends Scene {
  build() {
    const {certificate: Q} = this.options, out = this.adopt(new Cloud()), kept = Q.profiles, seen = new Set(kept.map(p => p.n.join())), lost = Q.mixes.filter(n => !seen.has(n.join())), score = n => 3 * n[0] + 2 * n[1] + n[2] - n[4];
    this.rows = [...kept].sort((p, q) => score(p.n) - score(q.n) || q.margin - p.margin); this.lost = lost; this.low = this.rows.reduce((a, b) => b.margin < a.margin ? b : a);
    const place = n => { let x = 0, z = 0; n.forEach((k, a) => { x += k * CORNER[a][0] / 16; z += k * CORNER[a][1] / 16; }); return [x, z]; }, L = new Strokes(), O = new Strokes(), N = this.rows.length;
    this.rows.forEach((p, i) => { [p.x, p.z] = place(p.n); p.up = rise(Q.excess(p.margin)); p.at = i; const low = p === this.low; L.seg([p.x, GROUND, p.z], [p.x, GROUND + p.up, p.z], low ? C.gold : C.teal, low ? .9 : .085, low ? 1.6 : 1, i / N, 0, .85); });
    lost.forEach((n, i) => { const [x, z] = place(n); out.put(N + i, x, GROUND, z, .013, C.dim, 0); }); for (let i = N + lost.length; i < COUNT; i++) out.put(i, 0, GROUND, 0, 0, C.dim, 0);
    for (const e of [0, 1, 10, 100, 1000]) O.path(CORNER.map(([x, z]) => [x * 1.04, GROUND + rise(e), z * 1.04]), e ? C.dim : C.gold, e ? .2 : .85, e ? 1 : 1.6, true); for (const [x, z] of CORNER) O.seg([x * 1.04, GROUND, z * 1.04], [x * 1.04, GROUND + rise(1000), z * 1.04], C.dim, .2, 1); this.world.setLines('covering-stems', L.data); this.world.setLines('covering-frame', O.data);
    const cx = this.rows.reduce((s, p) => s + p.x, 0) / N, cz = this.rows.reduce((s, p) => s + p.z, 0) / N, part = new Map(); for (const p of this.rows) { const k = floor((atan2(p.x - cx, p.z - cz) / TAU + .5) * 32); if (!(part.get(k)?.up > p.up)) part.set(k, p); } this.crowd = [...part.values(), ...[...this.rows].sort((p, q) => q.up - p.up).slice(0, 24)]; this.draw = 0; this.fail = 0; this.first = 0;
  }
  at(p) { this.p = p; if (this.scrub === false) return; this.first = smooth(p / .12 + .35); this.fail = smooth((p - .14) / .16); this.draw = clamp((p - .3) / .42, 0, 1) * 1.12 - .12; this.dirty = true; }
  // The check runs again and lifts each light as soon as its own inequality has been evaluated.
  lift(done) { this.scrub = false; this.first = this.fail = 1; this.draw = done / this.rows.length * 1.12 - .12; this.dirty = true; }
  risen(i) { return smooth((this.draw - i / this.rows.length) / .12 + 1); }
  flush() {
    if (!this.dirty) return; this.dirty = false; const N = this.rows.length, out = this.cloud;
    this.rows.forEach((p, i) => { const u = this.risen(i), low = p === this.low, c = low ? C.gold : mix(C.dim, C.teal, u); out.put(i, p.x, GROUND + p.up * u, p.z, low ? lerp(.016, .042, u) : lerp(.0125, .0152, u), c, this.first * (low ? lerp(.5, 2.6, u) : lerp(.55, .8, u))); });
    for (let i = 0; i < this.lost.length; i++) out.tint(N + i, mix(C.dim, C.orange, min(1, this.fail * 2)), this.first * .55 * (1 + this.fail) * (1 - smooth(this.fail * 1.25 - .25)), lerp(.0125, .009, this.fail)); this.send();
  }
  pose(p, v) {
    const e = smooth((p - .26) / .5), a = atan2(this.low.x, this.low.z), yaw = a + lerp(-.3, .85, smooth(p)), pitch = lerp(1.32, .13, e);
    const r = 1.2 * (1.02 + (v.tall ? 22 : 68) / (innerWidth * v.aw)), up = GROUND + rise(1000) * smooth((p - .26) / .3); return frame([...CORNER.map(([x, z]) => [x * r, GROUND - .06, z * r]), ...CORNER.map(([x, z]) => [x * 1.04, up, z * 1.04]), ...this.crowd.map(q => [q.x, GROUND + q.up * this.risen(q.at) + .03, q.z])], v, yaw, pitch);
  }
  look() { return {lines: [{name: 'covering-frame', alpha: 1}, {name: 'covering-stems', alpha: 1, draw: this.draw, step: .12}], blur: 1.6, glow: .2, fog: .2, mark: -1}; }
  tags() {
    const few = this.act?.view.tall, [rx, rz] = rightward(this.world), {low} = this, v = this.world.view, wide = this.crowd.map(q => q.x * rx + q.z * rz), lo = min(...wide) - .12, hi = max(...wide) + .12, up = this.risen(low.at);
    // A corner behind the risen lights keeps its name to itself. A name close to the label of the gold light moves outward.
    const spot = at => this.world.shift ? this.world.project(...at) : null, tip = [low.x, GROUND + low.up * up + .03, low.z], T = up > .4 ? spot(tip) : null, apart = q => !T || !q || abs(q.x - T.x) > (few ? 40 : 58) || abs(q.y - T.y) > 22;       // no place on the screen before the first frame
    const name = (x, z) => { for (let r = 1.2; r < 1.62; r += .03) { const at = [x * r, GROUND - .03, z * r]; if (apart(spot(at))) return at; } return null; };
    const out = CORNER.flatMap(([x, z], a) => { const s = x * rx + z * rz, at = this.p > .5 && x * v[2] + z * v[10] < 0 && (few || s > lo && s < hi) ? null : name(x, z); return at ? [{key: 'c' + a, cls: 'tick', text: (few ? SHORT : KINDS)[a], at}] : []; }); if (up > .4) out.push({key: 'low', cls: 'gold', text: '+0.63', at: tip});
    if (this.p > .6 && !few) { let c = CORNER[0]; for (const q of CORNER) if (q[0] * rx + q[1] * rz > c[0] * rx + c[1] * rz) c = q; for (const e of [1, 10, 100, 1000]) out.push({key: 'h' + e, cls: 'side tick', text: '+' + fmt(e), at: [c[0] * 1.07, GROUND + rise(e), c[1] * 1.07]}); }
    return out;
  }
  static mix(n) { const list = n.map((k, a) => k ? `${k} at ${KINDS[a]}` : '').filter(Boolean); return list.length > 1 ? list.slice(0, -1).join(', ') + ' and ' + list.at(-1) : list[0]; }
  tell(i) { const N = this.rows.length; if (i < 0 || i >= N + this.lost.length) return ''; if (i >= N) return `${Views.mix(this.lost[i - N])} · leaves at least 128 dark on its own`; const p = this.rows[i], e = this.options.certificate.excess(p.margin); return `${Views.mix(p.n)} · ${e < 10 ? e.toFixed(2) : fmt(round(e))} repeats too many`; }
}

// ==== The prime patterns around the 16 guesses. A string reached by one guess sits around that guess, by two on the line between them, by three in the middle of the triangle.
// The 688 strings that no guess reaches form the outer shell.
const HUB = Array.from({length: 16}, (_, g) => { const top = g < 8, a = TAU * ((g % 8) + (top ? 0 : .5)) / 8, y = top ? .5 : -.5, r = .9; return [r * sin(a), y, r * cos(a)]; }), SHELL = 1.5;
export class Net extends Scene {
  build() {
    this.count = CAPACITY; const out = this.adopt(new Cloud()), at = this.at_ = Array(COUNT), solo = Array.from({length: 16}, () => [[], [], [], [], []]), edge = new Map(), miss = []; this.near = tally(guesses).near;
    for (let x = 0; x < COUNT; x++) { const o = owners[x]; if (!o.length) miss.push(x); else if (o.length === 1) solo[o[0]][pop[x ^ guesses[o[0]]]].push(x); else if (o.length === 2) { const k = o[0] * 16 + o[1]; if (!edge.has(k)) edge.set(k, []); edge.get(k).push(x); } }
    solo.forEach((shells, g) => shells.forEach((list, d) => list.forEach((x, i) => { const s = sphere(i, list.length), r = [0, .062, .098, .134, .166][d]; at[x] = HUB[g].map((v, k) => v + s[k] * r); out.put(x, ...at[x], d ? .0082 : .03, d ? C.teal : GUESS, d ? [0, 1, .8, .6, .5][d] : 2); })));
    for (const [k, list] of edge) { const a = k >> 4, b = k & 15, A = HUB[a], B = HUB[b], lean = x => pop[x ^ guesses[a]] - pop[x ^ guesses[b]]; list.sort((x, y) => lean(x) - lean(y) || x - y).forEach((x, i) => { const u = lerp(.17, .83, (i + .5) / list.length); at[x] = A.map((v, k) => v + (B[k] - v) * u); out.put(x, ...at[x], .0062, C.sky, .4); }); }
    for (let x = 0; x < COUNT; x++) { const o = owners[x]; if (o.length === 3) { at[x] = [0, 1, 2].map(k => (HUB[o[0]][k] + HUB[o[1]][k] + HUB[o[2]][k]) / 3); out.put(x, ...at[x], .0076, C.aqua, .8); } }
    // Each miss takes the free place on the shell that points most toward the guesses closest to it.
    const seat = miss.map((_, i) => sphere(i, miss.length)), free = new Set(seat.keys()); for (const x of miss) { const v = [0, 0, 0]; guesses.forEach((g, i) => { const w = 7 - pop[x ^ g]; for (let k = 0; k < 3; k++) v[k] += w * HUB[i][k]; }); let best = -1e9, to = 0; for (const i of free) { const s = seat[i], q = s[0] * v[0] + s[1] * v[1] + s[2] * v[2]; if (q > best) { best = q; to = i; } } free.delete(to); at[x] = seat[to].map(c => c * SHELL); out.put(x, ...at[x], .0118, C.orange, .85); }
    this.word = this.n; this.spot = [...at[this.n]]; this.moving = false; this.link();
  }
  closest(x = this.word) { const d = this.near[x]; return guesses.flatMap((g, i) => pop[x ^ g] === d ? [i] : []); }
  link() { const L = new Strokes(), miss = this.near[this.word] > 4; for (const g of this.closest()) L.seg(this.spot, HUB[g], miss ? C.orange : C.gold, miss ? .8 : .95, miss ? 1.4 : 2, 0, miss ? 12 : 0); this.world.setLines('covering-link', L.data); this.cloud.put(COUNT, ...this.spot, .036, C.gold, this.word === this.n && !this.moving ? 0 : 2.6); this.dirty = true; }
  go(x) { this.word = x; this.moving = true; }
  step(dt, now) { if (!this.moving) return false; const to = this.at_[this.word], k = now ? 1 : 1 - exp(-dt * 7); let far = 0; for (let i = 0; i < 3; i++) { this.spot[i] += (to[i] - this.spot[i]) * k; far = max(far, abs(to[i] - this.spot[i])); } if (far < .002) { this.spot = [...to]; this.moving = false; } this.link(); return this.moving; }
  flush() { if (this.dirty) { this.dirty = false; this.send(3, 65); } }
  number(n) { const mine = this.word === this.n; this.n = n; if (mine) this.go(n); }
  pose(p, v) { return frame([...circle(SHELL * .8, SHELL * .62, 10), ...circle(SHELL * .8, -SHELL * .62, 10), ...circle(SHELL, 0, 12)], v, .25 + p * .9, lerp(.46, .2, smooth(p))); }
  look() { return {lines: [{name: 'covering-link', alpha: 1}], blur: 2, glow: .2, fog: .3, mark: this.n, markGrow: 3.2}; }
  tags() {
    const near = this.closest(), d = this.near[this.word], miss = d > 4, few = this.act?.view.tall, low = this.spot[1] < near.reduce((s, g) => s + HUB[g][1], 0) / near.length, out = near.slice(0, few ? 2 : 16).map(g => ({key: 'g' + g, cls: 'gold' + (HUB[g][1] < 0 ? ' under' : ''), text: g.toString(2).padStart(4, '0'), at: HUB[g].map((v, k) => k === 1 ? v + (v > 0 ? .17 : -.17) : v)}));
    out.push({key: 'here', cls: (this.word === this.n ? 'you' : miss ? 'missed' : 'gold') + (low ? ' under' : ''), text: d ? `${d} ${d === 1 ? 'error' : 'errors'}` : 'no error', at: this.spot}); return out;
  }
  tell(i) { if (i < 0) return ''; const x = i < COUNT ? i : this.word, d = this.near[x], p = window.PRIME_DATA?.anchors[x]; return `Pattern ${fmt(x)}${p ? ` · example prime ${BigInt(p).toLocaleString('en-US')}` : ''} · ${d > 4 ? `missed, ${d} errors` : d ? many(d, 'error') : 'one of the 16 guesses'}`; }
}

// ==== Inside the tower, lit by the first guesses of the known list of 28.
export class Shaft extends Scene {
  build() { this.t = F.tower(); this.adopt(this.t.cloud); this.k = 0; this.set(18, 0); }
  set(k, ms = 420) {
    if (k === this.k) return; this.k = k; const t = tally(M.cover28.slice(0, k)); this.repaint(() => { for (let m = 0; m < COUNT; m++) { const n = t.times[m], d = t.near[m]; if (!n) this.cloud.tint(m, C.orange, .7, .0034); else this.cloud.tint(m, LAMP[d], (d ? [0, 1, .78, .6, .42][d] : 2.8) * lerp(.8, 1.35, min(1, (n - 1) / 4)), .01); } }, calm(ms));
  }
  at(p) { this.p = p; if (this.scrub !== false) this.set(18 + clamp(floor((p - .04) / .8 * 11), 0, 10)); }
  pose(p, v) { const e = smooth(p), pitch = lerp(-1.02, -1.16, e), dist = .34; return {yaw: .42 + e * 1.15, pitch, dist, ty: lerp(-1.02, -.35, e) + dist * .85, fov: v.tall ? 1.15 : 1.22, sx: v.tall ? 0 : v.sx * .86, sy: v.tall ? v.sy : -.06}; }
  look() { return {wall: 1, square: 1, front: [0, 1], blur: 0, fog: .42, glow: .2, pane: F.PANE, mark: this.n, markGrow: 1.4, shadeText: 1.25}; }
  tags() { return [{key: 'you', cls: 'you sign', text: fmt(this.n), at: this.t.at[this.n]}]; }
  tell(i) { if (i < 0) return ''; const list = M.cover28.slice(0, this.k), n = list.filter(g => pop[g ^ i] < 5).length; return `${bits(i)} · ${n ? `reached by ${many(n, 'guess', 'guesses')}` : 'dark'}`; }
}
