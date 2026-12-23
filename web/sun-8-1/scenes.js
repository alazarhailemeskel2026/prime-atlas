// Prime Atlas · Sun’s Conjecture 8.1 · the pictures
// Every light is computed from the forms of discriminant −128 or from the infinite family. Nothing is drawn by hand.
import {clamp, lerp, smooth} from '../world/engine.js';
import * as M from '../world/math.js';
import * as F from '../world/forms.js';
import {Scene, Forms, FOV, triple} from '../world/scenes.js';

const {COUNT, fmt} = M, {C, Cloud, Strokes} = F, {PI, sin, cos, tan, sqrt, min, max, floor, ceil, round, abs, hypot, atan2, exp, log, sign} = Math, TAU = PI * 2;
export const FOUR = M.classes128, NAMES = ['gold', 'violet', 'blue', 'teal'], HUE = [C.gold, C.violet, C.sky, C.teal];
const mix = (a, b, t) => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t], line = name => 'sun-' + name;
const need = (ok, why) => { if (!ok) throw Error('Check failed: ' + why); };
const ease = (v, to, dt, now, rate) => { const d = to - v; return now || abs(d) < .002 ? to : v + d * (1 - exp(-dt * rate)); };
const part = (p, a, b) => smooth((p - a) / (b - a));                              // 0 before a, 1 after b
const paint = (K, o, c, glow) => { K[o] = c[0] * 255; K[o + 1] = c[1] * 255; K[o + 2] = c[2] * 255; K[o + 3] = min(255, glow * 63.75); };
export const minus = v => String(v).replace('-', '−');

// The camera that fills the free part of the screen with the given places, with equal margins on both sides.
// room: extra space for labels at the top, right, bottom and left, in pixels of a screen 1,700 pixels wide. low: twice the height that stays free at the bottom of a tall screen.
const inner = v => clamp(v.tall ? 1 + v.sy * innerWidth / v.asp / 57.6 : (v.ah - .84) / .04, 0, 1);                    // 1 once the visitor has stepped inside
const compose = (places, {yaw, pitch, fov = FOV, room = [0, 0, 0, 0], low = 174}, v) => {
  const W = innerWidth, H = W / v.asp, u = clamp(W / 1700, .6, 1.2), page = 1 - inner(v), head = 1 - (v.tall ? 86 : 280) / H, foot = 1 - (v.tall ? low : 124) / H, t = tan(fov / 2), wide = px => t * v.asp * (v.aw - 2 * px * u / W), high = (free, px) => t * (free - 2 * px * u / H);
  const R = wide(room[1]), L = wide(room[3]), T = high(lerp(v.ah, head, page), room[0]), B = high(lerp(min(v.ah, 1 - 136 / H), foot, page), room[2]), cy = cos(yaw), sy = sin(yaw), cp = cos(pitch), sp = sin(pitch);
  const X = [], Y = [], N = []; for (const [x, y, z] of places) { X.push(cy * x - sy * z); Y.push(cp * y - sp * (sy * x + cy * z)); N.push(sp * y + cp * (sy * x + cy * z)); }
  const reach = (Q, far, s) => Q.reduce((m, q, i) => max(m, s * q + far * N[i]), -1e9), a = reach(X, R, 1), b = -reach(X, L, -1), c = reach(Y, T, 1), d = -reach(Y, B, -1), dist = max((a - b) / (R + L), (c - d) / (T + B));
  const middle = (Q, lo, hi, far, near) => { for (let i = 0; i < 22; i++) { const m = (lo + hi) / 2; let p = -1e9, q = -1e9; for (let j = 0; j < Q.length; j++) { const e = (Q[j] - m) / (dist - N[j]); p = max(p, e / far); q = max(q, -e / near); } if (p > q) lo = m; else hi = m; } return (lo + hi) / 2; };
  const h = middle(X, a - R * dist, b + L * dist, R, L), e = middle(Y, c - T * dist, d + B * dist, T, B); return {yaw, pitch, roll: 0, dist, tx: h * cy - e * sp * sy, ty: e * cp, tz: -h * sy - e * sp * cy, fov};
};
const circle = (r, y = 0, n = 24) => Array.from({length: n}, (_, i) => [r * cos(TAU * i / n), y, r * sin(TAU * i / n)]);

// ==== A form as a lattice. Light (x, y) stands at x·u + y·v, and the square of its distance from the middle is ax² + Bxy + cy².
// The cell with the sides u and v has the area √32 for every form of discriminant −128.
const {AREA} = F.LATTICE;
export const {basis, value, nearest} = F.LATTICE;
// The lights of a class in the opening keep their color in the pictures that show the four classes side by side.
let teams = null; const team = () => teams ??= (() => { const T = [[], [], [], []], rest = []; M.allForms().forEach(({id}, m) => (T[id].length < COUNT / 4 ? T[id] : rest).push(m)); for (const t of T) while (t.length < COUNT / 4) t.push(rest.pop()); return T; })();

// ==== The opening. The forms from the homepage, lifted apart into their four classes. The white path never leaves its layer.
const GAP = .8;
export class Layers extends Forms {
  build() { this.off = [0, 0, 0, 0]; super.build(); this.rest = new Float32Array(COUNT); this.kind = new Uint8Array(COUNT); for (let m = 0; m < COUNT; m++) { this.rest[m] = this.cloud.pos[m * 4 + 1]; this.kind[m] = this.m.list[m].id; } need(this.m.tally.join() === '4110,4102,4102,4070', 'forms in each class'); this.dirty = true; }
  number(n) { this.n = n; const r = M.reduceForm(...this.form()); this.path = r.path; this.id = r.id; this.dirty = true; }
  at(p) { this.p = p; for (let k = 0; k < 4; k++) this.off[k] = (1.5 - k) * GAP * part(p, .06 + .05 * (k % 3 ? 1 : 0), .56); this.dirty = true; }
  get apart() { return part(this.p, .06, .56); }
  get walked() { return part(this.p, .6, .96); }
  flush() {
    if (!this.dirty || !this.rest) return; this.dirty = false; const P = this.cloud.pos; for (let m = 0; m < COUNT; m++) P[m * 4 + 1] = this.rest[m] + this.off[this.kind[m]]; this.send(1);
    const s = new Strokes(), y0 = this.off[this.id], pts = this.path.map(f => { const [x, y, z] = this.m.at(f); return [x, y + y0 + .012, z]; }); pts.slice(1).forEach((q, i) => s.seg(pts[i], q, C.white, .95, 2, i / (pts.length - 1))); this.world.setLines(line('walk'), s.data);
  }
  pose(p, v) { const e = part(p, .02, .7); return compose(this.off.flatMap(y => circle(1.29, y + .1)), {yaw: lerp(-.3, .16, e), pitch: lerp(1.02, .36, e), room: [10, lerp(10, v.tall ? 60 + 80 * inner(v) : 96, e), 10, 10]}, v); }
  look() { return {lines: [{name: line('walk'), alpha: 1, draw: this.walked}], blur: 2.2, glow: .17, gain: lerp(1.1, 1.3, this.apart), mark: this.n, markGrow: 4}; }
  tags(p) {
    const {pos} = this.cloud, o = this.n * 4, out = [{key: 'you', cls: 'you', text: fmt(this.n), at: [pos[o], pos[o + 1], pos[o + 2]]}], yaw = lerp(-.3, .16, part(p, .02, .7));
    if (this.apart > .8) FOUR.forEach((f, k) => out.push({key: 'k' + k, cls: 'side ' + NAMES[k], text: triple(f), at: [1.33 * cos(yaw), this.off[k] + .12, -1.33 * sin(yaw)]})); return out;
  }
}

// ==== Four forms, one discriminant. Contour maps on the same grid of whole numbers: ring k holds the places where the form equals k, for k = 1 to 32.
// First the four maps lie in the layers of the opening. At the end they face the visitor, the two in the middle side by side.
const UNIT = .2, WIDE = [6, 3, 3, 3], DEEP = [1, 2, 2, 2], RINGS = 32, FACE = [[0, 4.05], [-3.85, .2], [3.85, .2], [0, -4.5]];
// Sixteen places of every outer ring, for the camera.
const EDGE = FOUR.map(f => { const [r, s, h] = basis(f); return Array.from({length: 16}, (_, i) => { const t = TAU * i / 16, y = 1.04 * sqrt(RINGS) * sin(t) / h; return [(1.04 * sqrt(RINGS) * cos(t) - y * s) / r, y]; }); });
export const PAIRS = [[0, 1], [3, 1], [3, -1], [1, -2]]; PAIRS.forEach(([x, y], k) => need(value(FOUR[k], x, y) === RINGS, 'level 32'));
export class Maps extends Scene {
  build() {
    this.adopt(new Cloud()); const N = COUNT; this.gx = new Float32Array(N); this.gy = new Float32Array(N); this.form = new Uint8Array(N); this.level = new Uint8Array(N); this.what = new Uint8Array(N); this.w = [1, 1, 1, 1]; this.sel = -1; this.face = 0; this.values = [];
    // what: 0 a grid point outside the outer ring, 1 inside, 2 on it, 3 a ring through a grid point, 4 any other ring.
    FOUR.forEach((f, k) => {
      const T = team()[k], [r, s, h] = basis(f), hit = new Map(); let i = 0; const put = (x, y, level, what) => { const m = T[i++]; this.gx[m] = x; this.gy[m] = y; this.form[m] = k; this.level[m] = level; this.what[m] = what; };
      for (let y = -DEEP[k]; y <= DEEP[k]; y++) for (let x = -WIDE[k]; x <= WIDE[k]; x++) { const v = value(f, x, y); put(x, y, min(v, 255), v > RINGS ? 0 : v === RINGS ? 2 : 1); if (v && v <= RINGS && !hit.has(v)) hit.set(v, [x, y]); }
      this.values.push([...hit.keys()].sort((a, b) => a - b)); const room = COUNT / 4 - i, sum = Array.from({length: RINGS}, (_, j) => sqrt(j + 1)).reduce((a, b) => a + b); let done = 0;
      for (let q = 1; q <= RINGS; q++) { const n = q === RINGS ? room - done : round(room * sqrt(q) / sum), g = hit.get(q), from = g ? atan2(g[1] * h, g[0] * r + g[1] * s) : 0; done += n; for (let j = 0; j < n; j++) { const t = from + TAU * j / n, y = sqrt(q) * sin(t) / h; put((sqrt(q) * cos(t) - y * s) / r, y, q, g ? 3 : 4); } }
    });
    need(this.values.map(v => v.length).join() === '6,7,7,5', 'values up to 32'); this.dirty = true;
  }
  choose(k) { this.scrub = false; this.sel = k; this.dirty = true; }
  at(p) { this.p = p; if (this.scrub !== false) this.sel = p < .16 || p > .6 ? -1 : min(3, floor((p - .16) / .11)); this.face = part(p, .6, .92); this.dirty = true; }
  step(dt, now) { let busy = false; for (let k = 0; k < 4; k++) { const to = this.sel < 0 || this.sel === k ? 1 : .16; if (this.w[k] !== to) { this.w[k] = ease(this.w[k], to, dt, now, 9); busy = this.dirty = true; } } return busy; }
  // Where the point (x, y) of map k is. The maps turn up like the slats of a blind.
  spot(x, y, k) { const {face} = this, a = face * PI / 2, [cx, cy] = FACE[k]; return [(x + cx * face) * UNIT, lerp((1.5 - k) * .52, cy * UNIT, face) + y * UNIT * sin(a), -y * UNIT * cos(a)]; }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, {w} = this, a = this.face * PI / 2, up = UNIT * sin(a), away = -UNIT * cos(a), mid = [0, 1, 2, 3].map(k => this.spot(0, 0, k)), grid = mix(C.dim, C.sky, .2);
    for (let m = 0; m < COUNT; m++) {
      const o = m * 4, k = this.form[m], q = this.what[m], on = w[k], y = this.gy[m]; P[o] = mid[k][0] + this.gx[m] * UNIT; P[o + 1] = mid[k][1] + y * up; P[o + 2] = y * away;
      P[o + 3] = q === 0 ? .0115 : q === 1 ? .023 : q === 2 ? .058 * (.55 + .45 * on) : q === 3 ? .0086 : .006; paint(K, o, q ? HUE[k] : grid, q === 0 ? .42 * (.4 + .6 * on) : q === 1 ? 1.05 * on : q === 2 ? 1.25 * on : q === 3 ? .9 * on : .24 * on);
    }
    this.send(); const L = new Strokes(); FOUR.forEach((f, k) => { const [r, s, h] = basis(f); L.path(Array.from({length: 128}, (_, i) => { const t = TAU * i / 128, y = sqrt(RINGS) * sin(t) / h; return this.spot((sqrt(RINGS) * cos(t) - y * s) / r, y, k); }), HUE[k], w[k], 2, true); }); this.world.setLines(line('level'), L.data);
  }
  pose(p, v) { const e = this.face; return compose(EDGE.flatMap((ring, k) => ring.map(([x, y]) => this.spot(x, y, k))), {yaw: lerp(.5, .1, e), pitch: lerp(.44, .08, e), room: v.tall ? [8, 10, 8, 10] : [26, 24, 26, 24]}, v); }
  look() { return {lines: [{name: line('level'), alpha: .95}], blur: 1.8, glow: .18, gain: 1.1, mark: -1}; }
  tags() {
    // Every point has a name when the maps are large enough. On small pictures each map only has its form, under its lowest place.
    const out = [], end = this.face > .85 && this.p > .6, a = this.world.project(...this.spot(0, 0, 0)), b = this.world.project(...this.spot(1, 0, 0)), all = end && a && b && hypot(a.x - b.x, a.y - b.y) > 38; FOUR.forEach((f, k) => {
      const on = this.sel === k || this.sel < 0 && all, [x, y] = PAIRS[k]; if (on) for (const s of [1, -1]) out.push({key: `p${k}${s}`, cls: (s * y > 0 ? '' : 'under ') + NAMES[k], text: `(${minus(s * x)}, ${minus(s * y)})`, at: this.spot(s * x, s * y, k)});
      if (end && (all || this.sel !== k)) out.push({key: 'n' + k, cls: (all ? 'side ' : 'under ') + NAMES[k], text: triple(f), at: all ? this.spot(k === 2 ? 1.4 : -WIDE[k], k ? 2 : 1, k) : this.spot(f[1] / (2 * sqrt(f[0])), -sqrt(f[0]), k)});
    }); return out;
  }
  tell(i) { if (i < 0) return ''; const k = this.form[i], f = FOUR[k]; if (this.what[i] > 2) return `${triple(f)} equals ${this.level[i]} on this ring`; const x = this.gx[i], y = this.gy[i]; return `${triple(f)} at (${minus(x)}, ${minus(y)}) is ${fmt(value(f, x, y))}`; }
}

// ==== Two of them are mirror images. The lattice of [3, −2, 11] turns over the lattice of [3, 2, 11]. Gold marks lights that meet.
// The cosine of a turn at which other lights than the center meet is a fraction. MEET lists the turns at which most lights meet: cosine and one light in k.
export const MEET = [[1, 1, 3], [31, 33, 11], [23, 27, 18], [41, 57, 19], [1, 3, 2], [-7, 57, 19], [-1, 3, 18], [-17, 33, 11], [-7, 9, 3], [-1, 1, 3]].map(([p, q, k]) => ({deg: Math.acos(p / q) * 180 / PI, k}));
export const turnTo = deg => MEET.find(m => abs(m.deg - deg) < .5)?.deg ?? round(deg), BEST = MEET.find(m => m.k === 2).deg;                        // one of these turns, or a whole number of degrees
const SHEET = 3600;
// How bright a light is at the squared distance d from the nearest light of the other sheet: 1 when they meet, at most .3 when they almost meet.
// The number near lets the gold grow out of the center while the sheet comes to a turn at which lights meet. At every other turn it is almost 0.
const glow = (d, near) => d > .16 ? 0 : .3 * (1 - d / .16) ** 2 + .7 * Math.exp(-d / near);
export class Turn extends Scene {
  build() {
    this.adopt(new Cloud()); const L = nearest(FOUR[1], SHEET), n = this.lights = L.length, [r, s, h] = basis(FOUR[1]), R = sqrt(L[n - 1][2]); this.scale = 1.235 / R; this.X = new Float64Array(n); this.Y = new Float64Array(n); this.side = 0; for (const [x, y] of L) this.side = max(this.side, abs(x), abs(y)); const W = this.W = 2 * this.side + 1;
    this.table = new Int16Array(W * W).fill(-1); L.forEach(([x, y], i) => { this.X[i] = x * r + y * s; this.Y[i] = y * h; this.table[(x + this.side) * W + this.side - y] = i; });          // the blue light (x, −y) is the mirror image of the violet light (x, y)
    this.near = new Float32Array(n); this.angle = this.goal = this.over = this.want = 0; const T = team(); this.who = [...T[0], ...T[1], ...T[2], ...T[3]]; this.list = L; this.from = new Uint16Array(COUNT); this.who.forEach((m, i) => this.from[m] = i); this.dirty = true; need(n % 2 === 1, 'whole circles around one light');
  }
  // The visitor turns the sheet.
  turn(deg) { this.scrub = false; this.goal = turnTo(deg); this.want = 0; this.dirty = true; }
  flip(on = !this.want) { this.scrub = false; this.want = on ? 1 : 0; this.dirty = true; }
  at(p) { this.p = p; if (this.scrub === false) return; this.goal = turnTo(BEST * part(p, .08, .5)); this.want = this.over = part(p, .6, .95); if (this.over) this.angle = this.goal; this.dirty = true; }
  step(dt, now) { let busy = false; if (this.angle !== this.goal) { this.angle = ease(this.angle, this.goal, dt, now, 9); busy = this.dirty = true; } if (this.over !== this.want) { const d = this.want - this.over, s = dt / 1.5; this.over = now || abs(d) <= s ? this.want : this.over + sign(d) * s; busy = this.dirty = true; } return busy; }
  // The sheet lies turned by its angle. To turn it over it swings around the line at half that angle, which carries every light to its mirror image.
  get swing() { const th = this.angle * PI / 180, psi = PI * smooth(this.over), cp = cos(psi), sp = sin(psi), dx = cos(th / 2), dy = -sin(th / 2); return (x, y) => { const A = x * dx + y * dy, B = y * dx - x * dy; return [A * dx - B * cp * dy, A * dy + B * cp * dx, B * sp]; }; }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {X, Y, W, side, table, near: H, who, lights: n, swing} = this, S = this.scale, {pos: P, col: K} = this.cloud, th = this.angle * PI / 180, c = cos(th), s = sin(th), psi = PI * smooth(this.over), r3 = sqrt(3), h = AREA / r3, half = COUNT / 2, near = this.over > .5 || MEET.some(m => abs(m.deg - this.angle) < .5) ? 3e-4 : 1e-12; H.fill(0);
    const put = (m, x, y, z, g, base) => { const o = m * 4, q = min(1, g * 1.4); P[o] = x * S; P[o + 1] = z * S; P[o + 2] = -y * S; P[o + 3] = .0125 + .0085 * g; for (let a = 0; a < 3; a++) K[o + a] = (base[a] + (C.gold[a] - base[a]) * q) * 255; K[o + 3] = (.5 + .62 * g) * 63.75; };
    for (let i = 0; i < n; i++) {
      let x = X[i] * c + Y[i] * s, y = Y[i] * c - X[i] * s, z = 0; if (psi) [x, y, z] = swing(x, y);
      const j = y / h, j0 = floor(j); let best = 9, at = -1; for (let q = j0; q < j0 + 2; q++) { const u = (x - q / r3) / r3, k = round(u), ex = (u - k) * r3, ey = (j - q) * h, d = ex * ex + ey * ey; if (d < best) { best = d; at = abs(k) <= side && abs(q) <= side ? table[(k + side) * W + q + side] : -1; } }
      const g = at < 0 ? 0 : glow(best + z * z, near); if (at >= 0 && g > H[at]) H[at] = g; put(who[i], x, y, z, g, HUE[1]);
    }
    for (let i = 0; i < n; i++) put(who[half + i], X[i], -Y[i], 0, H[i], HUE[2]);
    for (let i = n; i < half; i++) for (const q of [0, half]) { const o = who[q + i] * 4, from = who[q + i % n] * 4; for (let a = 0; a < 4; a++) { P[o + a] = P[from + a]; K[o + a] = K[from + a]; } P[o + 3] = 0; } this.send();
    const L = new Strokes(), rim = 1.285, ring = r => Array.from({length: 144}, (_, i) => [r * cos(TAU * i / 144), r * sin(TAU * i / 144)]), flat = ([x, y]) => [x, 0, -y], lift = ([x, y]) => { const [a, b, z] = swing(x, y); return [a, z, -b]; }, hand = r => [r * c, -r * s];
    L.path(ring(rim).map(flat), C.sky, .55, 1.3, true); L.path(ring(rim).map(lift), C.violet, .85, 1.6, true); L.seg([rim, 0, 0], [rim + .1, 0, 0], C.sky, .9, 2); L.seg(lift(hand(rim)), lift(hand(rim + .1)), C.violet, 1, 2.4);
    if (th > .02) { const n = max(2, ceil(th * 24)); L.path(Array.from({length: n + 1}, (_, i) => { const a = -th * i / n; return flat([(rim + .05) * cos(a), (rim + .05) * sin(a)]); }), C.gold, .9 * (1 - this.over), 2); } this.world.setLines(line('rims'), L.data); this.hand = lift(hand(rim + .17));
  }
  pose(p, v) { const e = sin(PI * smooth(this.over)), {swing} = this, edge = Array.from({length: 16}, (_, i) => { const [x, y, z] = swing(1.31 * cos(TAU * i / 16), 1.31 * sin(TAU * i / 16)); return [x, z, -y]; }); return compose([...circle(1.36), ...edge], {yaw: lerp(.1, -.25, this.over), pitch: lerp(1.16, .7, e), room: [16, 60, 16 + 50 * inner(v), 16]}, v); }
  look() { return {lines: [{name: line('rims'), alpha: 1}], blur: 1.6, glow: .15, gain: 1.05, mark: -1}; }
  tags() { return this.over > .02 || !this.hand ? [] : [{key: 'turn', cls: 'gold tick', text: `${this.shown}°`, at: this.hand}]; }
  get shown() { const a = this.angle; return abs(a - round(a)) < .005 ? String(round(a)) : a.toFixed(2); }
  tell(m) { if (m < 0) return ''; const half = COUNT / 2, i = this.from[m], still = i >= half, q = this.list[still ? i - half : i]; if (!q) return ''; const f = FOUR[still ? 2 : 1], x = q[0], y = still ? 0 - q[1] : q[1]; return `${triple(f)} at (${minus(x)}, ${minus(y)}) is ${fmt(value(f, x, y))}`; }
}

// ==== The workbench. The lights are the lattice of one class and stay where they are. Every form of the class is a cell with a corner in the middle.
export const step = {                                                             // columns (p, r) and (q, s): the new sides are pu + rv and qu + sv
  'x+y': [1n, 0n, 1n, 1n], 'x-y': [1n, 0n, -1n, 1n], 'y+x': [1n, 1n, 0n, 1n], 'y-x': [1n, -1n, 0n, 1n], swap: [0n, 1n, -1n, 0n]
};
export const change = ([a, B, c], [p, r, q, s]) => [a * p * p + B * p * r + c * r * r, 2n * a * p * q + B * (p * s + q * r) + 2n * c * r * s, a * q * q + B * q * s + c * s * s];
export const times = ([p, r, q, s], [P, R, Q, S]) => [p * P + q * R, r * P + s * R, p * Q + q * S, r * Q + s * S];          // first the left matrix, then the right one
const up = (a, b) => { const q = a / b; return q * b < a ? q + 1n : q; };                                                     // the quotient of whole numbers, rounded up
// Reduction in exact whole numbers. Every line of the path is a change of variables with determinant 1.
export const settle = f => {
  let g = f.map(BigInt), T = [1n, 0n, 0n, 1n]; need(g[1] * g[1] - 4n * g[0] * g[2] === -128n && g[0] > 0n, 'discriminant'); const path = [{f: g, T}]; for (let i = 0; i < 2000; i++) {
    const [a, B] = g, t = up(B - a, 2n * a); if (t) { const m = [1n, 0n, -t, 1n]; g = change(g, m); T = times(T, m); path.push({f: g, T}); }
    if (g[0] > g[2] || g[0] === g[2] && g[1] < 0n) { g = change(g, step.swap); T = times(T, step.swap); path.push({f: g, T}); } else break;
  }
  const id = FOUR.findIndex(r => r.every((v, i) => BigInt(v) === g[i])); need(id >= 0, 'reduced form'); return {path, id, T};
};
const FAR = 172, FIELD = 1.34;
// The part of the line through p with direction d that lies in the round field, or null. from and to limit it.
const chord = ([x, y], [a, b], from = -1e30, to = 1e30) => { const B = x * a + y * b, D = B * B - x * x - y * y + FIELD * FIELD; if (D <= 0) return null; const s = sqrt(D), lo = max(from, -B - s), hi = min(to, -B + s); return hi > lo ? [lo, hi].map(t => [x + a * t, y + b * t]) : null; };
export class Cell extends Scene {
  build() {
    this.adopt(new Cloud()); this.fields = new Map(); for (const q of ['X', 'Y', 'X0', 'Y0']) this[q] = new Float32Array(COUNT); this.id = 2; this.tone = this.tone0 = HUE[2]; this.lay(2); this.mixed = this.turned = 1; this.queue = []; this.wait = 0;
    this.show(FOUR[2].map(BigInt), 2, [1n, 0n, 0n, 1n]); this.u = [...this.goal.u]; this.v = [...this.goal.v]; this.span = this.reach; this.dirty = true;
  }
  // The lights of a class. The lattices of [3, −2, 11] and [3, 2, 11] are mirror images, so one list serves both.
  lay(id) { const own = id === 2 ? 1 : id, side = id === 2 ? -1 : 1; if (!this.fields.has(own)) { const L = nearest(FOUR[own], COUNT), [r, s, h] = basis(FOUR[own]); this.fields.set(own, L.map(([x, y]) => [x * r + y * s, y * h])); } const L = this.fields.get(own); for (let m = 0; m < COUNT; m++) { const q = L[m] ?? [1e4, 1e4]; this.X[m] = q[0]; this.Y[m] = q[1] * side; } }
  // Brings a form forward: f is the reduced form of class id after the change of variables T.
  show(f, id, T, way = '') {
    const over = way === 'mirror'; this.f = f; if (id !== this.id || over) { this.X0.set(this.X); this.Y0.set(this.Y); this.tone0 = this.tone; if (over) { this.turned = 0; this.old = this.goal; } else this.mixed = 0; this.lay(id); this.tone = HUE[id]; this.id = id; }
    const [r, s, h] = basis(FOUR[id]), [p, q, x, y] = T.map(Number); this.T = T; this.goal = {u: [p * r + q * s, q * h], v: [x * r + y * s, y * h], a: sqrt(Number(f[0])), c: sqrt(Number(f[2]))}; if (over) { this.u = [...this.goal.u]; this.v = [...this.goal.v]; } this.dirty = true;
  }
  get reach() { return clamp(1.3 * max(this.goal.a, this.goal.c), 9, FAR); }
  step(dt, now) {
    let busy = false; if (this.queue.length) { busy = true; this.wait -= dt; if (this.wait <= 0 || now) do { const s = this.queue.shift(); this.show(s.f, s.id, s.T, s.way); this.wait = s.wait; } while (now && this.queue.length); }
    for (const q of ['u', 'v']) for (const i of [0, 1]) { const to = this.goal[q][i], d = to - this[q][i]; if (d) { this[q][i] = now || abs(d) < 1e-3 ? to : this[q][i] + d * (1 - exp(-dt * 11)); busy = true; } }
    const to = log(this.reach), d = to - log(this.span); if (d) { this.span = now || abs(d) < 1e-3 ? this.reach : exp(log(this.span) + d * (1 - exp(-dt * 5))); busy = true; }
    for (const q of ['mixed', 'turned']) if (this[q] < 1) { this[q] = now ? 1 : min(1, this[q] + dt / (q === 'mixed' ? .9 : 1.1)); busy = true; } if (busy) this.dirty = true; return busy;
  }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, {X, Y, X0, Y0} = this, z = 1.18 / this.span, over = this.turned < 1, e = smooth(over ? this.turned : this.mixed), psi = PI * e, cp = cos(psi), sp = sin(psi), size = .0072 + .16 * z ** 1.12, tone = mix(this.tone0, this.tone, e), glow = lerp(.7, 1, smooth((z - .007) / .1));
    for (let m = 0; m < COUNT; m++) {
      const o = m * 4; let x = X[m], y = Y[m], h = 0; if (over) { x = X0[m]; h = Y0[m] * sp; y = Y0[m] * cp; } else if (e < 1) { x = X0[m] + (x - X0[m]) * e; y = Y0[m] + (y - Y0[m]) * e; }
      const far = hypot(X[m], Y[m]) * z, a = far > FIELD ? 0 : 1 - smooth((far - .85) / (FIELD - .85)) ** 1.4; P[o] = x * z; P[o + 1] = h * z; P[o + 2] = -y * z; P[o + 3] = a > 0 ? size * (.72 + .28 * a) : 0; paint(K, o, tone, glow * a);
    }
    this.send(); const half = over && e < .5, {u, v} = half ? this.old : this; this.outline([u[0] * z, u[1] * z], [v[0] * z, v[1] * z], z, over ? half ? psi : psi - PI : 0);
  }
  // The lines of the grid through u and through v, and the cell itself. During a reflection they turn over with the lights.
  outline(u, v, z, tilt) {
    const L = new Strokes(), g = C.gold, c = cos(tilt), s = sin(tilt), place = ([x, y]) => [x, y * s + .004, -y * c], a = hypot(...u), b = hypot(...v), du = [u[0] / a, u[1] / a], dv = [v[0] / b, v[1] / b], area = AREA * z * z, side = (d, w) => [-d[1] * w, d[0] * w];
    const draw = (q, alpha, width) => { if (q) L.seg(place(q[0]), place(q[1]), g, alpha, width); }, soft = (q, alpha) => { if (!q) return; const m = [(q[0][0] + q[1][0]) / 2, (q[0][1] + q[1][1]) / 2]; for (const w of q) L.seg(place(w), place(m), g, alpha, 1, 0, 0, 1); };
    for (let i = -4; i <= 5; i++) { const w = .34 * (1 - abs(i - .5) / 6); soft(chord(side(du, i * area / a), du), w); soft(chord(side(dv, -i * area / b), dv), w); }
    const along = v[0] * du[0] + v[1] * du[1], back = u[0] * dv[0] + u[1] * dv[1]; draw(chord([0, 0], du, 0, a), 1, 2.8); draw(chord([0, 0], dv, 0, b), 1, 2.8); draw(chord(side(du, area / a), du, along, along + a), .85, 1.7); draw(chord(side(dv, -area / b), dv, back, back + b), .85, 1.7); this.world.setLines(line('cell'), L.data);
    const fat = 1 - smooth((max(a, b) - 1.35) / .5), off = .055, flat = q => place(q).map((w, i) => i === 1 ? w - .004 : w); this.pane = fat > 0 ? {o: place([(u[0] + v[0]) / 2, (u[1] + v[1]) / 2]), u: flat([u[0] / 2, u[1] / 2]), v: flat([v[0] / 2, v[1] / 2]), color: g, alpha: .9 * fat} : null;
    // A name stands outside the cell, on the side of its edge that looks away from it.
    this.tips = [[du, a, -1], [dv, b, 1]].map(([d, w, q]) => { const t = min(w, 1.5) / 2, n = side(d, q * off), x = n[0] / off, y = n[1] / off * .8; return {at: place([d[0] * t + n[0], d[1] * t + n[1]]), to: abs(x) > abs(y) ? x > 0 ? 'r' : 'l' : y > 0 ? 't' : 'b'}; }); this.steady = !tilt;
  }
  at(p) { this.p = p; if (this.scrub === false || this.held) return; const D = demo(), i = round(clamp((p - .1) / .8, 0, 1) * (D.length - 1)); if (this.beat === i) return; this.beat = i; const s = D[i]; this.show(s.f, s.id, s.T); }
  pose(p, v) { return compose(circle(1.2), {yaw: -.16, pitch: lerp(1.02, .9, smooth(p)), room: [0, 0, 0, 0]}, v); }
  look() { return {lines: [{name: line('cell'), alpha: 1}], planes: this.pane ? [this.pane] : [], blur: 1.5, fog: .34, glow: .17, gain: 1.05, mark: -1, shadeText: 1.2}; }
  tags() { const {tips, f} = this; if (!tips || !this.steady || this.queue.length > 1) return []; return [['a', 0, f[0]], ['c', 1, f[2]]].filter(([, , v]) => String(v).length < 8).map(([key, i, v]) => ({key, cls: 'gold len ' + tips[i].to, html: `&hairsp;<i>${key}</i> = ${v}&hairsp;`, at: tips[i].at})); }
  // The value of a form at a light is its squared distance from the center, and no change of variables moves a light.
  tell(m) { const v = m < 0 ? 1e9 : round(this.X[m] ** 2 + this.Y[m] ** 2); return v > 1e7 ? '' : `The form equals ${fmt(v)} here, however you scramble it`; }
}
// Until you touch a control, scrolling scrambles [3, 2, 11] with nine moves and lets it settle again.
const DEMO = ['x+y', 'y+x', 'x+y', 'x+y', 'y+x', 'x-y', 'swap', 'x+y', 'y+x']; let played = null;
const demo = () => played ??= (() => { let f = FOUR[2].map(BigInt), T = [1n, 0n, 0n, 1n]; const out = [{f, T, id: 2}]; for (const k of DEMO) { f = change(f, step[k]); T = times(T, step[k]); out.push({f, T, id: 2}); } const s = settle(f); s.path.slice(1).forEach(q => out.push({f: q.f, T: times(T, q.T), id: 2})); need(s.id === 2, 'the scrambled form settles where it came from'); return out; })();

// ==== Step 1. For each a from 1 to 6 and each even B with −a < B ≤ a: B² + 128 lights, 4a on every floor. If the last floor is full, c is a whole number.
export const TRIES = []; for (let a = 1; a <= 6; a++) for (let B = -a + 1; B <= a; B++) if (B % 2 === 0) { const n = B * B + 128, whole = n % (4 * a) === 0, c = n / (4 * a), g = whole ? M.gcd(M.gcd(a, B), c) : 0; TRIES.push({a, B, n, c, whole, g, id: g === 1 ? FOUR.findIndex(f => f[0] === a && f[1] === B) : -1}); }
need(TRIES.length === 21 && TRIES.filter(t => t.whole).length === 8 && TRIES.filter(t => t.id >= 0).length === 4 && TRIES.every(t => !t.whole || t.c >= t.a), 'the search');
const FLOOR = .05;
export class Towers extends Scene {
  build() {
    this.adopt(new Cloud()); this.tower = new Uint8Array(COUNT); this.home = new Float32Array(COUNT * 3); this.level = new Uint8Array(COUNT); this.kind = new Uint8Array(COUNT); let i = 0; const T = team(), pool = Array.from({length: COUNT}, (_, j) => T[j % 4][j >> 2]), put = [];
    TRIES.forEach((t, k) => { const [x, z] = this.spot(t), r = .0205 * t.a + .006, per = 4 * t.a; for (let j = 0; j < t.n; j++) { const q = floor(j / per), w = TAU * (j % per + (q % 2) / 2) / per; put.push([k, q, x + r * cos(w), (q + .5) * FLOOR, z + r * sin(w), !t.whole && q === floor(t.n / per) ? 2 : 1]); } }); need(put.length === 2840, 'lights in the towers');
    for (; i < COUNT; i++) { const [k, q, x, y, z, kind] = put[i % put.length], m = pool[i]; this.tower[m] = k; this.level[m] = q; this.home.set([x, y, z], m * 3); this.kind[m] = i < put.length ? kind : 0; } this.rows(); this.dirty = true;      // the lights that are not needed wait inside the others
  }
  spot({a, B}) { return [(B / 2 - .5) * .37, (a - 3.5) * .45]; }
  at(p) { this.p = p; this.dirty = true; }
  get stage() { const {p} = this; return p < .37 ? 0 : p < .6 ? 1 : p < .8 ? 2 : 3; }
  // Six lines on the floor, one for each row. The name of a row stands at its end.
  rows() { const L = new Strokes(); for (let a = 1; a <= 6; a++) { const [x, z] = this.spot({a, B: 1 - a + (a + 1) % 2}), end = this.spot({a, B: 7.3}); L.seg([x - .17, 0, z], [end[0], 0, z], C.sky, .34, 1, (a - 1) / 6); } this.world.setLines(line('rows'), L.data); }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {p} = this, {pos: P, col: K} = this.cloud, h = this.home, test = part(p, .36, .43), first = clamp((p - .46) / .13, 0, 1), second = clamp((p - .69) / .11, 0, 1), last = part(p, .81, .93), calm = mix(C.dim, C.sky, .55);
    const row = Array.from({length: 7}, (_, a) => smooth((p - .03 - .045 * (a - 1)) / .13)), T = TRIES.map(t => { const fall = t.whole ? t.id < 0 ? second : 0 : first; return {...t, grown: 1 + row[t.a] * t.c, fall, drop: 1.9 * fall * fall, left: 1 - .8 * smooth(fall * 1.4)}; });
    for (let m = 0; m < COUNT; m++) {
      const o = m * 4, t = T[this.tower[m]], k = this.level[m], rest = .5 * FLOOR, y = h[m * 3 + 1] - t.drop, seen = clamp(t.grown - k, 0, 1) * (k ? clamp((y - rest) / FLOOR + .5, 0, 1) : 1), broken = this.kind[m] === 2 ? test : 0, held = t.id >= 0;
      P[o] = h[m * 3]; P[o + 1] = max(rest, y); P[o + 2] = h[m * 3 + 2]; P[o + 3] = this.kind[m] ? (held ? lerp(.036, .041, last) : .036) * smooth(seen) : 0;
      let c = calm, g = lerp(1.05, .8, row[t.a]); if (t.whole) { c = mix(mix(calm, C.teal, test), held ? HUE[t.id] : calm, held ? last : smooth(t.fall * 2)); g = lerp(g, held ? 1 : .95, test); } if (broken) { c = mix(calm, C.orange, broken); g = lerp(g, 1.35, broken); } paint(K, o, c, g * t.left * (held ? 1 + .12 * last : 1));
    }
    this.send();
  }
  pose(p, v) { const box = TRIES.flatMap(t => { const [x, z] = this.spot(t); return [[x - .12, 0, z], [x, t.c * FLOOR, z], [1.13, 0, z], [x, 0, z + (t.a > 5 ? .32 : 0)]]; }), e = smooth(p); return compose(box, {yaw: lerp(.66, .02, e), pitch: lerp(.5, .4, e), room: v.tall ? [34, 26 + 40 * inner(v), 16, 14] : [52, 62, 44, 24]}, v); }
  look() { return {lines: [{name: line('rows'), alpha: 1}], blur: 1.5, glow: .17, fog: .2, mark: -1}; }
  tags() {
    const out = [], {stage} = this, tall = this.act?.view.tall, name = (key, cls, html, x, y, z) => out.push({key, cls, html, at: [x, y, z]});
    if (!tall || stage < 2) for (let a = 1; a <= 6; a++) { const [x, z] = this.spot({a, B: 7.3}); name('a' + a, 'side small', `&nbsp;<i>a</i> = ${a}`, x, 0, z); }
    if (!tall) for (let B = -4; B <= 6; B += 2) { const [x, z] = this.spot({a: 6, B}); name('B' + B, 'tick small', B === -4 ? `<i>B</i> = ${minus(B)}` : minus(B), x, 0, z + .3); }
    TRIES.forEach(t => { const [x, z] = this.spot(t); if (!tall && stage === 2 && this.p < .72 && t.whole && t.id < 0) name(`g${t.a}${t.B}`, 'plate small', `factor ${t.g}`, x, t.c * FLOOR + .03, z); if (stage === 3 && t.id >= 0) name('f' + t.id, NAMES[t.id], triple(FOUR[t.id]), x, t.c * FLOOR + .02, z); }); return out;
  }
  tell(i) { if (i < 0) return ''; const t = TRIES[this.tower[i]]; return `a = ${t.a}, B = ${minus(t.B)}: c = ${t.n}/${4 * t.a}${t.whole ? ` = ${t.c}${t.g > 1 ? `, common factor ${t.g}` : ''}` : ' is not an integer'}`; }
}

// ==== Step 2. The four classes as four coins, engraved with their lattices. The formula asks for one of eight equal parts.
const HALL = [1.42, 1.25], SEAT = [[-1, 1], [1, 1], [-1, -1], [1, -1]].map(([x, y]) => [x * HALL[0] / 2, y * HALL[1] / 2]), COIN = .5, THICK = .06;
export class Coins extends Scene {
  build() {
    this.adopt(new Cloud()); this.coin = new Uint8Array(COUNT); this.rim = new Uint8Array(COUNT); for (const q of ['px', 'py', 'pz']) this[q] = new Float32Array(COUNT); this.lit = [0, 0, 0, 0]; this.spun = [0, 0, 0, 0]; this.pick = null; this.cut = this.half = 0;
    FOUR.forEach((f, k) => {
      const T = team()[k], L = nearest(f, 1100), [r, s, h] = basis(f), z = COIN * .95 / (sqrt(L.at(-1)[2]) + 1); let i = 0; const put = (x, y, d, rim) => { const m = T[i++]; this.coin[m] = k; this.px[m] = x; this.py[m] = y; this.pz[m] = d; this.rim[m] = rim; };
      for (const [x, y] of L) put((x * r + y * s) * z, y * h * z, THICK, 0); const rest = COUNT / 4 - i, rows = 9; for (let j = 0; j < rest; j++) { const q = j % rows, w = TAU * (j / rows + (q % 2) / 2) / (rest / rows); put(COIN * cos(w), COIN * sin(w), lerp(THICK, -THICK, q / (rows - 1)), 1); }
    }); this.dirty = true;
  }
  choose(set) { this.scrub = false; this.pick = set; this.dirty = true; }
  at(p) { this.p = p; if (this.scrub !== false) this.pick = null; this.dirty = true; }
  step(dt, now) {
    let busy = false; const {p, pick} = this, follow = now || this.scrub !== false, cut = pick ? 0 : part(p, .1, .32) * (1 - part(p, .66, .84)), half = pick ? 0 : part(p, .34, .44) * (1 - part(p, .6, .7)), one = pick ? 0 : part(p, .82, .95);
    for (const [q, to] of [['cut', cut], ['half', half]]) if (this[q] !== to) { this[q] = ease(this[q], to, dt, follow, 9); busy = this.dirty = true; }
    for (let k = 0; k < 4; k++) { const to = pick ? pick.has(k) ? 1 : -1 : k ? -max(half, one) : one; if (this.lit[k] !== to) { this.lit[k] = ease(this.lit[k], to, dt, follow, 9); busy = this.dirty = true; } const spun = pick?.has(k) ? 1 : 0; if (this.spun[k] !== spun) { this.spun[k] = ease(this.spun[k], spun, dt, now, 5); busy = this.dirty = true; } } return busy;
  }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, gap = .125 * this.cut;
    for (let m = 0; m < COUNT; m++) {
      const o = m * 4, k = this.coin[m], x0 = this.px[m], z0 = this.pz[m], w = TAU * smooth(this.spun[k]), c = cos(w), s = sin(w), L = this.lit[k], left = x0 < 0, own = k === 0 && left ? this.half : 0, dark = k === 0 && !left ? this.half : 0;
      P[o] = SEAT[k][0] + x0 * c + z0 * s + (left ? -gap : gap); P[o + 1] = SEAT[k][1] + this.py[m]; P[o + 2] = z0 * c - x0 * s + .16 * own + .12 * max(0, L); P[o + 3] = this.rim[m] ? .0112 : .0128; paint(K, o, HUE[k], (this.rim[m] ? .5 : .74) * (L > 0 ? 1 + .75 * L : 1 + .8 * L) * (1 + .9 * own) * (1 - .82 * dark));
    }
    this.send(); const S = new Strokes(), e = this.cut, [x, y] = HALL; if (e > .01) { for (let i = -2; i <= 2; i++) S.seg([i * x / 2, -y, 0], [i * x / 2, lerp(-y, y, e), 0], C.sky, .5 * e, 1.2); for (let j = -1; j <= 1; j++) S.seg([-x, j * y, 0], [lerp(-x, x, e), j * y, 0], C.sky, .5 * e, 1.2); }
    if (this.half > .01) S.path([[-x, 0, .02], [-x / 2, 0, .02], [-x / 2, y, .02], [-x, y, .02]], C.gold, this.half, 2.4, true); this.world.setLines(line('eight'), S.data);
  }
  pose(p, v) { const [x, y] = HALL; return compose([[-x, y, 0], [x, y, 0], [-x, -y, 0], [x, -y, 0]], {yaw: lerp(-.5, -.12, smooth(p)), pitch: lerp(.22, .06, p), room: [v.tall ? 60 : 78, 10, v.tall ? 26 : 30, 10]}, v); }
  look() { return {lines: [{name: line('eight'), alpha: 1}], blur: 1.4, glow: .16, fog: .2, mark: -1}; }
  tags() {
    if (this.half > .6) return [{key: 'half', cls: 'gold count', text: '½', at: [-HALL[0] * .75, HALL[1], 0]}]; if (!this.pick && this.lit[0] > .6) return [{key: 'one', cls: 'gold count', text: '1', at: [SEAT[0][0], SEAT[0][1] + COIN, .1]}];
    return this.cut > .3 ? [] : FOUR.map((f, k) => ({key: 'c' + k, cls: (k < 2 ? '' : 'under ') + NAMES[k], text: triple(f), at: [SEAT[k][0], SEAT[k][1] + (k < 2 ? COIN : -COIN), 0]}));
  }
  tell(i) { return i < 0 ? '' : `The class of ${triple(FOUR[this.coin[i]])}`; }
}

// ==== Step 3. The binary digits of m and n, one light for each digit and one row for each step of the recurrence. The last digits stay the same for ever.
export const FAMILY = (() => { const out = []; let m = 6n, n = 4n; for (let j = 0; j < 56; j++) { need(m * m - 2n * n * n === 4n && m % 16n === 6n && n % 8n === 4n, 'the family'); out.push([m, n]); [m, n] = [17n * m + 24n * n, 12n * m + 17n * n]; } return out; })();
const ROW = .17, DIGIT = .034, SLOPE = 1.02, VALLEY = .05, bank = (k, w) => [(VALLEY + k * DIGIT * cos(SLOPE)) * (w ? 1 : -1), k * DIGIT * sin(SLOPE)];
export class Canyon extends Scene {
  build() {
    this.adopt(new Cloud()); this.row = new Uint8Array(COUNT); this.place = new Uint16Array(COUNT); this.wall = new Uint8Array(COUNT); this.bit = new Uint8Array(COUNT); this.size = FAMILY.map(q => q.map(v => v.toString(2).length)); let i = 0;
    FAMILY.forEach((pair, j) => pair.forEach((v, w) => { const d = v.toString(2); for (let k = 0; k < d.length; k++) { const [x, y] = bank(k, w); this.row[i] = j; this.place[i] = k; this.wall[i] = w; this.bit[i] = d[d.length - 1 - k] === '1' ? 1 : 0; this.cloud.pos.set([x, y, -j * ROW, 0], i * 4); i++; } })); this.used = i; need(i === 15979, 'digits');
    for (; i < COUNT; i++) this.cloud.pos.set(this.cloud.pos.subarray((i - 405) * 4, (i - 405) * 4 + 3), i * 4); this.j = this.goal = 0; this.dirty = true;
  }
  go(j) { this.scrub = false; this.goal = clamp(j, 0, 24); this.dirty = true; }
  at(p) { this.p = p; if (this.scrub === false) return; this.goal = this.j = 24 * part(p, .04, .96); this.dirty = true; }
  get now() { return round(this.goal); }
  step(dt, now) { if (this.j === this.goal) return false; this.j = ease(this.j, this.goal, dt, now, 5); this.dirty = true; return true; }
  flush() {
    if (!this.dirty) return; this.dirty = false; const {pos: P, col: K} = this.cloud, here = this.now, rock = mix(C.sky, C.blue, .35);
    for (let i = 0; i < this.used; i++) { const o = i * 4, k = this.place[i], b = this.bit[i], fixed = k < (this.wall[i] ? 3 : 4), own = this.row[i] === here; P[o + 3] = b ? own ? .028 : .0215 : own ? .0115 : .009; paint(K, o, fixed ? C.gold : rock, (fixed ? b ? 1.5 : .8 : b ? .62 : .26) * (own ? 2 : 1)); }
    this.send(); const L = new Strokes(), z = -here * ROW, [a, b] = this.size[here], top = (k, w) => [...bank(k, w), z]; L.seg(top(a - .4, 0), top(-.6, 0), C.teal, .55, 1.4); L.seg(top(-.6, 1), top(b - .4, 1), C.teal, .55, 1.4); this.world.setLines(line('row'), L.data);
  }
  pose(p, v) { const e = this.j / 24; return {yaw: 0, pitch: lerp(.42, .3, e), dist: lerp(1.5, 3.4, e), tx: 0, ty: lerp(.2, 1.1, e) - (v.tall ? lerp(.02, .3, e) : 0), tz: -(this.j + 1.5) * ROW, fov: .8}; }
  look() { return {lines: [{name: line('row'), alpha: 1}], blur: 1.4, glow: .17, fog: .12, mark: this.n < this.used ? this.n : -1, markGrow: 2, shadeText: 1.25}; }
  tags() { const j = this.now, z = -j * ROW, at = (k, w) => [...bank(k, w), z], k = min(9, this.size[j][1]); return [{key: 'row', cls: 'plate', text: `step ${j}`, at: [0, -.06, z + .03]}, {key: 'm', cls: 'wall', html: '<i>m</i>', at: at(k + 2, 0)}, {key: 'n', cls: 'wall', html: '<i>n</i>', at: at(k + 2, 1)}]; }
  tell(i) { if (i < 0 || i >= this.used) return ''; return `Step ${this.row[i]}: ${this.wall[i] ? 'n' : 'm'} has the binary digit ${this.bit[i]} at place ${this.place[i] + 1} from the end`; }
}
