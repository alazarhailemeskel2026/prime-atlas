// Prime Atlas · the 14-bit covering problem · exact counting behind the pictures and the controls
// No drawing here. Every number is a whole number and is computed when it is needed.
import {COUNT, pop, guesses} from '../world/math.js';

export const BALL = 1471, FEWEST = 688, LEAST = 128;                       // one guess, the fewest misses with 16 guesses, the proved least number with 17
const need = (ok, why) => { if (!ok) throw Error('Check failed: ' + why); };
const PASCAL = Array.from({length: 23}, () => [1]); for (let n = 1; n < 23; n++) for (let k = 1; k <= n; k++) PASCAL[n][k] = PASCAL[n - 1][k - 1] + (PASCAL[n - 1][k] ?? 0);
export const choose = (n, k) => k < 0 || k > n ? 0 : PASCAL[n][k];
export const RINGS = Array.from({length: 15}, (_, k) => choose(14, k));
need(RINGS.slice(0, 5).reduce((a, b) => a + b) === BALL, 'one guess');

// Strings within four errors of two guesses that differ in d positions.
export const shared = d => { let s = 0; for (let i = 0; i <= d; i++) for (let j = 0; j <= 14 - d; j++) if (i + j <= 4 && d - i + j <= 4) s += choose(d, i) * choose(14 - d, j); return s; };
need([1, 3, 5, 7, 9].map(shared).join() === '756,426,210,70,0' && [2, 4, 6, 8, 10].map(shared).join() === '756,426,210,70,0', 'shared strings');

// How often each string is reached by a list, and how far its closest guess is.
export function tally(list) {
  const times = new Uint8Array(COUNT), near = new Uint8Array(COUNT).fill(15); let lit = 0;
  for (const g of list) for (let x = 0; x < COUNT; x++) { const d = pop[x ^ g]; if (d < 5) times[x]++; if (d < near[x]) near[x] = d; }
  for (let x = 0; x < COUNT; x++) if (times[x]) lit++;
  return {times, near, lit, dark: COUNT - lit, repeats: list.length * BALL - lit};
}

// ==== The best next guess. For all 16,384 candidates at once: how many dark windows would each one light?
// This is a correlation on the 14-cube, so two Walsh transforms give every answer exactly.
const walsh = a => { for (let h = 1; h < COUNT; h *= 2) for (let i = 0; i < COUNT; i += 2 * h) for (let j = i; j < i + h; j++) { const x = a[j], y = a[j + h]; a[j] = x + y; a[j + h] = x - y; } return a; };
const REACH = walsh(Float64Array.from({length: COUNT}, (_, m) => pop[m] < 5 ? 1 : 0));
export function gains(times) { const a = new Float64Array(COUNT); for (let x = 0; x < COUNT; x++) a[x] = times[x] ? 0 : 1; walsh(a); for (let x = 0; x < COUNT; x++) a[x] *= REACH[x]; walsh(a); for (let x = 0; x < COUNT; x++) a[x] /= COUNT; return a; }
export function best(times) { const g = gains(times); let at = 0; for (let x = 1; x < COUNT; x++) if (g[x] > g[at]) at = x; return {word: at, gain: g[at]}; }      // the smallest number among equals

// The fewest dark windows a list of k guesses can leave, as far as it is proved. Counting alone gives the first part.
export const least = k => k <= 16 ? Math.max(COUNT - BALL * k, FEWEST) : k === 17 ? LEAST : 0;

// ==== The certificate for 17 guesses (cert128.json, pages 7 to 9 of the paper), evaluated again from scratch.
// Seen from one guess, the other 16 lie at even distances 2 to 14 once a parity bit is added. Distances from 10 on are counted together.
const FAR = [2, 4, 6, 8, 10, 12, 14], TYPE = [2, 4, 6, 8, 10], Q = [3, 2, 1, 0, -1], SHARE = [756, 426, 210, 70, 0];
const near4 = d => d === 0 || d === 2 || d === 4;
// Words of weight r within distance four of a word of weight d, both of length 15.
const shell = (d, r) => { let s = 0; for (let i = 0; i <= d; i++) { const up = r - d + i; if (up >= 0 && up <= 15 - d && near4(i + up)) s += choose(d, i) * choose(15 - d, up); } return s; };
// Words near two others. The two have weights u and v and differ in w places. The word itself has a weight that passes the test.
function meet(u, v, w, test) {
  const a = (u + v - w) / 2, b = (u + w - v) / 2, c = (v + w - u) / 2, d = 15 - a - b - c; let s = 0; if (!Number.isInteger(a) || a < 0 || b < 0 || c < 0 || d < 0) return null;
  for (let i = 0; i <= a; i++) for (let j = 0; j <= b; j++) for (let k = 0; k <= c; k++) { const y = a - i + b - j + k, z = a - i + j + c - k; if (y > 4 || z > 4) continue; for (let l = 0; l <= d && y + l <= 4 && z + l <= 4; l++) if (near4(y + l) && near4(z + l) && test(i + j + k + l)) s += choose(a, i) * choose(b, j) * choose(c, k) * choose(d, l); }
  return s;
}
const best15 = n => { const b = Math.floor(n / 15), t = n % 15; return (15 - t) * b * (17 - b) + t * (b + 1) * (16 - b); };       // largest sum of t(17 - t) over 15 columns with n ones
export const MISSES = 127, REPEATS = 17 * BALL - COUNT + MISSES;            // 8,750 repeats at most, if at most 127 windows were missed

export class Certificate {
  constructor(json) {
    this.M = json.scale; this.lambda = json.lambdaGram; this.json = json; need(json.centers === 17 && json.hypothesis === MISSES && this.M === 15488000 && this.lambda === 1616000, 'certificate');
    this.C = FAR.map(d => [6, 8, 10, 12, 14].map(r => shell(d, r))); need(TYPE.every((d, i) => shell(d, 0) + shell(d, 2) + shell(d, 4) === SHARE[i]), 'shared strings at even distances');
    this.T = {}; this.F = {}; const key = (...k) => k.map(d => Math.min(10, d)).join();
    for (const u of TYPE) for (const v of TYPE) for (const w of TYPE) this.T[key(u, v, w)] = meet(u, v, w, near4);
    for (const u of FAR) for (const v of FAR) for (const w of FAR) { const f = meet(u, v, w, d => d === 6), k = key(u, v, w); if (f !== null) this.F[k] = Math.min(f, this.F[k] ?? Infinity); }
    this.rows = new Map(); this.profiles = null;
  }
  L(a, b, c) { return this.json.L[a <= b ? `${TYPE[a]},${TYPE[b]}` : `${TYPE[b]},${TYPE[a]}`][c]; }
  // The coefficients that all views with the same score g share.
  row(g) {
    if (this.rows.has(g)) return this.rows.get(g); const {M, json, T, F} = this, h = 22 - g, B = [...json.B[g], 0], J = json.J[g], U = json.U[g], K = Q.map(q => 101000 * h * (22 - 16 * q)); need(J >= 0 && U.every(u => u >= 0), 'signs');
    const A = SHARE.map((P, a) => { let low = Infinity; for (let m = 2; m <= 17; m++) low = Math.min(low, Math.floor(P * (2 * M + m * (m - 2) * B[a]) / m)); return low; });
    const W = TYPE.map((x, a) => TYPE.map((y, b) => { let low = Infinity; TYPE.forEach((z, c) => { const k = `${x},${y},${z}`, t = T[k]; if (t !== null) low = Math.min(low, this.L(a, b, c) - (B[a] + B[b]) * t - (Q[a] + Q[b]) * K[c] - J * Q[c] + (U[a] + U[b]) * F[k]); }); return low; }));
    const row = {h, A, W, J, U, K}; this.rows.set(g, row); return row;
  }
  // First part: count every view and keep the ones that pass both tests on the shells. pause() is called now and then.
  *views() {
    const {C} = this, SIZE = [5005, 6435, 3003, 455, 15], found = new Map(), mixes = new Set(); let all = 0, passed = 0; const v = Array(7).fill(0);
    for (v[0] = 0; v[0] <= 16; v[0]++) for (v[1] = 0; v[0] + v[1] <= 16; v[1]++) { for (v[2] = 0; v[0] + v[1] + v[2] <= 16; v[2]++) for (v[3] = 0; v[0] + v[1] + v[2] + v[3] <= 16; v[3]++) {
      const n10 = 16 - v[0] - v[1] - v[2] - v[3], mix = `${v[0]},${v[1]},${v[2]},${v[3]},${n10}`; mixes.add(mix);
      const test8 = 330 * v[1] + 540 * v[2] + 645 * (v[3] + n10) - 36 * Math.max(0, v[3] - 3) >= 6435 - MISSES, base = [0, 1, 2, 3, 4].map(r => v[0] * C[0][r] + v[1] * C[1][r] + v[2] * C[2][r] + v[3] * C[3][r]);
      for (v[4] = 0; v[4] <= n10; v[4]++) for (v[5] = 0; v[4] + v[5] <= n10; v[5]++) {
        v[6] = n10 - v[4] - v[5]; all++; let lack = 0; for (let r = 0; r < 5; r++) lack += Math.max(0, SIZE[r] - base[r] - v[4] * C[4][r] - v[5] * C[5][r] - v[6] * C[6][r]);
        if (lack > MISSES || !test8) continue;
        passed++; let ones = 0; for (let i = 0; i < 7; i++) ones += v[i] * FAR[i]; const E = 544 + v[5] + 2 * v[6] - best15(ones) / 2, p = found.get(mix);
        if (!p) found.set(mix, {n: [v[0], v[1], v[2], v[3], n10], E, views: 1}); else { p.E = Math.min(p.E, E); p.views++; }
      }
    } yield all; }
    this.all = all; this.passed = passed; this.mixes = [...mixes].map(m => m.split(',').map(Number)); this.profiles = [...found.values()]; return this;
  }
  // Second part: the exact margin of one profile. Positive means that this view asks for more repeats than 127 misses allow.
  margin({n, E}) {
    let g = 0, big = MISSES - 5005; for (let a = 0; a < 5; a++) { g += Q[a] * n[a]; big += n[a] * this.C[a][0]; } const {h, A, W, J, U, K} = this.row(g); need(big >= 0, 'shell six');
    let s = J * (E - g); for (let a = 0; a < 5; a++) if (n[a]) { s += n[a] * (A[a] - Q[a] * K[a] - U[a] * big); for (let b = a; b < 5; b++) s += (a === b ? n[a] * (n[a] - 1) / 2 : n[a] * n[b]) * W[a][b]; }
    return 17 * s - this.lambda * (68 * h * h - 2805 * h + 27225) - 2 * REPEATS * this.M;
  }
  // Repeats beyond 8,750 that a list would need if all 17 guesses saw this view.
  excess(margin) { return margin / (2 * this.M); }
}

// ==== The list of 16 as a picture of its own: which guesses reach a string.
export const owners = Array.from({length: COUNT}, (_, x) => { const o = []; for (let g = 0; g < 16; g++) if (pop[x ^ guesses[g]] < 5) o.push(g); return o; });
{ const h = [0, 0, 0, 0]; for (const o of owners) h[o.length]++; need(h.join() === '688,8416,6720,560', 'strings reached once, twice and three times'); }
