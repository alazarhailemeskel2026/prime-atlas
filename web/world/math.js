// Prime Atlas · the mathematics behind the point world.
// Everything here is exact integer arithmetic. Each block ends with a check that throws if a count is wrong.

export const COUNT = 16384;                     // 2^14, the number of 14-bit words
export const SITES = [4,12,22,28,34,42,48,60,64,70,72,78,82,88];
const need = (ok, why) => { if (!ok) throw Error('Check failed: ' + why); };

export const pop = new Uint8Array(65536);
for (let i = 1; i < 65536; i++) pop[i] = pop[i >> 1] + (i & 1);
export const popcount = n => pop[n & 65535] + pop[n >>> 16];
export const mod = (a, n) => ((a % n) + n) % n;
export const gcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; };
export const word = m => SITES.map((_, j) => m >> j & 1).join('');   // offset +4 first
export const fmt = n => n.toLocaleString('en-US').replace('-', '−');

export function jacobi(a, n) {
  need(n > 0 && n % 2 === 1, 'Jacobi denominator');
  a = mod(a, n); let r = 1;
  while (a) {
    while (a % 2 === 0) { a /= 2; if (n % 8 === 3 || n % 8 === 5) r = -r; }
    [a, n] = [n, a];
    if (a % 4 === 3 && n % 4 === 3) r = -r;
    a %= n;
  }
  return n === 1 ? r : 0;
}

// ---- The simplex code: sixteen guesses, pairwise distance 7 or 8.
export const guesses = Array.from({length: 16}, (_, m) => SITES.reduce((s, _v, j) => s | (pop[m & (j + 1)] & 1) << j, 0));
export const reach = new Uint8Array(COUNT);     // wrong bits in the nearest guess
{
  let missed = 0, total = 0;
  for (let x = 0; x < COUNT; x++) {
    let d = 99; for (const g of guesses) d = Math.min(d, pop[g ^ x]);
    reach[x] = d; total += d; if (d > 4) missed++;
  }
  need(missed === 688 && total === 56768, 'simplex code');
}
export function missedWith(extra) {             // strings still missed after adding one more guess
  let n = 0; for (let x = 0; x < COUNT; x++) if (reach[x] > 4 && pop[x ^ extra] > 4) n++;
  return n;
}

// ---- Dainiak: a partial order with exactly k ideals, and the bipartite graph made from two copies.
// Same construction as dainiak/graph.js.
const pow = i => 1n << BigInt(i), low = n => pow(n) - 1n;
const bits = x => { let r = 0; while (x) { x &= x - 1n; r++; } return r; };
// The number of ideals of the array that carries the binary matrix data (Lemma 2 of the paper).
export function core(data) {
  const w = data.length, limit = 1 << (3 * w), r = w * w; let answer = 0n;
  for (let set = 0; set < limit; set++) {
    let base = r, pre = w, pvt = w, controls = 0, count = 0, allowed = (1 << w) - 1;
    for (let t = 0; t < w; t++) if (set >> t & 1) { base = Math.min(base, w * t); allowed &= 1 << t; }
    for (let j = 0; j < w; j++) for (let b = 0; b < 2; b++) if (set >> (w + 2 * j + b) & 1) {
      pre = Math.min(pre, j); controls++; pvt = controls === 1 ? b : 0;
      for (let t = 0; t < w; t++) if ((data[t] >> j & 1) !== b) allowed &= ~(1 << t);
    }
    while (allowed) { count++; allowed &= allowed - 1; }
    answer += pow(base + pre + pvt + count);
  }
  return answer;
}
export function dainiak(k) {
  k = BigInt(k); need(k >= 1n, 'target');
  const y = k.toString(2).length - 1, w = Math.floor(Math.sqrt(y + 9)) - 3, r = w * w;
  const residue = (k - core(Array(w).fill(0))) & low(r);
  const data = Array.from({length: w}, (_, i) => Number((residue >> BigInt(i * w)) & low(w)));
  const c = core(data), d = (k - c) / pow(r);
  need(c + pow(r) * d === k && d >= 0n, 'correction');
  const names = [], down = [];
  const add = (s, b) => { const j = names.length; names.push(s); down.push(b | pow(j)); return j; };
  [...(d + 1n).toString(2).slice(1)].forEach((bit, i) => { add('isolated' + i, 0n); if (bit === '1') add('greatest' + i, low(names.length)); });
  const below = low(names.length), layer = (key, num, m) => Array.from({length: num}, (_, j) => add(key + j, m));
  const base = layer('b', r, 0n), prefix = layer('p', w, below), priv = layer('v', w, below), info = layer('D', w, below);
  const upper = (s, x) => add(s, x.reduce((set, t) => set | pow(t), below));
  for (let t = 0; t < w; t++) upper('f' + t, base.slice(w * t).concat(info.filter((q, i) => i !== t)));
  for (let j = 0; j < w; j++) for (let b = 0; b < 2; b++)
    upper('u' + j + '_' + b, prefix.slice(j).concat(priv.filter((q, i) => !b || i !== j)).concat(info.filter((q, t) => (data[t] >> j & 1) !== b)));
  const n = names.length, all = low(n), key = names.map((_, i) => pow(i)), up = names.map(() => 0n), edges = [];
  down.forEach((v, j) => { for (let i = 0; i < n; i++) if (v & key[i]) { need((down[i] & ~v) === 0n, 'order'); up[i] |= key[j]; edges.push([i, j]); } });
  const memo = new Map(), group = down.map((m, i) => m | up[i]);
  function branch(A) {
    if (memo.has(A)) return memo.get(A);
    let best = 1, t = -1;
    for (let j = 0; j < n; j++) if (A & key[j]) { const s = bits(A & group[j]); if (s > best) { best = s; t = j; } }
    const l = t < 0 ? 0n : A & ~up[t], z = t < 0 ? 0n : A & ~down[t], skip = t < 0 ? 0n : branch(l).size;
    const v = {t, l, z, skip, size: t < 0 ? pow(bits(A)) : skip + branch(z).size}; memo.set(A, v); return v;
  }
  need(branch(all).size === k, 'independent count of ideals');
  function ideal(num) {
    num = BigInt(num); need(num >= 1n && num <= k, 'rank'); let A = all, I = 0n, Q = num - 1n;
    while (A) {
      const {t, l, z, skip} = branch(A);
      if (t < 0) { for (let j = 0; j < n; j++) if (A & key[j]) { if (Q & 1n) I |= key[j]; Q >>= 1n; } break; }
      if (Q < skip) A = l; else { I |= A & down[t]; A = z; Q -= skip; }
    }
    return I;
  }
  // chosen[i] for the first copy, chosen[n + j] for the second. Checked before it is returned.
  function set(num) {
    const I = ideal(num), chosen = new Uint8Array(2 * n);
    for (let i = 0; i < n; i++) { const inside = !!(I & key[i]); chosen[i] = inside ? 0 : 1; chosen[n + i] = inside ? 1 : 0; }
    const touched = new Uint8Array(2 * n);
    for (const [i, j] of edges) { need(!(chosen[i] && chosen[n + j]), 'independence'); if (chosen[i]) touched[n + j] = 1; if (chosen[n + j]) touched[i] = 1; }
    for (let i = 0; i < 2 * n; i++) need(chosen[i] || touched[i], 'maximality');
    return chosen;
  }
  // The number of a given ideal, the inverse of ideal().
  function rank(I) {
    let A = all, Q = 1n;
    while (A) {
      const {t, l, z, skip} = branch(A);
      if (t < 0) { let mult = 1n; for (let j = 0; j < n; j++) if (A & key[j]) { if (I & key[j]) Q += mult; mult *= 2n; } break; }
      if (I & key[t]) { Q += skip; A = z; } else A = l;
    }
    return Q;
  }
  // Switch one point of the order. Everything below it joins, or everything above it leaves.
  function flip(num, j) { const I = ideal(num), J = I & key[j] ? I & ~up[j] : I | down[j], q = rank(J); need(ideal(q) === J, 'number of the new set'); return q; }
  return {k, n, edges, names, set, w, r, c, d, data, ideal, rank, flip, down, up};
}

// The easy case. h separate edges have 2^h maximal independent sets: one end of each edge. Set number v + 1 spells v in binary.
export function separate(h) {
  const k = pow(h), edges = Array.from({length: h}, (_, i) => [i, i]);
  const set = num => { const v = BigInt(num) - 1n, chosen = new Uint8Array(2 * h); need(v >= 0n && v < k, 'rank'); for (let i = 0; i < h; i++) { chosen[h + i] = Number(v >> BigInt(i) & 1n); chosen[i] = 1 - chosen[h + i]; } return chosen; };
  return {k, n: h, edges, set, flip: (num, j) => ((BigInt(num) - 1n) ^ pow(j)) + 1n};
}

// ---- Conjecture C: vertices of the 14-cube on the hyperplane a·x = 0.
export function slice(a) {
  const level = new Int16Array(COUNT); let on = 0, min = 0, max = 0;
  for (const v of a) { if (v < 0) min += v; else max += v; }
  for (let m = 0; m < COUNT; m++) { let s = 0; for (let j = 0; j < 14; j++) if (m >> j & 1) s += a[j]; level[m] = s; if (!s) on++; }
  return {level, on, min, max};
}
// Groenland and Johnston: the attainable counts in (2^(k-1), 2^k] for k = 13. My theorem is about k going to infinity.
export const upperCounts = [...new Set([...Array.from({length: 13}, (_, i) => 4096 + 2 ** i), 35 * 2 ** 7])].sort((a, b) => a - b);
need(upperCounts.length === 14, 'upper counts');

// ---- Conjecture 4.9 at q = 33, A = -5, B = 2.
// For each of the four forms, the 4,096 nonzero lattice points with the smallest values.
export const forms33 = [[1, 66], [2, 33], [3, 22], [6, 11]];
export function witness(u) {                     // u = E^2 + 2F^2 with gcd(E, F) = 1
  for (let F = 1; 2 * F * F < u; F++) { const E = Math.round(Math.sqrt(u - 2 * F * F)); if (E > 0 && E * E + 2 * F * F === u && gcd(E, F) === 1) return [E, F]; }
  return null;
}
const inverse = (a, n) => { let [r, s, x, y] = [n, mod(a, n), 0, 1]; while (s) { const q = Math.floor(r / s); [r, s] = [s, r - q * s]; [x, y] = [y, x - q * y]; } return mod(x, n); };
export function signAt(r, c, x, y) {
  const u = r * x * x + c * y * y;
  if (gcd(x, y) !== 1 || gcd(u, 66) !== 1) return {u, sign: 0};
  const w = witness(u); if (!w) return {u, sign: 0};
  const [E, F] = w, z = mod(E * inverse(F, u), u), top = mod(-5 + 2 * z, u);
  return {u, sign: jacobi(top, u), E, F, z, top};
}
// The admissible value closest to n for q = 33, A = -5, B = 2. Of two equally close ones the smaller.
export function admissible33(u) {
  if (u < 1 || gcd(u, 66) !== 1 || !witness(u)) return null;
  for (const [r, c] of forms33) for (let y = 0; c * y * y <= u; y++) { const x2 = (u - c * y * y) / r, x = Math.round(Math.sqrt(x2)); if (Number.isInteger(x2) && x * x === x2 && gcd(x, y) === 1) return {u, r, c, x, y, sign: signAt(r, c, x, y).sign}; }
  return null;
}
export function nearest33(n) { for (let d = 0; ; d++) for (const u of d ? [n - d, n + d] : [n]) { const a = admissible33(u); if (a) return a; } }
export function bowls() {
  return forms33.map(([r, c]) => {
    const list = [];
    for (let y = -40; y <= 40; y++) for (let x = -130; x <= 130; x++) if (x || y) list.push([r * x * x + c * y * y, x, y]);
    list.sort((p, q) => p[0] - q[0] || p[2] - q[2] || p[1] - q[1]);
    const pts = list.slice(0, 4096).map(([u, x, y]) => ({x, y, ...signAt(r, c, x, y)}));
    const want = jacobi(r, 5), other = jacobi(c, 5); need(want === other, 'coefficients');
    let lit = 0; for (const p of pts) if (p.sign) { need(p.sign === want, 'sign'); lit++; }
    const top = pts.at(-1).u; need(top < c * 41 * 41 && top < r * 131 * 131, 'the window holds the 4,096 smallest values'); return {r, c, pts, sign: want, lit, top};
  });
}

// ---- Cube roots: g(T) = T^3 - 3nT - s modulo 27.
export const residues = (n, s) => Array.from({length: 27}, (_, T) => mod(T ** 3 - 3 * n * T - s, 27));

// ---- First gap: the 17-point order with 6,911 ideals. Removing its top point leaves 6,910.
export const order17 = [1,2,4,8,16,32,64,128,256,512,1024,3591,5688,8384,17664,32768,131071];
export function ideals17() {
  const out = [], ok = new Uint8Array(1 << 17); ok[0] = 1; out.push(0);
  for (let s = 1; s < 1 << 17; s++) { const j = 31 - Math.clz32(s); if (ok[s ^ (1 << j)] && (order17[j] & s) === order17[j]) { ok[s] = 1; out.push(s); } }
  need(out.length === 6911 && out.filter(s => !(s >> 16 & 1)).length === 6910, 'ideals of the 17-point order');
  return out;
}

// ---- Sun: primitive positive definite forms [A, B, C] with B^2 - 4AC = -128, ordered by A + C.
// B is even. Writing B = 2b gives AC = b^2 + 32.
export const classes128 = [[1, 0, 32], [3, -2, 11], [3, 2, 11], [4, 4, 9]];
export function reduceForm(A, B, C) {
  const path = [[A, B, C]];
  for (let i = 0; i < 400; i++) {
    const t = Math.ceil((B - A) / (2 * A));      // puts B - 2At in (-A, A]
    if (t) { const b = B - 2 * A * t; C = C - B * t + A * t * t; B = b; path.push([A, B, C]); }
    if (A > C || (A === C && B < 0)) { [A, B, C] = [C, -B, A]; path.push([A, B, C]); continue; }
    break;
  }
  const id = classes128.findIndex(f => f[0] === A && f[1] === B && f[2] === C); need(id >= 0, 'reduced form');
  return {path, id};
}
export function forms128(count = COUNT) {
  const list = [];
  for (let limit = 8000; ; limit = Math.round(limit * 1.15)) {
    list.length = 0;                             // every form with A + C <= limit
    for (let b = 0; b * b + 32 <= limit * limit / 4; b++) {
      const v = b * b + 32;
      for (let A = 1; A * A <= v; A++) if (v % A === 0) {
        const C = v / A; if (A + C > limit || gcd(gcd(A, 2 * b), C) !== 1) continue;
        for (const [a, c] of A === C ? [[A, C]] : [[A, C], [C, A]]) { list.push([a, 2 * b, c]); if (b) list.push([a, -2 * b, c]); }
      }
    }
    if (list.length >= count) break;
  }
  list.sort((p, q) => p[0] + p[2] - q[0] - q[2] || p[0] - q[0] || p[1] - q[1]);
  return list.slice(0, count).map(f => ({f, id: reduceForm(...f).id}));
}

let kept = null; export const allForms = () => kept ??= forms128();        // the list is needed by the picture and by the sentence

// ---- Prime cube: Gray-code coordinates, same bit order as cube/grid.js.
const ungray = g => { let v = 0; for (; g; g >>>= 1) v ^= g; return v; };
export function cell(m, n = 14) { const g = [0, 0, 0]; for (let i = 0; i < n; i++) g[i % 3] = g[i % 3] << 1 | (m >> i & 1); return g.map(ungray); }
export const childZ = (z, end) => 2 * z + ((z & 1) ^ end);

// ---- Primes below 16,384.
export const prime = new Uint8Array(COUNT).fill(1); prime[0] = prime[1] = 0;
for (let i = 2; i * i < COUNT; i++) if (prime[i]) for (let j = i * i; j < COUNT; j += i) prime[j] = 0;
need(prime.reduce((a, b) => a + b, 0) === 1900, 'primes below 16,384');
export function factors(n) { const out = []; for (let p = 2; p * p <= n; p++) while (n % p === 0) { out.push(p); n /= p; } if (n > 1) out.push(n); return out; }

// ---- Conjecture C, upper half. Groenland and Johnston proved that a k-dimensional subspace with more than 2^(k-1)
// cube vertices has 2^(k-1) + 2^i of them, or 35 * 2^(k-6). Each count is judged in the smallest dimension that can hold it.
export const dimension = n => n < 2 ? 0 : 32 - Math.clz32(n - 1);          // the k with 2^(k-1) < n <= 2^k
export function attainable(n) { const k = dimension(n), rest = n - 2 ** (k - 1); return n === 1 || Number.isInteger(Math.log2(rest)) || (k >= 6 && n === 35 * 2 ** (k - 6)); }
{
  const seen = Array(15).fill(0); for (let n = 1; n <= COUNT; n++) if (attainable(n)) seen[dimension(n)]++;
  need(seen.every((v, k) => v === (k < 1 ? 1 : k < 6 ? k : k + 1)), 'attainable counts');
  need(upperCounts.every(attainable) && !attainable(7) && !attainable(4481), 'upper half at k = 13');
}

// ---- A cover with 28 guesses: 14 words and their complements, from circulant D-optimal matrices of order 14 (paper, page 10; words from Limits/proofs/M5Upper.md). Hamalainen, Honkala, Kaikkonen and Litsyn (1993) gave an earlier cover of size 28.
export const cover28 = (a => [...a, ...a.map(x => 16383 - x)])([1409, 2818, 5636, 11272, 6288, 12576, 8896, 174, 348, 569, 1138, 2149, 4171, 8215]);
export function reachOf(list) { const d = new Uint8Array(COUNT).fill(15); for (const g of list) for (let x = 0; x < COUNT; x++) { const e = pop[x ^ g]; if (e < d[x]) d[x] = e; } return d; }
{ const d = reachOf(cover28), h = [0, 0, 0, 0, 0]; for (const v of d) { need(v <= 4, 'cover of 28'); h[v]++; } need(h.join() === '28,392,2548,8652,4764', 'distances in the cover of 28'); }

// ---- First gap: the number of points in the recorded example with exactly n open sets, n = 1 to 6,911.
// One base-18 digit each, the lengths of the orders in first-gap/orders.json. An example, not always the fewest points possible.
const SIZES = '0122334344545554556566656666767566767776777777867777878788878886778788978888989788988898989899978888989899a8999899999998999999a78898999899a9aaa89999a9a99aa9aaa899a99aa9a9a9aaa9aab9aaa9aaaaaab89999a9a9aab9aaa9aababaa9aaaaaab9aababaaaaababab9aaaaaababababba899a9aab9aababab9aababbbabbbabbb9aaaababaabbabbbabababbbabbbbbbb9aabaabbabababbbabbbabbbabbcbbbbabbbbbbcabbbbbbcabbcbcbbbcbcbccc9aaaabababbcabbbabbcbbccabbbbcbbabbcbcccbbbcbbbcabbbbcbcbbbcbcccabbcbccbbbbbbcbcbcbcbcccbcccbcccabbbbbbcbcbcbccbbcbcbcccbcccccbc9aababbcabbcbcccabbcbcccbcccbcccabbcbcccbcccbcccbbccbcccbccdccccabbbbcbcbbccbcccbcbcbcccbcccccccbccdbcccbcccccccbccccccccdcdccccabbcbbcdbcbcbcccbccdbcccbccdcdcdbccccdccbccdccccbccdcccccccccdcdbccdcdcdcccccccdbccccccdcccccdccbccdcdcdcccccdcdcdcdcddccdcdcccdabbbbcbcbccdbcccbccdcdddbccccdcdbccdccddcdcdcddcbccccdcdccddcdcdbccdcdddcdcdcccdcccdcdddcdcdcdddbccccdcdccddcdddcdcdcdddcddcddcdbccdcddccccdcdcdcdcdcdcdcdddcdddcdddcdddcdddddddcdddddddcdddddddbccccccdcdcdcddccdcdcdddcdddddcdcdddcdddcdddddddcdddddddddddcdddabbcbccdbccdcdddbccdcdddcddecdddbccdcdddcdddcdddcdddcdddcddddddebccdcdddcddecdddccddcdddcddeddddcdcdcdddcdddddddcddddddddddddddebccccdcdccddcdddcdcdcdddcddddddecddecdddcddeddddcddddddddddddeddcddedddecdddddddcddddedddddedddecddddededededddddededdeededddedebccdccddcdcdcdddcdddcddecddededecddddedecddddddecddededddededddecddddedddddeddddcddeddeededddeddcddedededddedededededededededddecddedededddddddedddedededededeeecddddddedddedeeddededededdeddedecddedeeedededdeededededddededededeeedeeedeeeeededeeedeeedededeeebccccdcdcddecdddcddedeeecddddedecddedeeedededeeecddddededeeedeeecddeddeededededddddedeeeddeededecddddededeeedeeedddedeeedeeededecddedeeedededdeedddddededededeeedededeeedeeeeeeedeeedeeedeeeeeeecddddededdeedeeedededeeedeedeededeeedeeedeeeeeeedeeeeedeeeeedeeecddedeeddddedededededeeedeeedeeedeeedeeedeeedeeedeeeeeeedeeeeeeedeeeeeeedeeeeeeedeeeeeeeeeeeeeeedeeeeeefeeeeeeeedeefeeeeeeeeeeeecddddddedededeeddededeeedeeeeededeeedeeedeeeeeeedeeeeeeeeeeedeeedeeeeeefdeeeeeeedeeeeeeeeeeeeeeedeeeeeeeeeeeeeeeefefeeefdeeeeeefbccdcddecddedeeecddedeeedeeedeeecddedeefdeeedeeedeefdeeedeeeeeefcddedeeedeeedeeedeeedeeedeeeeeeeddefdeeedeefeeefdeeeeeefeeefeeeecddedeefdeeedeeeddeedeeedeefeeefdededeefdeefeeeedeeeeeeeeeeeefefdeefdeeedeefeeeedeefeeefeeeeefefdeeeeeefefefeeefefefefeeefefefefcddddededdeedeeedededeeedeeeeeefdeefdeeedeefeeefdeeeefefefefefeedeefefefdeeeeeeedeefeeeeeeeeefefdeeeeeefeeefefeeefefeeefeeeeefefdeefefefeeefeeeedeeeefeeeeefefefdeefefefefeeefefefefefefefefeeefdeeeefefefefeeeeefefefefefeeefefeeffeffeefefefefefeeefefefefefffcddeddefdededeeedeefdeefdeefefefdeeeefefdeefeeefdeefefeeefeeefefdeefefefeeefeeefdeefeeefefefefeedeefefefeeefefefeeefefffefefeeefdeeeefeeeeefeeeeefefeeefefeeefefdeefeeffefefeffeeeefefefeeffefefdeefefefefefeeffefefefefefefefefefffefffeffeefefefffeeefefefefffdeefefefeeeeeeefeeefefefefefefffefefefffefffefffefffefffefffffffdeeeeeefeeefeffeefefefffeefeffefefffefffefffeeffefefffefefffefffdeefefffefefefffefefeffeefefefefefffefffefffefefefffefffefffefffefffffffefffffffefffffffffffefffefffffffefffffffefffefffefffffffcddddededeefdeeedeefefffdeeeefefdeefefffefefefffdeeeefefefffefffdeefefffefefefefefffefffefffefffdeeeefefefffefffeeefefffefffffefdeefeeffefefeffeefefefefeeffefefefefefffefffffffefefefffefffefffdeeeefefefffefffeeefefffefffffefefefefffefffffffeffeffefefffefffdeefefffefefeeffeeefefffefefefffefefefefefffefffefffefffefffffffefffefffefffffffefffffffffffffffeffffffgefffffffefffffffffffffffdeeeefefeeffefffefefefffeffeffefefffefffefffffffefffffefffffefffefffffffefffffffefffffffffffffffefffffffffffefffffffffffeffffffgdeefeffeeeefefefefefefffefffefffefffefffefffffffeffgffffefffffffefffffffefffffffefffffffefffffffeffffffffffgffffefffffffffffffffeffgffffffffffffefffffffffffffffeffffffffffffffffgfffffgfffffffgeffgfffffffgfffffffffffgffffffffeffgfffffgfffgfffffgfffffffffgfgdeeeeeefefefeffeefefefffefffffefefffefffeffgfffgefffffffffffefffeffgfffgefffffffefffffffffffffffeffffffgfffgfffffffgfffgeffffffgeffgfgfffffgffffeffffffffffffgffeffffffgfgfffgfffgfgfgfffffffffgeffffgfffffgfffffgfgfffgfffffgfgffgffgfffgfffffgeffffffgfgfgfggfcddedeefdeefefffdeefefffeffgefffdeefeffgeffgefffeffgefffeffffffgdeefefffefffefffeffgefffefffffffeffgefffeffgfffgeffgfffffgfgfffgdeefeffgefffefffefffefffeffffgfgeefgefffeffgffffeffffffgfffgfgfgefefeffgeffgfffgeffgfffgfgfgfgfgeffffffgfffgfgfffgfgfffgfgfffgfgdeefeffgeffgefffeeffefffeffgfgfgefefeffgeffffffgeffffgfgfgfgfgfgefffeffgeffgffffeffgfffffffffgfgeffgfffffgfgfffgfgfgfgfgfgfgfgfgeffgffffeffgfgffeffgfffgfffffgfgeffffgfgfffgfffgfgfgfgfgfgfgfgfgeffgfgfgfgfgfgfgfgfgfgfgfgfgfgfgfgfgfgfgfgfgfgfgfgfgfgfgfgfgfgggdeeeefefeeffefffefefefffeffffffgeffgefffeffgfffgeffffgfgfgfgfgffeffgfgfgeffffffgeffgfgfgfgfgfgfgeffffgfgfgfgfgfffgfgfffgfgfgfgfgeffgfgfgfffgffffeffffffffffffgfgeffgfffgfgfffgfgfffgfgfgfgfgfffgeffffffgfgfgfgfffgfgfgfgfffffgfgffggfgggfgfgfffgfgfffgfgfgfgfgggeffgfgfgfffffffffffffgfffgfgfgfgeffffgfgffggfgfgfffgfgggfgfffgfgeffgfgfgfgfgffggfgfffgfgfgfgfgfgfgggfgggfgggfgfgfffgfgfgfgfgfgggeffffgfgfgfgfffffgfgfgfgfgfffgfgfgggfggffgfgfgfgfggffgfgffggfgggfgfgggggfgfgggfgfgggfgggfgfgfgggfgggfgfgfgggfgggfgggfgggfgggggggdeefeefgefefefffeffgeffgeffgfgfgeffffgfgeffgfffgeffgfgfffgfgfgggeffffgfgfffgfgfgeffgffggfgfffgffeffgfgfgfffgfffgfgfgfgfgfgfgfffgeffgfgfgfffgfgfgfffgfgfgfgfgfgfgeffgffggfffgfgfffgfgfgfgffggfgfgeffgfgfgfgfgffggfgfgfgfgfgfgfgfgfgfgfgggfgggggfgfgggfffgfgfgfgggeffffgfffffgfffffgfgfffgfgfffgfgfgggfgfgfgfgfgggfgggfgfgfgggfgggeffgffggfgfgfggffffgfgggffggggfgfgfgfgfgfgggffggfgfgggfgfgggfgggeffgfgggfgfgfgggfgfgffggfgfgfgfgfgggfgfgfggffgfgfgggfgfgfgggfgggfgggggggfgggggggfgggggfgfgggfgggfgggggggfgfgfgggfgggfgggfgggggggeffgfgggfffffffgfffgfgfgfgfgfgggfgfgfgggfgggfgggfgggfgggfgggggggfgggfgggfgggggggfgggggggfgggggggfgggggggfgggggggfgggggggggggggggeffffffgfffgfggffgfgfgggffgfggfgfgggfgggfggggfggfgfgggfgggggfgggfgggggggfgggggggfgggggggfgfgggggfgggfgggggggfgggfgggggggfgggggggeffgfgggfgfgfgggfgfgfggffgfgfgfgfgggfgggfgggggfgfgggfgggfgggfgggfgggggggfgggggggfgggggggfgggfgggfgggggggfgggggggfgggggggfgggggggfgggggggggggggggfgggggggggggggggfgggggggggggggggggggggggfgggggggfgggggggggggggggfgggggggggggggggfgggggggfgggggggfgggggggggggggggdeeeefefeffgefffeffgfgggeffffgfgeffgfgggfgfgfgggeffffgfgfgggfgggeffgfgggfgfgfgfgfgggfgggfgggfgggeffffgfgfgggfgggfgfgfgggfgggggfgeffgfgggfgfgfgggfgggfgfgfgggfgggffggfgggfgggggggffggfgggfgggggggeffffgfgfgggfgggfgfgfgggfgggggfgfffgfgggfgggggggfgggggfgggggfgggeffgffggfgfgfggffgfgfgggffggfgfgfggffgfgfgggfgggfgfgfgggfgggfgggfgggfgggfgggggggfgggggggggggggggfgggfgggfgggggggfgggggggfgggggggeffffgfgfgggfgggfffgfgggfgggggfgfgfgfgggfgggggggfggfggfgggggfgggfgggfgggfgggggggfgggggggggggggggfgggggfgggggfgggfgggggggfgggggggeffgfgggfgfgffggfffgfgggfgfgfgggfgfgfgggfgggggggfgggfgggfgggggggfgggfgggfgggfgggfgggggggfgggggggfgggggggfgggggggfgggggggggggggggfgggggggfgggggggfgggggggggggggggfgggggggggggggggggggggggggggggggfgggggggggggggggfgggggggggggggggfggggggggggggggggggggggggggggggh';
export const orderSize = n => n >= 1 && n <= 6911 ? parseInt(SIZES[n - 1], 18) : null;
need(SIZES.length === 6911 && orderSize(6911) === 17 && [...SIZES].slice(0, 6910).every(c => parseInt(c, 18) <= 16), 'sizes of the example orders');
