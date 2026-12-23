// Prime Atlas · one exact sentence about a number for each result.
// Pure functions of n, 1 to 16,383. Everything is computed here, nothing is looked up online.
import * as M from './math.js';
import {bits, formula, product, triple} from './scenes.js';

const {fmt, mod} = M, minus = n => String(n).replace('-', '−'), many = (n, one, more = one + 's') => `${fmt(n)} ${n === 1 ? one : more}`;

// ---- The number itself
let primes = null;                               // the first 16,383 primes
export function nthPrime(n) {
  if (!primes) { const top = 180600, s = new Uint8Array(top); primes = [0]; for (let i = 2; i < top; i++) if (!s[i]) { primes.push(i); for (let j = i * i; j < top; j += i) s[j] = 1; } }
  return primes[n];
}
export function itself(n) {
  if (n === 1) return '1 is neither prime nor composite.';
  if (M.prime[n]) return `${fmt(n)} is prime.`;
  let up = n; do up++; while (up < M.COUNT && !M.prime[up]);
  return `${fmt(n)} = ${product(n)}.` + (up < M.COUNT ? ` The next prime is ${fmt(up)}.` : '');
}

// ---- Always. n + 1 nested sets are closed, and the more frequent color has at least half of them.
export const subset = n => { const e = [...bits(n)].flatMap((b, i) => +b ? [i + 1] : []); return `{${e.join(', ')}}`; };          // digit i of the 14 says whether element i belongs to it
export const yourSet = n => `Your light is the set ${subset(n)}. Color the subsets of ${many(n, 'element')} any way you like, and one color has a closed family of at least ${many(Math.ceil((n + 1) / 2), 'set')}.`;
export const always = n => `Color the subsets of ${many(n, 'element')} with two colors, any way you like. One color then has a closed family of at least ${many(Math.ceil((n + 1) / 2), 'set')}.`;

// ---- Every
const graphs = new Map();
export function graph(n) { if (!graphs.has(n)) { const g = M.dainiak(n); graphs.set(n, {vertices: 2 * g.n, edges: g.edges.length}); if (graphs.size > 40) graphs.delete(graphs.keys().next().value); } return graphs.get(n); }
// target: the picture shows the graph for that number instead of yours.
export const every = (n, target) => target ? `This graph has ${graph(target).vertices} vertices. ` + (n === 1 ? 'Your number, 1, needs no vertices at all.' : `The one for your number, ${fmt(n)}, has ${graph(n).vertices}.`) : n === 1 ? 'A graph with no vertices has exactly one maximal independent set, the empty set.' : `This graph has ${graph(n).vertices} vertices and exactly ${fmt(n)} maximal independent sets.`;

// ---- Almost none. Judged in the smallest dimension with room for n vertices (Groenland and Johnston, Theorem 1).
export function seat(n) {
  const k = M.dimension(n), lo = k ? 2 ** (k - 1) + 1 : 1, hi = 2 ** k, can = M.attainable(n); let a = n, b = n;
  if (!can) { do a--; while (a >= lo && !M.attainable(a)); do b++; while (b <= hi && !M.attainable(b)); }
  return {k, can, below: !can && a >= lo ? a : null, above: !can && b <= hi ? b : null};
}
const an = k => k === 8 || k === 11 ? 'An' : 'A';
export function almostNone(n) {
  const {k, can, below, above} = seat(n);
  if (n === 1) return 'Your number is one of the few that can happen. The origin alone gives exactly 1 vertex.';
  if (can) return `Your number is one of the few that can happen. ${an(k)} ${k}-dimensional subspace can hold exactly ${fmt(n)} vertices of a cube.`;
  // An order on s points with n open sets gives an s-dimensional subspace with n vertices: one more coordinate x_i − x_j whenever i lies directly below j.
  const s = n < 6911 ? M.orderSize(n) : 0;
  return `Your number needs a larger dimension. ${an(k)} ${k}-dimensional subspace has room for ${fmt(2 ** k)} vertices of a cube but never holds exactly ${fmt(n)}. ` + (below && above ? `The nearest counts it can hold are ${fmt(below)} and ${fmt(above)}.` : `The nearest count it can hold is ${fmt(below ?? above)}.`) + (s ? ` With ${s} dimensions, ${fmt(n)} is possible.` : '');
}

// ---- At least
export function atLeast(n, list = M.guesses) {                               // list: the guesses that the tower shows
  const s = `Your number in 14 bits is ${bits(n)}. `, k = list.length; if (!k) return s + 'No guess has reached it yet, so its window is dark.';
  let d = 15, g = 0; list.forEach((x, i) => { const e = M.pop[x ^ n]; if (e < d) { d = e; g = i + 1; } });
  if (d === 0) return s + `It is guess ${g} itself.`;
  if (k === 1) return s + `The first guess differs from it in ${many(d, 'place')}, so its window is ${d > 4 ? 'still dark' : 'lit'}.`;
  return s + (d <= 4 ? `The closest of the ${k} guesses differs in ${many(d, 'place')}, so its window is lit.` : k < 16 ? `The ${k} guesses so far differ from it in ${d} or more places, so its window is still dark.` : `All ${k} guesses differ from it in ${d} or more places, so its window stays dark.`);
}

// ---- Either. The admissible value closest to n for q = 33, A = −5, B = 2.
export const admissible = M.admissible33, nearestAdmissible = M.nearest33;
export function either(n) {
  const a = nearestAdmissible(n), {u, r, c, x, y, sign} = a, term = (k, v) => `${k === 1 ? '' : k + '\u00a0·\u00a0'}${v}²`, s = sign > 0 ? '+1' : '−1', twin = u < n && admissible(2 * n - u) ? 2 * n - u : 0;
  return `${u === n ? `${fmt(n)} is admissible: ` : twin ? `The admissible values nearest to ${fmt(n)} are ${fmt(u)} and ${fmt(twin)}. Take ` : `The admissible value nearest to ${fmt(n)} is ${fmt(u)}: `}${fmt(u)} = ${term(r, x)} + ${term(c, y)}. Its sign is ${s}, and so are (${r}/5) and (${c}/5).`;
}

// ---- Exactly when. g(T) = T³ + 24T − 218 modulo 27.
export function exactlyWhen(n, g = M.residues(-8, 218)) {
  const T = mod(n, 27), v = g[T];
  return `${fmt(n)} leaves remainder ${T} when divided by 27. From ${T} the path ends at ${v}` + (v ? ', not at zero.' : '. That is one of the gold paths.');
}

// ---- The first
export function theFirst(n) {
  if (n === 6911) return 'You chose the gap itself. 16 points can’t make 6,911, and 17 can.';
  if (n > 6911) return `${fmt(n)} lies beyond the first gap. The theorem says nothing about it, so its string is not drawn.`;
  const s = M.orderSize(n); return n === 1 ? 'Exactly one open set needs no points at all.' : `Here is an example with ${s} ${s === 1 ? 'point' : 'points'} and exactly ${fmt(n)} open sets.`;
}

export const theString = n => n >= 6911 ? theFirst(n) : n === 1 ? 'Your string, 1, has no height. One open set needs no points at all.' : `Your string, ${fmt(n)}, is ${many(M.orderSize(n), 'point')} tall, because an example with that many points has exactly ${fmt(n)} open sets.`;

// ---- Not every. Form number n when the forms of discriminant −128 are listed by A + C.
export function notEvery(n, coins = false) {                               // coins: the classes have been gathered into four coins
  const {f, id} = M.allForms()[n], steps = M.reduceForm(...f).path.length - 1; if (coins) return `Form ${fmt(n)}, ${triple(f)}, now lies in the coin of its class, ${triple(M.classes128[id])}.`;
  return `Form ${fmt(n)} in this picture is ${triple(f)}. ` + (steps ? `It reaches ${triple(M.classes128[id])} in ${many(steps, 'step')}.` : 'It is already one of the four reduced forms.');
}
// The infinite family: (m, n) becomes (17m + 24n, 12m + 17n).
export function counterexample(i) { let m = 6n, n = 4n; for (let k = 0; k < i; k++) [m, n] = [17n * m + 24n * n, 12n * m + 17n * n]; if (m * m - 2n * n * n !== 4n) throw Error('Check failed: family'); return [m, n]; }

export const primeMap = n => `Prime number ${fmt(n)} is ${fmt(nthPrime(n))}.`;
export const pattern = n => { const on = M.SITES.filter((_, j) => n >> j & 1); return {on, count: on.length, word: M.word(n)}; };

export const ALL = {always, every, 'almost-none': almostNone, 'at-least': atLeast, either, 'exactly-when': exactlyWhen, 'the-first': theFirst, 'not-every': notEvery};
// The same facts for the card with all eight, where no picture stands beside them.
const window14 = n => { let d = 15; for (const x of M.guesses) d = Math.min(d, M.pop[x ^ n]); return d; };
export const CARD = {
  always,
  every: n => n === 1 ? 'A graph without edges has exactly one maximal independent set, all of its vertices.' : `There is a graph with ${graph(n).vertices} vertices and exactly ${fmt(n)} maximal independent sets.`,
  'almost-none': almostNone,
  'at-least': n => { const d = window14(n); return `Your number in 14 bits is ${bits(n)}. ` + (d ? d > 4 ? `It differs from each of my 16 guesses in ${d} or more places, so they miss it. Four are allowed.` : `The closest of my 16 guesses differs in ${many(d, 'place')}. Four are allowed, so it is covered.` : 'It is one of my 16 guesses.'); },
  either,
  'exactly-when': n => { const v = M.residues(-8, 218)[mod(n, 27)]; return `For T = ${fmt(n)}, the number T³\u00a0+\u00a024T\u00a0−\u00a0218 ${v ? `leaves remainder ${v} when divided by 27. The test needs a remainder of zero.` : 'is a multiple of 27. That is what the test asks for.'}`; },
  'the-first': n => n > 6911 ? `${fmt(n)} lies beyond the first gap on 16 points, which is 6,911. The theorem says nothing about it.` : n === 6911 ? theFirst(n) : n === 1 ? 'A topology on no points has exactly one open set.' : `There is a topology on ${many(M.orderSize(n), 'point')} with exactly ${fmt(n)} open sets.`,
  'not-every': n => { const {f, id} = M.allForms()[n], steps = M.reduceForm(...f).path.length - 1; return `Form ${fmt(n)} in my list for discriminant −128 is ${triple(f)}. ` + (steps ? `It reduces to ${triple(M.classes128[id])} in ${many(steps, 'step')}.` : 'It is one of the four reduced forms.'); }
};
{ // Checks against values worked out separately
  const need = (ok, why) => { if (!ok) throw Error('Check failed: ' + why); };
  need(nthPrime(1) === 2 && nthPrime(1900) === 16381 && nthPrime(10000) === 104729, 'nth prime');
  need(admissible(83)?.sign === -1 && admissible(83).r === 2 && admissible(83).x === 5 && admissible(83).y === 1, '83 = 2 · 5² + 33');
  need(counterexample(1).join() === '198,140' && counterexample(2).join() === '6726,4756', 'counterexamples');
}

// Stable chapter keys also keep previously shared links working.
export const TITLES = Object.freeze({
  "always": "Erdős–Ulam problem 1183, Part I",
  "every": "Dainiak’s conjecture",
  "almost-none": "Conjecture C on the hypercube",
  "at-least": "The 14-bit covering problem",
  "either": "Evans and Van Veen’s Conjecture 4.9",
  "exactly-when": "Conjectures 7.4 and 7.7 on cube roots",
  "the-first": "The first gap on 16 points",
  "not-every": "Sun’s Conjecture 8.1"
});
