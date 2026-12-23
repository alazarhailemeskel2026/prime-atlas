// Prime Atlas · rules that color a set by its size, and the largest closed family in each color.
// A family of sets is closed if it contains the union and the intersection of any two of its sets.
// The ground set has 14 elements. Read the 14 binary digits of a number from the left: digit i says whether element i belongs to its set.
// A choice of sizes is a bitmask, bit s stands for the sets with s elements. A rule is the bitmask of its amber sizes, the other sizes are mint.
import {MOST} from './families.js';

export const N = 14, EVERY = (1 << N + 1) - 1;
const need = (ok, why) => { if (!ok) throw Error('Check failed: ' + why); }, top = Y => 31 - Math.clz32(Y);
export const size = m => { let n = 0; for (; m; m &= m - 1) n++; return n; };
export const elements = m => Array.from({length: N}, (_, i) => i + 1).filter(i => m >> N - i & 1);
export const name = m => m ? `{${elements(m).join(', ')}}` : '∅';
export const sizesOf = rule => Array.from({length: N + 1}, (_, s) => s).filter(s => rule >> s & 1);

// Entry Y >> 1 of G: closed families from the empty set up to a set of the largest size in Y. F: the same without a condition on the largest size.
const G = Uint16Array.from(MOST.split(','), v => parseInt(v, 36)), F = new Uint16Array(G.length).fill(1);
for (let i = 1; i < G.length; i++) { const Y = 2 * i + 1; F[i] = Math.max(G[i], F[(Y ^ 1 << top(Y)) >> 1]); }

// The most sets in a closed family whose sizes all belong to `sizes`. Taking the smallest set away from all of them moves the family down to the empty set.
export function most(sizes) { let n = 0; for (let a = 0; a <= N; a++) if (sizes >> a & 1) n = Math.max(n, F[sizes >> a + 1]); return n; }
export const score = rule => [most(rule), most(EVERY ^ rule)];

// One closed family of that size as blocks [number of elements, blocks that must be there first]. Its sets are the choices that respect this order.
// The best value is known, so the search only has to meet it.
function blocks(Y) {
  const end = top(Y), goal = G[Y >> 1], ids = [0], sums = [0], list = []; let found = null; if (!end) return [];
  const go = (total, lastI, lastW, lastAt) => {
    if (found) return; const c = ids.length; if (total === end) { if (c === goal) found = list.map(b => [...b]); return; } if (c * F[Y >>> total + 1] < goal) return;
    for (let at = 0; at < c; at++) {
      const I = ids[at], from = sums[at]; if (from < lastI) continue;
      for (let w = 1; w <= end - total; w++) {
        if (from === lastI && (w < lastW || w === lastW && at < lastAt) || !(Y >> from + w & 1)) continue;
        let ok = true; for (let k = 0; k < c && ok; k++) if ((ids[k] & I) === I && !(Y >> sums[k] + w & 1)) ok = false; if (!ok) continue;
        for (let k = 0; k < c; k++) if ((ids[k] & I) === I) { ids.push(ids[k] | 1 << list.length); sums.push(sums[k] + w); }
        list.push([w, I]); go(total + w, from, w, at); list.pop(); ids.length = sums.length = c; if (found) return;
      }
    }
  };
  go(0, 0, 0, -1); need(found, 'family for ' + Y.toString(2)); return found;
}
const known = new Map();
// The tallest one among the largest closed families, built from real sets. If it can pass through the set `mine`, it does.
export function family(sizes, mine = -1) {
  const n = most(sizes); let best = null;
  if (!known.has(sizes)) { for (let a = 0; a <= N; a++) if (sizes >> a & 1) for (let t = N - a; t >= 0; t--) if (sizes >> a + t & 1) { const Y = sizes >> a & (2 << t) - 1; if (G[Y >> 1] === n && (!best || t > best.t)) best = {a, t, Y}; } known.set(sizes, best && {base: best.a, blocks: blocks(best.Y)}); }
  const {base, blocks: B} = known.get(sizes) ?? {}; if (!B) return {n: 0, sets: [], pairs: [], base: 0, blocks: []};
  const ideals = [0]; B.forEach(([, below], k) => { for (let i = 0, c = ideals.length; i < c; i++) if ((ideals[i] & below) === below) ideals.push(ideals[i] | 1 << k); });
  // Which elements make the blocks. Those of your set come first in the blocks of one member with as many elements.
  const weigh = I => B.reduce((s, [w], k) => s + (I >> k & 1 ? w : 0), base), own = mine < 0 ? -1 : ideals.findIndex(I => weigh(I) === size(mine)), yes = own < 0 ? [] : elements(mine), no = own < 0 ? elements((1 << N) - 1) : elements((1 << N) - 1 & ~mine);
  const take = (from, w) => from.splice(0, w).reduce((s, i) => s | 1 << N - i, 0), foot = take(own < 0 ? no : yes, base), part = B.map(([w], k) => take(own >= 0 && ideals[own] >> k & 1 ? yes : no, w));
  const set = I => part.reduce((s, b, k) => I >> k & 1 ? s | b : s, foot), sets = ideals.map(set), at = new Map(ideals.map((I, i) => [I, i])), pairs = [];
  ideals.forEach((I, i) => B.forEach(([, below], k) => { if (!(I >> k & 1) && (I & below) === below) pairs.push([i, at.get(I | 1 << k)]); }));       // one block more
  need(sets.length === n && sets.every(m => sizes >> size(m) & 1), 'size of the family'); return {n, sets, pairs, base, blocks: B, through: own >= 0};
}

// From one color for everything to a rule that reaches the least possible, one size at a time. The least possible for 14 elements is 8:
// 15 nested sets always contain 8 of one color, and this rule has no closed family with more than 8.
export const word = s => [...s].reduce((r, c, i) => r | (c === 'a') << i, 0);         // 'a' amber, any other letter mint, size 0 first
export const WAY = ['aaaaaaaaaaaaaaa', 'aaaaaaaaaaaaaam', 'aaaaaaaaaaaaamm', 'aaaaaaaaaaamamm', 'aaaaaaaaaammamm', 'amaaaaaaaammamm', 'amamaaaaaammamm', 'amammaaaaammamm', 'amammamaaammamm'].map(word), LEAST = 8;
need(G.length === 16384 && WAY.map(w => Math.max(...score(w))).join() === '16384,8192,4096,1025,513,130,36,19,8', 'table of families');
