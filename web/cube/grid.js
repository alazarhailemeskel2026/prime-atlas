'use strict';
// The coordinates use exactly the bit order of the original 14-switch map.
// Bit 0 is offset +4 and is printed first, at the left of the word.
const PrimeGrid = (() => {
  const count = 16384, offsets = [4,12,22,28,34,42,48,60,64,70,72,78,82,88];
  const word = mask => offsets.map((_, j) => mask >> j & 1).join('');
  function inverseGray(g) {
    let v = 0;
    for (; g; g >>>= 1) v ^= g;
    return v;
  }
  function coords(mask, bits = 14) {
    const g = [0,0,0];
    for (let i = 0; i < bits; i++) g[i % 3] = (g[i % 3] << 1) | (mask >> i & 1);
    return g.map(inverseGray);
  }
  const cells = Array.from({length: count}, (_, m) => coords(m));
  const at = new Uint16Array(count);
  cells.forEach(([x,y,z], m) => {at[x + 32*y + 1024*z] = m});
  const parent = (x,y,z) => at[x + 32*y + 1024*z];
  // Append a low Gray digit to z. The low *binary* digit alternates orientation.
  const childZ = (z, end) => 2*z + ((z & 1) ^ end);
  function read(data) {
    if (data.k !== 15 || data.W !== 210 || data.r !== 109 ||
        String(data.h) !== String([0,...offsets,90]) || data.small.length !== count*2)
      throw new Error('Unexpected prime window data');
    const starts = data.small.map(v => {
      if (!(typeof v === 'string' ? /^[0-9]+$/.test(v) : Number.isSafeInteger(v)))
        throw new Error('Inexact starting prime');
      const p = BigInt(v);
      if (p < 2n || p % 210n !== 109n) throw new Error('Unexpected residue');
      return p;
    });
    if (new Set(starts).size !== count*2) throw new Error('Repeated starting prime');
    return starts;
  }
  return {count, offsets, word, coords, cells, parent, childZ, read};
})();
if (typeof module !== 'undefined') module.exports = PrimeGrid;
