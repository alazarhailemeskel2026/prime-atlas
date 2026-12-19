'use strict';
// Run from a checkout with Node 22+. No external packages or network access.
const fs = require('node:fs');
const path = require('node:path');
const os = require('node:os');
const A = require('node:assert/strict');
try {os.setPriority(os.constants.priority.PRIORITY_LOW)} catch {}
const lines = name => fs.readFileSync(path.join(__dirname,name),'utf8').trimEnd().split(/\r?\n/);
const grid = require('../../web/cube/grid.js');
const data = require('../../web/cube/switches-15.json');
const anchors = grid.read(data);
const pairs = lines('pairs.tsv');
const original = lines('../../Limits/anchors.txt').map(BigInt);
const offsets = [0,4,12,22,28,34,42,48,60,64,70,72,78,82,88,90];
A.deepEqual(data.h, offsets);
A.equal(anchors.length,32768);
A.equal(new Set(anchors).size,32768);
A.equal(original.length,16384);
A.equal(pairs.length,16385);
A.equal(data.k,15); A.equal(data.W,210); A.equal(data.r,109);
A.equal(anchors.reduce((a,b)=>a>b?a:b),749041670539093999n);
A.equal(BigInt(data.limit),749041670539093999n);
const cube = new Int32Array(32768).fill(-1);
let zeroOriginal = 0;
for (let m=0; m<16384; m++) {
  const [p0,p1] = [anchors[m],anchors[m+16384]];
  A.equal(p0%210n,109n); A.equal(p1%210n,109n);
  A.equal(original[m],p0<p1?p0:p1);
  if (p0===original[m]) zeroOriginal++;
  const bits=Array.from({length:14},(_,j)=>(m>>j)&1).join('');
  A.equal(grid.word(m),bits);
  A.equal(pairs[m+1],[bits,p0,p1,p0+90n,p1+90n].join('\t'));
  const [x,y,z] = grid.cells[m];
  A.equal(grid.parent(x,y,z),m);
  for (let end=0;end<=1;end++) {
    const index = m + 16384*end;
    const child = grid.childZ(z,end);
    A.equal(child>>1,z);
    A.deepEqual(grid.coords(index,15),[x,y,child]);
    const cell = x+32*y+1024*child;
    A.equal(cube[cell],-1);
    cube[cell]=index;
  }
}
console.log('PASS 16,384 pairs and original witnesses. Original +90 endings:',zeroOriginal,'composite,',16384-zeroOriginal,'prime.');
// Independently read the three Gray labels back into a mask, then test all edges.
let edges=0;
for (let cell=0;cell<32768;cell++) {
  const xyz=[cell&31,cell>>5&31,cell>>10];
  const g=xyz.map(j=>j^(j>>1));
  let m=0;
  for(let i=0;i<15;i++) m|=((g[i%3]>>(4-Math.floor(i/3)))&1)<<i;
  A.equal(cube[cell],m);
  for(let j=0;j<3;j++) if(xyz[j]<31) {
    const diff=m^cube[cell+(1<<(5*j))];
    A(diff>0 && (diff&(diff-1))===0);
    edges++;
  }
}
A.equal(edges,95232);
console.log('PASS 32,768 distinct Gray coordinates and all 95,232 one-bit edges.');
if(process.argv.includes('--pairs-only')){
  console.log('Index and geometry checks only. No primality tests in this mode.');
} else {
  const r=require('./range-primes.cjs').verify(data,true);
  A.equal(r.integers,2981888); A.equal(r.positives,278528);
  console.log('PASS all 32,768 prime and composite windows.',r);
}
