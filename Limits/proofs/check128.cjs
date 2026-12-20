"use strict";
// Exact audit of the radius-four obstruction for seventeen binary guesses.
// Run: node check128.cjs. Only the integer certificate comes from outside.
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const assert = require("node:assert/strict");
const input = fs.readFileSync(path.resolve(__dirname,"cert128.json"));
const cert = JSON.parse(input);
assert.deepEqual([cert.centers,cert.hypothesis,cert.slope,cert.tangent,cert.lambdaGram,cert.scale],
                 [17,127,22,15,1616000,15488000]);
const M = 15488000n;
const full = [2,4,6,8,10,12,14], short = full.slice(0,5);
const range = n => Array.from({length:n},(_,j)=>j);
const clip = a => Math.min(a,10);
const q = a => BigInt(4-a/2);
const min = (a,b) => a<b ? a : b;
function integer(x) { assert(Number.isSafeInteger(x)); return BigInt(x); }
function bin(n,k) {
  if (k<0 || k>n || !Number.isInteger(k)) return 0;
  let a=1;
  for (let i=1;i<=k;i++) a=a*(n-i+1)/i;
  assert(Number.isSafeInteger(a));
  return a;
}
const cap = bin(15,0)+bin(15,2)+bin(15,4);
assert.equal(cap,1471);

// A point at radius r differs from the origin in i of d special bits
// and r-i of the remaining 15-d. Its distance from center 2 is d+r-2i.
function capacity(d,r) {
  let v=0;
  for (let i=0;i<=r;i++) if (d+r-2*i<=4) v+=bin(d,i)*bin(15-d,r-i);
  return v;
}
const shells=[6,8,10,12,14];
const S = full.map(d=>shells.map(r=>capacity(d,r)));
const P = Object.fromEntries(short.map(d=>[d,integer([0,2,4].reduce((s,r)=>s+capacity(d,r),0))]));
assert.deepEqual(Object.values(P),[756n,426n,210n,70n,0n]);
for (const d of full) assert.equal(range(8).reduce((v,i)=>v+capacity(d,2*i),0),cap);

// Restore the number of coordinates in each of the four possible
// categories relative to the bitwise majority of the three centers.
// One factor per coordinate contributes the distances of a possible
// target to all three centers. Discard exponents above the radius.
function overlap(a,b,c,radius=0) {
  const R=Math.max(4,radius), w=R+1;
  const m=(a+b+c)/2;
  const factors=[15-m,m-c,m-b,m-a];
  if (Math.min(...factors)<0) return null;
  let poly = new Uint32Array(w*25);
  poly[0]=1;  // exponent i+w*(j+5k)
  for(let typ=0; typ<4; typ++) for(let t=0; t<factors[typ]; t++){
    const out=new Uint32Array(w*25);
    for(let s=0; s<w*25; s++) if(poly[s]){
      const i=s%w,j=Math.floor(s/w)%5,k=Math.floor(s/(5*w));
      for(let b=0; b<2; b++) {
        const v=i+(b^(typ===1)),u=j+(b^(typ===2)),z=k+(b^(typ===3));
        if (v<=R && u<=4 && z<=4) out[v+w*(u+5*z)]+=poly[s];
      }
    }
    poly=out;
  }
  let v=0;
  for (let i=radius;i<=R;i+=2) for(let j=0;j<5;j+=2) for(let k=0;k<5;k+=2) v+=poly[i+w*(j+5*k)];
  return BigInt(v);
}
const key=(a,b,c)=>[Math.min(a,b),Math.max(a,b),c].join(",");
const L={}, T={}, F={};
let cases=0;
for(const a of full) for(const b of full) for(const c of full) {
  const val=overlap(a,b,c);
  if(val===null) continue;
  const [u,v,w]=[a,b,c].map(clip);
  assert.equal(overlap(u,v,w),val);
  // A clipped triple can have several actual lifts. Minimize over all of them.
  const e=key(u,v,w), cnt=overlap(a,b,c,6);
  F[e]=e in F ? min(F[e],cnt) : cnt;
  cases++;
}
for(const a of short) for(const b of short) for(const c of short) {
  const e=key(a,b,c),x=cert.L[[Math.min(a,b),Math.max(a,b)].join(",")][c/2-1];
  const v=overlap(a,b,c);
  if (v===null) { assert.equal(x,null); continue; }
  L[e]=integer(x);T[e]=v;
}
for(const e of Object.keys(T)) {
  const [a,b,c]=e.split(",").map(Number);
  assert.equal(L[e]+L[key(a,c,b)]+L[key(b,c,a)],0n);
}
assert.equal(Object.keys(T).length,58);
assert.equal(Object.keys(F).length,58);

// For a given total number of ones after translation to a center,
// maximize pairwise distance across fifteen columns. A column of t
// ones contributes t*(17-t) to the sum of unordered distances.
let dist=[0];
for(let col=1;col<=15;col++){
  const next=Array(16*col+1).fill(-Infinity);
  for(let s=0;s<dist.length;s++) for(let t=0;t<=16;t++)
    next[s+t]=Math.max(next[s+t],dist[s]+t*(17-t));
  dist=next;
}
assert.deepEqual([2,4,6,8].map(c=>overlap(8,8,c,8)),[330n,195n,99n,36n]);
assert.deepEqual(S.map(u=>u[1]),[0,330,540,645,645,495,0]);
assert.deepEqual(S.map(u=>u[0]),[715,715,595,420,210,0,0]);
// Four words of weight 8 and pair distances >=10 would need 60 units
// of distance in 15 columns. Equality forces 30 ones, instead of 32.
assert.equal(10*bin(4,2),15*2*2);
assert.equal(4*8,32);
const G=22n, target=G*15n, lambda=1616000n, threshold=17500n;
assert.equal(2n*lambda*G*G,101n*M);
assert.equal(lambda%16n,0n);
assert.equal(2*(17*1471-16384+127),Number(threshold));
const coeff=new Map();
function values(g) {
  if(coeff.has(g))return coeff.get(g);
  const h=G-g;
  assert(h>=0n);
  const J=integer(cert.J[g]);
  assert(J>=0n);
  const row=cert.B[g].map(integer).concat(0n);
  assert.equal(row.length,5);
  const prices=cert.U[g].map(integer);
  assert.equal(prices.length,5);
  assert(prices.every(v=>v>=0n));
  const U=a=>prices[a/2-1];
  const B=a=>row[a/2-1];
  const K=a=>lambda*h*(G-16n*q(a))/16n;
  const A={},W={};
  for (const a of short) {
    const vals=range(16).map(i=>BigInt(2+i)).map(m=>P[a]*(2n*M+m*(m-2n)*B(a))/m);
    A[a]=vals.reduce(min);
    assert(A[a]>=0n);
    for(let m=2n;m<=17n;m++)assert(m*A[a]<=P[a]*(2n*M+m*(m-2n)*B(a)));
    for (const b of short) {
      const alternatives=[];
      for (const c of short) {
        const e=key(a,b,c);
        if(e in T) alternatives.push(L[e]-(B(a)+B(b))*T[e]-(q(a)+q(b))*K(c)-J*q(c)+(U(a)+U(b))*F[e]);
      }
      W[[a,b]]=alternatives.reduce(min);
    }
  }
  const result={A,K,W,J,h,U};coeff.set(g,result);return result;
}
let total=0,eligible=0,compressed=0,low=null,witness;
for(let a=0;a<=16;a++)for(let b=0;b<=16-a;b++)for(let c=0;c<=16-a-b;c++)
for(let d=0;d<=16-a-b-c;d++) {
  const e=16-a-b-c-d, type=[a,b,c,d,e];
  const list=short.flatMap((r,j)=>Array(type[j]).fill(r));
  const g=list.reduce((z,r)=>z+q(r),0n);
  const max8=list.reduce((z,r)=>z+capacity(r,8),0)-36*Math.max(0,d-3);
  let E=Infinity;
  for(let u=0;u<=e;u++)for(let v=0;v<=e-u;v++) {
    total++;
    const n=[a,b,c,d,e-u-v,u,v];
    const deficit=shells.reduce((z,r,s)=>z+Math.max(0,bin(15,r)-n.reduce((x,m,i)=>x+m*S[i][s],0)),0);
    if(deficit>127 || max8<bin(15,8)-127)continue;
    eligible++;
    const ones=n.reduce((s,m,i)=>s+m*full[i],0);
    assert.equal(dist[ones]%2,0);
    const energy=4*bin(17,2)-dist[ones]/2+u+2*v;
    assert(energy>=4);
    E=Math.min(E,energy);
  }
  if(E===Infinity)continue;
  compressed++;
  const {A,K,W,J,h,U}=values(g);
  const upper6=integer(list.reduce((s,r)=>s+capacity(r,6),0)-bin(15,6)+127);
  assert(upper6>=0n);
  let value=J*(integer(E)-g);
  for(let j=0;j<16;j++){
    const x=list[j];
    value+=A[x]-q(x)*K(x)-U(x)*upper6;
    for(let k=0;k<j;k++)value+=W[[x,list[k]]];
  }
  const gap=17n*value-lambda*(17n*(4n*h*h-target*h/2n)+target*target/4n)-threshold*M;
  if(low===null||gap<low){low=gap;witness=type;}
}
console.log("Certificate SHA256",crypto.createHash("sha256").update(input).digest("hex"));
console.log({cases,total,eligible,compressed,low,witness});
assert.equal(total,74613);
console.log('Degree range',String([...coeff.keys()].reduce(min)),String([...coeff.keys()].reduce((a,b)=>a>b?a:b)));
assert(low>0n);
console.log("PASS. Any 17 radius-4 balls in the 14-cube leave at least 128 words.");

