'use strict';
const A=require('node:assert/strict');
const fixed=require('./access.js')(),round=require('./round.js')(fixed);
const pop=Uint8Array.from({length:16384},(_,x)=>x.toString(2).replaceAll('0','').length);
const full=process.argv.includes('--all');
const inputs=full?Array.from({length:16384},(_,i)=>i):
  [0,1,16383,16127,5779,12345,...Array.from({length:100},(_,i)=>i*101)];
for(let k=0;k<7;k++)for(let m=0;m<16;m++)for(let h=0;h<1024;h++){
  const out=round.receive(m,h,k);
  for(let j=0;j<14;j++)A.equal(round.read(m,h,k,j),(out>>>j)&1);
}
for(const x of inputs){
  const errors=new Uint32Array(14);
  for(let k=0;k<7;k++){
    let misses=0,total=0;
    for(let h=0;h<1024;h++){
      const y=round.receive(round.send(x,h,k),h,k),e=x^y;
      total+=pop[e];misses+=+(pop[e]>4);
      for(let g=e;g;g&=g-1)errors[31-Math.clz32(g&-g)]++;
    }
    A.equal(misses,43);A.equal(total,3548);
    const best=round.bounds(k+1);
    A.equal(BigInt(Math.max(...errors)),best.maximumErrors);
    A(Math.max(...errors)-Math.min(...errors)<=1);
  }
  A(errors.every(t=>t===1774));
}
console.log('PASS all seven rotation prefixes for',inputs.length,'inputs and all 14 requests per input.');
console.log('With ten shared bits',round.bounds(1));
console.log('With ten shared bits and a public draw from seven choices',round.bounds(7));
