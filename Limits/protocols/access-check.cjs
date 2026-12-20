'use strict';
const A=require('node:assert/strict'),access=require('./access.js')();
const pop=Uint8Array.from({length:16384},(_,i)=>i.toString(2).replaceAll('0','').length);
const mask=h=>[2,4,5,6,8,9,10,11,12,13].reduce((w,j,l)=>w|(((h>>l)&1)<<j),0);
const code=Array.from({length:16},(_,m)=>Array.from({length:14},(_,j)=>pop[(j+1)&m]%2)
    .reduce((v,b,j)=>v+b*2**j,0));
const target=[1,14,91,364,511,42,1],marginal=Array(14).fill(1774);
const nearest=Uint8Array.from({length:16384},(_,w)=>Math.min(...code.map(c=>pop[c^w])));
const masks=Uint16Array.from({length:1024},(_,h)=>mask(h));
for(let m=0;m<16;m++)for(let h=0;h<1024;h++){
  const out=access.receive(m,h);
  A.equal(out,code[m]^masks[h]);
  for(let j=0;j<14;j++)A.equal(access.read(m,h,j),(out>>>j)&1);
}
for(const w of [-1,0.25,16384,NaN,'1',null])A.throws(()=>access.send(w,0,0));
A.throws(()=>access.send(0,1024,0));A.throws(()=>access.send(0,0,7));
A.throws(()=>access.read(0,0,14));A.throws(()=>access.receive(16,0));
const full=process.argv.includes('--all');
const inputs=full?Array.from({length:16384},(_,i)=>i):
  [0,1,16383,16127,5779,12345,...code,...Array.from({length:128},(_,i)=>(83*i+4047)%16384)];
const count=new Uint32Array(14),bins=new Uint16Array(7);
for(const x of inputs){
  count.fill(0);
  for(let k=0;k<7;k++){
    bins.fill(0);
    for(let h=0;h<1024;h++){
      const m=access.send(x,h,k),e=x^access.receive(m,h);
      if(pop[e]!==nearest[x^masks[h]])throw Error('The encoder did not choose a nearest word.');
      bins[pop[e]]++;
      for(let g=e;g;g&=g-1)count[31-Math.clz32(g&-g)]++;
    }
    for(let i=0;i<7;i++)if(bins[i]!==target[i])throw Error('Histogram mismatch.');
  }
  for(let j=0;j<14;j++)if(count[j]!==1774)throw Error('A query has incorrect success rate.');
}
const example=access.frequencies(5779);
A.deepEqual(example.errors,marginal);
A.deepEqual(example.distances.slice(0,7),target.map(t=>7*t));
const raw=Array(14).fill(0);
for(let h=0;h<1024;h++){
  const e=access.receive(access.send(0,h,0),h);
  for(let j=0;j<14;j++)raw[j]+=(e>>>j)&1;
}
A.deepEqual(raw,[253,254,253,254,253,254,253,253,254,253,254,253,254,253]);
const d=access.send(5779,123,4);
console.log('One query',{input:5779,shift:123,choice:4,message:d,
  recovered:access.receive(d,123),bit0:access.read(d,123,0)});
console.log('PASS',inputs.length,'targets,',inputs.length*7168,'encodings. Every position has 5394/7168 success.');
console.log('Each sender choice separately has the exact distance counts',target);
// Spectral certificate for uniqueness of the distribution on translates.
const transform=Array.from(masks,h=>nearest[h]);
for(let t=1;t<1024;t*=2)for(let j=0;j<1024;j++)if(!(j&t)){
  const a=transform[j],b=transform[j|t];transform[j]=a+b;transform[j|t]=a-b;
}
A.equal(transform[0],3548);
const freq={};
for(let j=1;j<1024;j++)freq[transform[j]]=(freq[transform[j]]||0)+1;
A.deepEqual(freq,{'-124':28,'-36':77,'-12':56,'-4':420,'4':252,'20':168,'28':14,'36':8});
console.log('PASS all 1,024 Walsh coefficients are nonzero.');
