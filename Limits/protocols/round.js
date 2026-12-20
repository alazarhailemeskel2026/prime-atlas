'use strict';
// Optional extension for 1,024*r equiprobable shared choices and no private coins.
// Coordinates are zero-based. Public block k uses only k modulo 7.
function createRoundedAccess(codec){
  if(!codec)codec=typeof module==='object'&&module.exports?require('./access.js')():createBitAccess();
  const order=[1,3,5,8,10,12,0,2,4,6,7,9,11,13];
  const orderIndex=Array.from({length:14},(_,j)=>order.indexOf(j));
  const valid=(x,n)=>{if(!Number.isSafeInteger(x)||x<0||x>=n)throw RangeError('Out of range.');return x};
  const turn=(k,j)=>(6*(valid(k,Number.MAX_SAFE_INTEGER)%7)+j)%14;
  function send(word,h,k){
    valid(word,16384);
    let z=0;
    for(let t=0;t<14;t++)z|=((word>>>turn(k,t))&1)<<order[t];
    return codec.send(z,h);
  }
  function read(message,h,k,j){
    valid(j,14);
    return codec.read(message,h,order[(j+14-turn(k,0))%14]);
  }
  function receive(message,h,k){
    const z=codec.receive(message,h);
    let word=0;
    for(let i=0;i<14;i++)word|=((z>>>i)&1)<<turn(k,orderIndex[i]);
    return word;
  }
  function bounds(repetitions){
    const r=BigInt(repetitions);
    if(r<1n)throw RangeError('Use a positive repetition count.');
    const seeds=1024n*r,errors=(887n*seeds+3583n)/3584n;
    return {seeds,maximumErrors:errors,minimumCorrect:seeds-errors,thresholdFails:43n*r};
  }
  return {send,receive,read,bounds};
}
if(typeof module==='object'&&module.exports)module.exports=createRoundedAccess;
