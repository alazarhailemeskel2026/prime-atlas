'use strict';
// Classical (14,4) random-access code, with an independent shared shift
// 0..1023 and a uniform 0..6 choice used only by the sender.
// Position zero is the first displayed observation, the least significant bit.
function createBitAccess(){
  const pop=new Uint8Array(16384);
  for(let x=1;x<16384;x++)pop[x]=pop[x>>>1]+(x&1);
  const valid=(n,limit,word)=>{
    if(!Number.isInteger(n)||n<0||n>=limit)throw RangeError(word+' must be an integer from 0 to '+(limit-1));
    return n;
  };
  const index=x=>(x&3)|((x>>>1)&4)|((x>>>4)&8);
  const f=new Uint16Array(16);
  for(let m=0;m<16;m++)for(let j=1;j<=14;j++)f[m]|=(pop[m&j]&1)<<(j-1);
  // The least representatives with positions 0, 1, 3, 7 set to zero.
  const lift=h=>((h&1)<<2)|((h&14)<<3)|((h&1008)<<4);
  const quotient=x=>{
    const t=x^f[index(x)];
    return ((t>>>2)&1)|((t>>>3)&14)|((t>>>4)&1008);
  };
  // Coordinates labelled 1..7 cycle under a binary linear transformation.
  // The partner of label j is 15 XOR j. Labels 0 and 15 stay fixed.
  const small=[0,2,4,6,3,1,7,5];
  const step=j=>j<8?small[j]:15^small[j^15];
  const rotate=x=>{
    let t=0;
    for(let j=1;j<=14;j++)t|=((x>>>(j-1))&1)<<(step(j)-1);
    return t;
  };
  // Start with first minimizers, then make two deterministic sweeps.
  // Replacing a leader by a tied leader never changes its Hamming error.
  const leaders=new Uint16Array(7*1024),load=new Int16Array(14);
  function adjust(x,d){for(let j=0;j<14;j++)if((x>>j)&1)load[j]+=d}
  function score(x){let s=0;for(let j=0;j<14;j++)if((x>>j)&1)s+=load[j];return s}
  for(let h=0;h<1024;h++){
    const z=lift(h);
    let e=z;
    for(let i=1;i<16;i++)if(pop[z^f[i]]<pop[e])e=z^f[i];
    leaders[h]=e;adjust(e,1);
  }
  for(let pass=0;pass<2;pass++)for(let h=0;h<1024;h++){
    const z=lift(h);
    let e=leaders[h];
    adjust(e,-1);
    for(let i=0;i<16;i++){
      const t=z^f[i];
      if(pop[t]===pop[e]&&score(t)<score(e))e=t;
    }
    leaders[h]=e;adjust(e,1);
  }
  for(let h=0;h<1024;h++){
    let e=leaders[h];
    for(let k=0;k<7;k++){
      leaders[(k<<10)|quotient(e)]=e;
      e=rotate(e);
    }
  }
  function send(word,shared,privateChoice=0){
    const z=valid(word,16384,'Word')^lift(valid(shared,1024,'Shared shift'));
    const e=leaders[(valid(privateChoice,7,'Sender choice')<<10)|quotient(z)];
    return index(z^e);
  }
  function receive(message,shared){
    return f[valid(message,16,'Message')]^lift(valid(shared,1024,'Shared shift'));
  }
  function read(message,shared,position){
    const j=valid(position,14,'Position');
    return (pop[valid(message,16,'Message')&(j+1)]&1)^
      ((lift(valid(shared,1024,'Shared shift'))>>>j)&1);
  }
  function frequencies(word){
    const errors=Array(14).fill(0),distances=Array(15).fill(0);
    for(let k=0;k<7;k++)for(let h=0;h<1024;h++){
      const e=word^receive(send(word,h,k),h);
      distances[pop[e]]++;
      for(let j=0;j<14;j++)errors[j]+=(e>>>j)&1;
    }
    return {total:7168,errors,correct:errors.map(t=>7168-t),distances};
  }
  return {send,receive,read,frequencies};
}
if(typeof module==='object'&&module.exports)module.exports=createBitAccess;
