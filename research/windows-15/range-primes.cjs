'use strict';
// Independent segmented sieve for many short integer windows.
// For q wider than a window one residue comparison tests the whole window.
const A=require('node:assert/strict'),F=require('node:fs'),path=require('node:path');
const U=524288,MAX=1n<<66n;
function windowRecord(start,width,key=0){
 const low=BigInt(start),high=low+BigInt(width-1);
 A(low>=2n&&high<MAX&&Number.isInteger(width)&&width>0&&width<=1048576);
 const root=Math.ceil(Math.sqrt(Number(high)))+1;
 A(root*U<Number.MAX_SAFE_INTEGER);
 return {key,start:low,root,width,number:Number(low),wide:low>BigInt(Number.MAX_SAFE_INTEGER),
    upper:Number(low/BigInt(U)),lower:Number(low%BigInt(U)),bad:new Uint8Array(width)};
}
function basis(root){
 const mark=new Uint8Array(root+1),primes=[];
 for(let q=3;q<=root;q+=2)if(!mark[q]){
    primes.push(q);
    for(let m=q*q;m<=root;m+=2*q)mark[m]=1;
 }
 return Uint32Array.from(primes);
}
function sieve(records,progress=false){
 const rows=records.slice().sort((a,b)=>b.root-a.root);
 if(!rows.length)return;
 const max=rows[0].root,base=basis(Math.ceil(Math.sqrt(max))+1);
 const size=1<<19,mark=new Uint8Array(size),ps=new Float64Array(size+1);
 let active=rows.length,when=Date.now()+25000;
 for(let left=3;left<=max;left+=2*size){
    const end=Math.min(max+1,left+2*size);
    mark.fill(0);
    for(let i=0;i<base.length;i++){
       const q=base[i];if(q*q>=end)break;
       let x=Math.max(q*q,left+(q-left%q)%q);
       if(!(x%2))x+=q;
       for(let j=(x-left)/2;j<size;j+=q)mark[j]=1;
    }
    let n=0;if(left===3)ps[n++]=2;
    for(let j=0;j<size&&left+2*j<end;j++)if(!mark[j])ps[n++]=left+2*j;
    for(let i=0;i<active;i++){
       const {root,number,wide,upper,lower,width,bad}=rows[i];
       let j=0;
       if(left===3){
          for(;j<n;j++){
             const q=ps[j];if(q>root||q>width)break;
             const v=wide?((upper%q)*U+lower)%q:number%q;
             let k=v===0?0:q-v;if(number+k===q)k+=q;
             for(;k<width;k+=q)bad[k]=1;
          }
       }
       // All later primes are strictly larger than the window width.
       // When the lower endpoint is small, do not mark q itself.
       if(wide){
          for(;j<n;j++){
             const q=ps[j];if(q>root)break;
             const v=((upper%q)*U+lower)%q,k=v===0?0:q-v;
             if(k<width)bad[k]=1;
          }
       }else{
          for(;j<n;j++){
             const q=ps[j];if(q>root)break;
             const v=number%q,k=v===0?0:q-v;
             if(k<width&&number+k!==q)bad[k]=1;
          }
       }
    }
    while(active&&rows[active-1].root<end)active--;
    if(progress&&Date.now()>=when){
       console.log(new Date().toISOString(),'through divisor',end-1,'remaining windows',active,
          Math.ceil(process.memoryUsage().rss/1048576),'MiB');when=Date.now()+25000;
    }
 }
 A(active===0);
}
function verify(data,progress=false){
 const {h,k,small,W,r}=data;
 A(k>=1&&k<=15&&h.length===k+1&&small.length===1<<k);
 A(h[0]===0&&h.every((v,i)=>Number.isInteger(v)&&v>=0&&(!i||v>h[i-1])));
 const rows=small.map((p,i)=>windowRecord(p,1+h.at(-1),i));
 sieve(rows,progress);
 let hits=0,wide=0,top=0;
 for(let w=0;w<rows.length;w++){
    const row=rows[w];A.equal(Number(row.start%BigInt(W)),r);
    if(row.wide)wide++;
    if(row.start>rows[top].start)top=w;
    for(let j=0;j<row.width;j++){
       const i=h.indexOf(j),want=i===0||(i>0&&!!(w&(1<<(i-1))));
       A.equal(!row.bad[j],want);if(want)hits++;
    }
 }
 A.equal(hits,small.length*(1+k/2));
 if(data.limit!=null)A.equal(BigInt(data.limit),rows[top].start);
 return {k,words:rows.length,wide,integers:rows.length*(h.at(-1)+1),positives:hits,top,limit:small[top]};
}
module.exports={windowRecord,sieve,verify};
if(require.main===module){
 try{require('node:os').setPriority(10)}catch{}
 for(let file of process.argv.slice(2)){
    const data=JSON.parse(F.readFileSync(path.resolve(__dirname,file)));
    const out=verify(data,true);console.log('PASS',JSON.stringify(out),Math.ceil(process.memoryUsage().rss/1048576),'MiB');
    global.gc?.();
 }
}
