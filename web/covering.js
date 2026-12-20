'use strict';
(()=>{
const D=window.PRIME_DATA,Q=s=>document.querySelector(s),all=s=>[...document.querySelectorAll(s)];
if (!D||D.counts.length!==4096||D.anchors.length!==16384||D.counts.reduce((a,b)=>a+b,0)!==252252704148404) throw Error('The census did not load.');
const num=n=>n.toLocaleString('en-US');
const pc=new Uint8Array(16384);
for(let i=1;i<pc.length;i++)pc[i]=1+pc[i&(i-1)];
const rows=Array.from({length:16},(_,m)=>D.sites.reduce((s,v,j)=>s|((pc[m&(j+1)]&1)<<j),0));
const meet=n=>Math.min(...rows.map(r=>pc[r^n]));
const dist=Uint8Array.from({length:16384},(_,i)=>meet(i));
if(dist.filter(d=>d>=5).length!==688||dist.reduce((a,b)=>a+b,0)!==56768)throw Error('Simplex check failed.');
let mask=16383;
const buttons=D.sites.map((d,j)=>{
 const t=document.createElement('div');t.className='bit';
 t.innerHTML='<label for="b'+j+'">+'+d+'</label><button id="b'+j+'" type="button"></button><span></span>';
 Q('#bits').append(t);
 t.children[1].onclick=()=>set(mask^(1<<j));
 return t;
});
function set(m){
 mask=m;
 const closest=rows.find(r=>pc[r^m]===dist[m]);
 Q('#anchor').textContent=num(BigInt(D.anchors[m]));
 buttons.forEach((t,j)=>{
  const a=(m>>j)&1,b=(closest>>j)&1;
  t.classList.toggle('bad',a!==b);
  t.children[1].textContent=a;
  t.children[1].setAttribute('aria-pressed',String(!!a));
  t.children[1].setAttribute('aria-label','Offset +'+D.sites[j]+', '+num(BigInt(D.anchors[m])+BigInt(D.sites[j]))+(a?' is prime':' is composite')+'. Flip bit');
  t.children[2].textContent=b;
  t.children[2].setAttribute('aria-label','Nearest guess at +'+D.sites[j]+', '+b+(a===b?', correct':', incorrect'));
 });
 const errs=dist[m],n=rows.filter(r=>pc[r^m]===errs).length;
 Q('#feedback').innerHTML='<strong>'+(errs>4?'Miss':'Covered')+' · '+errs+' error'+(errs===1?'':'s')+'.</strong> '+(n>1?'The lower row shows one of '+n+' equally close guesses.':'The lower row shows the closest guess.');
 Q('#branch').href='cube/index.html#w='+m;
 Q('#jump').href='Prime%20Atlas%20-%20Coordinates.html#patterns/first/four/space/simplex/'+m;
}
Q('#new').onclick=()=>set((mask+1+Math.floor(Math.random()*16383))&16383);
Q('#miss').onclick=()=>{let i=mask;do{i=(i+1)&16383}while(dist[i]<5);set(i)};
set(mask);
Q('#copy').onclick=async()=>{
 const s=Q('#commands');
 try{await navigator.clipboard.writeText(s.textContent);Q('#copy').textContent='Copied'}
 catch(e){const r=document.createRange();r.selectNodeContents(s);const sel=window.getSelection();sel.removeAllRanges();sel.addRange(r);Q('#copy').textContent='Selected'}
 setTimeout(()=>{Q('#copy').textContent='Copy'},2200);
};
})();
