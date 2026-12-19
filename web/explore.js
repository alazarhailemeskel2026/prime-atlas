'use strict';
(()=>{
const D=window.PRIME_DATA,Q=s=>document.querySelector(s),all=s=>[...document.querySelectorAll(s)];
if (!D||D.counts.length!==4096||D.anchors.length!==16384||D.counts.reduce((a,b)=>a+b,0)!==252252704148404) throw Error('The census did not load.');
const N=4096, tau=2*Math.PI, {sin,cos,sqrt}=Math, num=n=>n.toLocaleString('en-US');
const canvas=Q('#map'),ctx=canvas.getContext('2d'),spin=Q('#spin'),bubble=Q('#bubble');
let mode='ring',yaw=-.22,pitch=.61,pointer=null,marked=-1,timer=0,playing=!matchMedia('(prefers-reduced-motion:reduce)').matches;
const palette=[[97,106,248],[97,172,255],[82,231,217],[255,224,149],[255,142,73]];
function color(t){
 const v=Math.min(3.9999,t*4),j=Math.floor(v);
 return palette[j].map((n,a)=>Math.round(n+(v-j)*(palette[j+1][a]-n))).join(',');
}
const swatches=Array.from({length:192},(_,i)=>{
 const c=document.createElement('canvas'),rgb=color(i/191);c.width=c.height=42;
 const b=c.getContext('2d'),g=b.createRadialGradient(21,21,0,21,21,21);
 for(const [x,t] of [[0,1],[.19,1],[.225,.79],[.26,.24],[.47,.1],[.74,.03],[1,0]])g.addColorStop(x,'rgba('+rgb+','+t+')');
 b.fillStyle=g;b.fillRect(0,0,42,42);return c;
});
const points=D.counts.map((count,i)=>{
 const a=i%128,b=i>>7,u=tau*(a+(b%2)*.32)/128,v=tau*b/32+3*u;
 const radius=.682+.24*cos(v)+.048*sin(u*3-.8),h=.30*sin(v)+.09*sin(2*u+.6);
 const y=1-2*(i+.5)/N,s=i*2.399963229728653,r=sqrt(1-y*y);
 return {i,count,ring:[radius*cos(u),h,radius*sin(u)],cube:D.places[i].map(z=>(z-7.5)*.083),sphere:[r*cos(s)*.872,y*.872,r*sin(s)*.872],rank:0,px:0,py:0,pz:0};
});
points.slice().sort((a,b)=>a.count-b.count).forEach((p,i)=>p.rank=i/(N-1));
let width=0,height=0,dpr=1,list=points.slice(),visible=true;
let rand=21739;const random=()=>((rand=Math.imul(rand,1664525)+1013904223>>>0)/4294967296);
const stars=Array.from({length:321},()=>[random(),random(),.35+random()*.66,random()*.37]);
function paint(g,w,h,view,angle,tilt,dots,small=false){
 const cy=cos(angle),sy=sin(angle),cx=cos(tilt),sx=sin(tilt),O=w*.50,P=h*(small?.5:.47);
 const k=(view==='ring'?Math.min(w*.46,h*.56):view==='cube'?Math.min(w*.385,h*.408):Math.min(w*.47,h*.468));
 g.clearRect(0,0,w,h);
 if(!small){
  const glow=g.createRadialGradient(O,P,0,O,P,k*1.2);
  glow.addColorStop(0,'#153c5361');glow.addColorStop(.6,'#12395431');glow.addColorStop(1,'#0d234000');
  g.fillStyle=glow;g.fillRect(0,0,w,h);
  for(const [x,y,sz,al] of stars){
    g.globalAlpha=al;g.fillStyle='#a6dcff';g.fillRect(x*w,y*h,sz,sz);
  }
  g.globalAlpha=1;
 }
 for(const p of dots){
  const [x,y,z]=p[view],z2=z*cy-x*sy;
  p.pz=z2*cx+y*sx;
  const scale=k/(1-p.pz*.12);
  p.px=O+scale*(x*cy+z*sy);p.py=P+scale*(z2*sx-y*cx);
 }
 dots.sort((a,b)=>a.pz-b.pz);
 g.globalCompositeOperation='lighter';
 const base=Math.max(small?8.6:6.7,Math.min(21,k*(view==='ring'?.051:.044)));
 for(const p of dots){
   const side=base*(1.02+p.pz*.31);
   g.globalAlpha=Math.min(1,.73+.31*p.pz);
   g.drawImage(swatches[Math.round(p.rank*191)],p.px-side/2,p.py-side/2,side,side);
 }
 g.globalAlpha=1;g.globalCompositeOperation='source-over';
}
function draw(){
 if(!width||!height)return;
 paint(ctx,width,height,mode,yaw,pitch,list);
 if(marked<0){bubble.hidden=true;
 if(Q('#map-help').textContent!=='Drag to rotate · Select a point')Q('#map-help').textContent='Drag to rotate · Select a point';
 return}
 const m=points[marked];
 ctx.beginPath();ctx.arc(m.px,m.py,7,0,tau);ctx.strokeStyle='#fff';ctx.lineWidth=1.6;ctx.stroke();
 if(bubble.hidden||bubble.dataset.index!==String(marked)){
  bubble.innerHTML='<strong>'+num(m.count)+' primes</strong>Interval '+num(marked+1)+' of 4,096';
  bubble.dataset.index=String(marked);
  bubble.hidden=false;
 }
 const px=m.px-width*.09/1.18,py=m.py-height*.06/1.12;
 bubble.style.left=Math.max(0,Math.min(canvas.parentElement.clientWidth-bubble.offsetWidth,px-bubble.offsetWidth/2))+'px';
 bubble.style.top=(py<75?py+17:py-bubble.offsetHeight-15)+'px';
}
function size(){
 const box=canvas.getBoundingClientRect();width=box.width;height=box.height;dpr=Math.min(window.devicePixelRatio||1,2);
 canvas.width=Math.round(width*dpr);canvas.height=Math.round(height*dpr);
 ctx.setTransform(dpr,0,0,dpr,0,0);draw();
}
function frame(t){
 if(visible&&playing&&!pointer&&!document.hidden&&t-timer>34){
   yaw+=Math.min(70,t-timer)*.000089;timer=t;draw();
 }
 if(playing&&visible&&!document.hidden)raf=requestAnimationFrame(frame);else raf=0;
}
let raf=0;
function animate(){
 if(playing&&visible&&!document.hidden&&!raf)raf=requestAnimationFrame(frame);
}
function playback(on){
 playing=on;
 spin.innerHTML='<svg aria-hidden="true" width="18" height="18" viewBox="0 0 18 18" fill="currentColor">'+(on?'<path d="M4 3h3.4v12H4zm6.7 0H14v12h-3.3z"/>':'<path d="M5 2l11 7L5 16z"/>')+'</svg>';
 spin.setAttribute('aria-label',on?'Pause rotation':'Resume rotation');
 if(on){marked=-1;draw()}animate();
}
spin.onclick=()=>playback(!playing);
for(const b of all('[data-mode]'))b.onclick=()=>{
 mode=b.dataset.mode;marked=-1;
 [yaw,pitch]=mode==='ring'?[-.22,.61]:mode==='cube'?[.69,.46]:[-.42,.47];
 for(const v of all('[data-mode]'))v.setAttribute('aria-pressed',String(v===b));draw();
};
canvas.addEventListener('pointerdown',e=>{
 if(pointer||e.button!==0)return;
 canvas.setPointerCapture(e.pointerId);pointer={id:e.pointerId,x:e.clientX,y:e.clientY,a:yaw,t:pitch,drag:false};marked=-1;
});
canvas.addEventListener('pointermove',e=>{
 if(!pointer||e.pointerId!==pointer.id)return;
 const dx=e.clientX-pointer.x,dy=e.clientY-pointer.y;
 if(!pointer.drag&&Math.hypot(dx,dy)<4)return;
 pointer.drag=true;playback(false);
 yaw=pointer.a+dx*.008;pitch=pointer.t+dy*.008;
 draw();
});
function selectIndex(j){
 marked=j;playback(false);draw();
 Q('#map-help').textContent='Interval '+num(j+1)+' · '+num(D.counts[j])+' primes';
}
canvas.addEventListener('pointerup',e=>{
 if(!pointer||e.pointerId!==pointer.id)return;
 if(!pointer.drag){
  const box=canvas.getBoundingClientRect(),x=e.clientX-box.left,y=e.clientY-box.top;
  let best=Infinity,j=0;
  for(const p of list){const a=(p.px-x)**2+(p.py-y)**2;if(a<best){best=a;j=p.i}}
  selectIndex(j);
 }
 pointer=null;
});
canvas.addEventListener('lostpointercapture',()=>{pointer=null});
canvas.addEventListener('keydown',e=>{
 const {key}=e;
 if(['ArrowUp','ArrowDown','ArrowLeft','ArrowRight',' ','Enter','Escape','[',']'].includes(key))e.preventDefault();else return;
 if(key===' '){playback(!playing);return}
 if(key==='Enter'||key==='['||key===']'){selectIndex(marked<0?0:(marked+(key==='['?-1:1)+N)%N);return}
 if(key==='Escape'){marked=-1;draw();return}
 playback(false);yaw+=(key==='ArrowLeft'?-.09:key==='ArrowRight'?.09:0);pitch+=(key==='ArrowUp'?-.09:key==='ArrowDown'?.09:0);draw();
});
new ResizeObserver(size).observe(canvas);
new IntersectionObserver(v=>{visible=v[0].isIntersecting;animate()}).observe(canvas);
document.addEventListener('visibilitychange',animate);
size();playback(playing);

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
 Q('#branch').href='cube/#w='+m;
 Q('#jump').href='Prime%20Atlas%20-%20Coordinates.html#patterns/first/four/space/simplex/'+m;
}
Q('#new').onclick=()=>set((mask+1+Math.floor(Math.random()*16383))&16383);
Q('#miss').onclick=()=>{let i=mask;do{i=(i+1)&16383}while(dist[i]<5);set(i)};
set(mask);
for(const c of all('canvas[data-lab]')){
 const g=c.getContext('2d'),w=c.width,h=c.height;
 if(c.dataset.lab==='cube')paint(g,w,h,'cube',.685,.48,points.map(p=>({...p})),true);
 else if(c.dataset.lab==='pair'){
  const on=Array.from({length:1015},(_,i)=>[2,3,5,7,11,13,17,19,23,29,31].every(q=>(16095497357+i-507)%q));
  for(let j=0;j<2;j++)for(let i=0;i<1015;i++){
   const x=w/2+(i%35-17)*8+(j-.5)*310;
   const y=h/2+(Math.floor(i/35)-14)*8;
   g.beginPath();g.arc(x,y,on[i]?3.03:1.75,0,tau);
   g.fillStyle=on[i]?j?'#ffbc71':'#7fe6ec':'#29546c';g.fill();
  }
 }else{
  const gray=n=>n^(n>>1);
  for(let x=0;x<128;x++)for(let y=0;y<128;y++){
   const e=dist[gray(x)+(gray(y)<<7)];
   g.fillStyle=e<5?['#effdf7','#9eeded','#4ca7cc','#40789a','#1c415f'][e]:'#ffb36d';
   g.fillRect(w/2+(x-64)*2.24,h/2+(y-64)*2.24,2,2);
  }
 }
}
Q('#copy').onclick=async()=>{
 const s=Q('#commands');
 try{await navigator.clipboard.writeText(s.textContent);Q('#copy').textContent='Copied'}
 catch(e){const r=document.createRange();r.selectNodeContents(s);const sel=window.getSelection();sel.removeAllRanges();sel.addRange(r);Q('#copy').textContent='Selected'}
 setTimeout(()=>{Q('#copy').textContent='Copy'},2200);
};
})();
