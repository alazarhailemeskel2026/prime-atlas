'use strict';
const $=id=>document.getElementById(id),net=$('net'),g=net.getContext('2d'),fmt=v=>v.toLocaleString('en-US');
const pow=i=>1n<<BigInt(i), low=n=>pow(n)-1n, has=(x,i)=>Boolean(x&pow(i));
function bits(x){let r=0;while(x){x&=x-1n;r++}return r}
function must(val,reason){if(!val)throw new Error(reason)}
function core(data){
 const w=data.length,limit=1<<(3*w),r=w*w;
 let answer=0n;
 for(let set=0;set<limit;set++){
   let base=r,pre=w,pvt=w,controls=0,count=0,allowed=(1<<w)-1;
   for(let t=0;t<w;t++)if((set>>t)&1){base=Math.min(base,w*t);allowed&=1<<t}
   for(let j=0;j<w;j++)for(let b=0;b<2;b++)if((set>>(w+2*j+b))&1){
     pre=Math.min(pre,j);controls++;pvt=(controls===1?b:0);
     for(let t=0;t<w;t++)if(((data[t]>>j)&1)!==b)allowed&=~(1<<t)
   }
   while(allowed){count++;allowed&=allowed-1}
   answer+=pow(base+pre+pvt+count)
 }
 return answer;
}
function construct(k){
 const y=k.toString(2).length-1,w=Math.floor(Math.sqrt(y+9))-3,r=w*w;
 const residue=(k-core(Array(w).fill(0)))&low(r);
 const data=Array.from({length:w},(_,i)=>Number((residue>>BigInt(i*w))&low(w)));
 const c=core(data),d=(k-c)/pow(r);
 must(c+pow(r)*d===k&&d>=0n,'Correction failed');
 const names=[],down=[];
 function add(s,b){
   const j=names.length;names.push(s);down.push(b|pow(j));return j
 }
 const seq=(d+1n).toString(2).slice(1);
 [...seq].forEach((bit,i)=>{add('isolated'+i,0n);if(bit==='1')add('greatest'+i,low(names.length))});
 const below=low(names.length);
 const layer=(key,num,m)=>Array.from({length:num},(_,j)=>add(key+j,m));
 const base=layer('b',r,0n),prefix=layer('p',w,below),priv=layer('v',w,below),info=layer('D',w,below);
 const upper=(s,x)=>add(s,x.reduce((set,t)=>set|pow(t),below));
 for(let t=0;t<w;t++)upper('f'+t,base.slice(w*t).concat(info.filter((q,i)=>i!==t)));
 for(let j=0;j<w;j++)for(let b=0;b<2;b++){
   let x=prefix.slice(j).concat(priv.filter((q,i)=>!b||i!==j)).concat(info.filter((q,t)=>((data[t]>>j)&1)!==b));
   upper('u'+j+'_'+b,x);
 }
 const n=names.length,all=low(n),key=names.map((_,i)=>pow(i)),up=names.map(()=>0n),edges=[];
 down.forEach((v,j)=>{
   must((v>>BigInt(j))===1n,'Ordering');
   for(let i=0;i<n;i++)if(v&key[i]){
     must((down[i]&~v)===0n,'Transitivity');
     up[i]|=key[j];edges.push([i,n+j]);
   }
 });
 const memo=new Map(),group=down.map((mask,i)=>mask|up[i]);
 function branch(A){
   if(memo.has(A))return memo.get(A);
   let best=1,t=-1;
   for(let j=0;j<n;j++)if(A&key[j]){
     const score=bits(A&group[j]);if(score>best){best=score;t=j}
   }
   const l=t<0?0n:A&~up[t],z=t<0?0n:A&~down[t];
   const skip=t<0?0n:branch(l).size,size=t<0?pow(bits(A)):skip+branch(z).size;
   let v={t,l,z,skip,size};memo.set(A,v);return v
 }
 const total=branch(all).size;
 must(total===k,'Independent count failed');
 function unrank(num){
   must(num>=1n&&num<=k,'Invalid rank');
   let A=all,I=0n,Q=num-1n;
   while(A){
     const {t,l,z,skip}=branch(A);
     if(t<0){
       for(let j=0;j<n;j++)if(A&key[j]){if(Q&1n)I|=key[j];Q>>=1n}
       break
     }
     if(Q<skip)A=l;
     else{I|=A&down[t];A=z;Q-=skip}
   }
   return I
 }
 function ranking(I){
   let A=all,Q=1n;
   while(A){
     const {t,l,z,skip}=branch(A);
     if(t<0){
       let mult=1n;
       for(let j=0;j<n;j++)if(A&key[j]){if(I&key[j])Q+=mult;mult*=2n}
       break
     }
     if(I&key[t]){Q+=skip;A=z}else A=l
   }
   return Q
 }
 return {k,y,w,r,c,d,data,n,total,all,names,down,up,edges,key,unrank,ranking};
}
let graph,rank,ideal,chosen,point=-1,focus=-1,angle=-.22,pitch=.46,drag=null,frame=0,loc=[];
function readNumber(id,max){
 let s=$(id).value.trim();
 if(/^[0-9]{1,3}(,[0-9]{3})+$/.test(s))s=s.replaceAll(',','');
 if(!/^[0-9]{1,28}$/.test(s))return null;
 let v=BigInt(s);return v>=1n&&v<=max?v:null;
}
function renderStatus(){
 const {n,edges,names}=graph;
 $('hover').textContent=n===0?'The empty graph has one maximal independent set.':focus<0?'Select a vertex to change the set. Drag to rotate.':
   (focus<n?'Top · ':'Bottom · ')+names[focus%n]+' · '+(chosen[focus]?'selected':'outside')+' · '+fmt(bits(focus<n?graph.up[focus]:graph.down[focus-n]))+' neighbors';
}
function choose(t){
 rank=t;
 const {k,n,key,edges,unrank,ranking}=graph;
 ideal=unrank(t);
 must(ranking(ideal)===t,'Index mismatch');
 chosen=key.map(q=>!(q&ideal)).concat(key.map(q=>!!(q&ideal)));
 const adj=Array(2*n).fill(false);
 let inside=0;
 for(const [a,b] of edges){
   if(chosen[a])adj[b]=true;
   if(chosen[b])adj[a]=true;
   if(chosen[a]&&chosen[b])inside++;
 }
 const around=adj.filter((b,i)=>!chosen[i]&&b).length;
 must(inside===0&&around===n,'Selection is not maximal independent');
 $('inside').textContent=inside;$('outside').textContent=around+' / '+n;
 $('rank').value=String(t);$('badRank').textContent='';
 $('prev').disabled=t===1n;$('next').disabled=t===k;$('jump').disabled=k===1n;
 $('members').innerHTML='<span>Top <b>'+(n-bits(ideal))+'</b></span><span>Bottom <b>'+bits(ideal)+'</b></span><span>Total <b>'+n+'</b></span>';
 $('why').textContent=n?'No two selected vertices touch. Every outside vertex has a selected neighbor, so none can be added.':'There are no vertices to add. The empty set is maximal.';
 renderStatus();schedule();
}
function build(k){
 let a=construct(k);graph=a;focus=-1;point=-1;
 const {n,edges,total,w,c,d,r}=a;
 $('target').value=String(k);$('err').textContent='';
 $('counts').textContent=(2*n)+' vertices · '+fmt(edges.length)+' edges';
 $('total').textContent=fmt(total);$('total').className='big'+(fmt(total).length>17?' long':fmt(total).length>12?' medium':'');
 $('verify').textContent='An independent count of the order ideals matches the target exactly.';
 $('rankLabel').textContent='Set number from 1 to '+fmt(k);
 $('specific').innerHTML='<strong>The construction.</strong> '+(w?'The '+w+' × '+w+' binary square fixes the lowest '+r+' bits. Its '+fmt(c)+' ideals give the first term, and the correction supplies the rest.':'For this small target the square is empty. Doubling and adding one according to the binary digits gives the whole order.');
 $('digit').textContent=fmt(c)+' + '+fmt(d)+' × '+fmt(pow(r))+' = '+fmt(k);
 $('reset').disabled=n===0;
 choose((k+1n)/2n);
}
function flip(i){
 const n=graph.n;if(i<0||i>=2*n)return;
 const j=i%n;
 const I=has(ideal,j)?ideal&~graph.up[j]:ideal|graph.down[j];
 focus=i;point=i;
 choose(graph.ranking(I));must(ideal===I,'Closure mismatch');
}
$('targetForm').onsubmit=e=>{e.preventDefault();let v=readNumber('target',10n**18n);if(!v){$('err').textContent='Enter a whole number from 1 to 10¹⁸.';return}build(v)};
$('rankForm').onsubmit=e=>{e.preventDefault();let v=readNumber('rank',graph.k);if(!v){$('badRank').textContent='Choose a whole number from 1 to '+fmt(graph.k)+'.';return}choose(v)};
for(let b of document.querySelectorAll('[data-k]'))b.onclick=()=>build(BigInt(b.dataset.k));
$('prev').onclick=()=>{if(rank>1n)choose(rank-1n)};
$('next').onclick=()=>{if(rank<graph.k)choose(rank+1n)};
$('jump').onclick=()=>{const k=graph.k;if(k>1n)choose(1n+(rank-1n+(k*618033988749895n/1000000000000000n))%k)};
$('reset').onclick=()=>{angle=-.22;pitch=.46;focus=point=-1;renderStatus();schedule()};
function exportGraph(){
 const {k,n,names,down}=graph;
 return {target:String(k),set_number:String(rank),order:n,point_names:names,
   convention:'Two copies of each point. Indices start at 0. Each list gives the top neighbors of one bottom vertex.',
   left_neighbors:down.map(x=>names.map((s,i)=>i).filter(i=>has(x,i))),
   selected_top:names.map((s,i)=>i).filter(i=>chosen[i]),
   selected_bottom:names.map((s,i)=>i).filter(i=>chosen[n+i])}
}
$('share').onclick=()=>{
 const href=URL.createObjectURL(new Blob([JSON.stringify(exportGraph(),null,2)],{type:'application/json'}));
 const a=document.createElement('a');a.href=href;a.download='graph-'+graph.k+'-set-'+rank+'.json';a.click();setTimeout(()=>URL.revokeObjectURL(href),5000)
};
function schedule(){if(!frame)frame=requestAnimationFrame(()=>{frame=0;draw()})}
function draw(){
 const w=net.clientWidth,h=net.clientHeight,s=Math.min(2,devicePixelRatio||1);
 if(net.width!==Math.round(w*s)||net.height!==Math.round(h*s)){net.width=Math.round(w*s);net.height=Math.round(h*s)}
 g.setTransform(s,0,0,s,0,0);g.clearRect(0,0,w,h);
 const {n,edges,k}=graph;
 const cx=w/2,cy=h/2;
 function disk(x,y,r,f){g.beginPath();g.arc(x,y,r,0,2*Math.PI);g.fillStyle=f;g.fill()}
 if(!n){
    g.fillStyle='#91e9d6';g.textAlign='center';g.font='70px Georgia,serif';g.fillText('∅',cx,cy+12);
    loc=[];return
 }
 const dx=Math.min(w*.423,h*.654),dy=Math.min(dx*pitch*.71,(h*.5-43)/2),off=Math.min(h*.5-27-dy,h*.306),cy1=cy-off,cy2=cy+off;
 const b=n<=10?9:Math.max(2.3,Math.min(6.8,dx*1.25/n)),font=w<500?11:13;
 const glow=g.createRadialGradient(cx,cy,0,cx,cy,Math.max(dx,off)*1.25);
 glow.addColorStop(0,'#10241e');glow.addColorStop(1,'#03050400');g.fillStyle=glow;g.fillRect(0,0,w,h);
 for(let y of [cy1,cy2]){
   g.beginPath();g.ellipse(cx,y,dx,dy,0,0,2*Math.PI);g.strokeStyle='#2a4a40';g.lineWidth=1;
   g.setLineDash([3,6]);if(n>2)g.stroke();g.setLineDash([]);
 }
 loc=Array.from({length:2*n},(_,i)=>{
   const t=2*Math.PI*(i%n)/n+angle;
   const x=n===1?0:dx*Math.cos(t),z=n===1?0:Math.sin(t);
   return [cx+x,(i<n?cy1:cy2)+dy*z,z];
 });
 const layer=focus>=0,incident=new Set();
 for(let pass=0;pass<2;pass++){
   if(pass===1&&!layer)continue;
   for(const [u,v] of edges){
     const touched=u===focus||v===focus;
     if(Boolean(pass)!==touched)continue;
     const diag=u===v-n;
     if(touched){incident.add(u);incident.add(v)}
     const p=loc[u],q=loc[v];
     const selected=chosen[u]||chosen[v];
     g.globalAlpha=touched?.89:layer?.045:diag?.43:Math.min(.57,(selected?1.06:.65)*Math.max(.055,1.23/Math.sqrt(Math.max(n,2))));
     g.lineWidth=touched?1.7:diag?1.1:.83;
     g.strokeStyle=touched?'#ffc87a':diag?'#93c8be':selected?'#71e3ce':'#83a7bd';
     g.beginPath();g.moveTo(p[0],p[1]);g.lineTo(q[0],q[1]);g.stroke();
   }
 }
 g.globalAlpha=1;
 let order=loc.map((p,i)=>i).sort((a,c)=>loc[a][2]-loc[c][2]);
 for(const i of order){
    if(layer&&i===focus)continue;
    const [x,y,z]=loc[i],rad=b*(1+.135*z),bright=chosen[i];
    const c=bright?'#ffce89':'#96ebda';
    g.save();if(layer&&!incident.has(i))g.globalAlpha=.45;
    if(bright&&n<65){g.shadowBlur=12;g.shadowColor='#ffc37188'}
    disk(x,y,rad+1.5,'#030504');g.shadowBlur=0;disk(x,y,rad,c);
    if(!bright)disk(x,y,Math.max(1,rad-1.6),'#06130e');g.restore();
    if(n<=10&&w>375){
      g.fillStyle='#b7cbc3';g.textAlign='center';g.font='12px Consolas,monospace';
      g.fillText((i<n?'T':'B')+((i%n)+1),x,y+(i<n?-14:23))
    }
 }
 if(layer){
   let [x,y]=loc[focus];
   disk(x,y,b+5,'#fff5d4');disk(x,y,b+3,'#020605');disk(x,y,b,chosen[focus]?'#ffce89':'#96ebda');
   if(!chosen[focus])disk(x,y,b-1.25,'#06130e');
 }
 g.textAlign='left';g.fillStyle='#9cb5ac';g.font='bold '+font+'px Consolas,monospace';
 g.fillText('TOP',3,14);g.fillText('BOTTOM',3,h-6);
}
function closest(x,y){
 const bounds=net.getBoundingClientRect();let best=-1,d=graph.n<=10?21:15;
 for(const [i,p] of loc.entries()){
   let dist=Math.hypot(x-bounds.left-p[0],y-bounds.top-p[1]);if(dist<d){d=dist;best=i}
 }
 return best;
}
function inspect(j){if(focus===j)return;focus=j;renderStatus();schedule()}
net.onpointerdown=e=>{if(e.button!==0)return;net.setPointerCapture(e.pointerId);drag=[e.clientX,e.clientY,angle,pitch,closest(e.clientX,e.clientY),false]};
net.onpointermove=e=>{
 if(!drag){if(e.pointerType==='mouse')inspect(closest(e.clientX,e.clientY));return}
 const a=e.clientX-drag[0],b=e.clientY-drag[1];
 if(Math.hypot(a,b)>5)drag[5]=true;
 if(drag[5]){angle=drag[2]+a*.009;pitch=Math.max(.19,Math.min(.52,drag[3]+b*.002));inspect(-1);schedule()}
};
net.onpointerup=e=>{if(drag&&!drag[5]){if(drag[4]>=0)flip(drag[4]);else inspect(-1)}drag=null};
net.onpointercancel=net.onlostpointercapture=()=>drag=null;
net.onpointerleave=e=>{if(!drag&&e.pointerType==='mouse')inspect(-1)};
net.onkeydown=e=>{
 if(!graph.n)return;
 if(e.key==='ArrowLeft'||e.key==='ArrowRight'){e.preventDefault();angle+=e.key==='ArrowLeft'?-.1:.1;schedule()}
 if(e.key==='ArrowUp'||e.key==='ArrowDown'){e.preventDefault();point=point<0?0:(point+(e.key==='ArrowUp'?-1:1)+2*graph.n)%(2*graph.n);inspect(point)}
 if((e.key==='Enter'||e.key===' ')&&focus>=0){e.preventDefault();flip(focus)}
 if(e.key==='Escape'){point=-1;inspect(-1)}
};
net.onblur=()=>{point=-1;inspect(-1)};
new ResizeObserver(schedule).observe(net);
build(1000003n);
