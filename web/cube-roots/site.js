'use strict';
(() => {
 const get = id => document.getElementById(id);
 const set = (id,v) => {get(id).textContent = v};
 const select = get('case');
 const wheel = get('wheel');
 const fmt = x=>x.toLocaleString('en-US').replace('-', '−');
 const mod = (n,q)=>((n%q)+q)%q;
 const intText = i=>String(i).replace('-', '−');
 const formula = (n,s)=>'T³ '+(n<0?'+ ':'− ')+Math.abs(3*n)+'T'+(s?' − '+s:'');
 const name = ([d,s,h])=>{
   const odd=s%2===1, a=odd?s:s/2, b=odd?h:h/2;
   const v=(a?a+' + ':'')+(b===1?'':b)+'√'+d;
   return odd?'('+v+') / 2':v;
 };
 const svg = (tag,attr,parent,text)=>{
   const x=document.createElementNS('http://www.w3.org/2000/svg',tag);
   for (const [k,v] of Object.entries(attr)) x.setAttribute(k,String(v));
   if(text!==undefined) x.textContent=String(text);
   parent.appendChild(x);return x;
 };
 const xy=(t,r)=>[Math.sin(t*Math.PI*2/27)*r,-Math.cos(t*Math.PI*2/27)*r].map(x=>+x.toFixed(2));
 const pt=(t,r)=>xy(t,r).join(',');
 const node=(el,t,r,size,fill,stroke='none',width=0)=>{
   const [cx,cy]=xy(t,r);return svg('circle',{cx,cy,r:size,fill,stroke,'stroke-width':width},el);
 };
 function draw(row,values,roots){
   const [d,s,h,n]=row;
   wheel.replaceChildren();wheel.classList.remove('tracing');
   wheel.setAttribute('role','group');
   wheel.setAttribute('aria-label','Residues of '+formula(n,s)+' modulo 27. Select an input to trace its path.');
   const defs=svg('defs',{},wheel);
   const gl=svg('radialGradient',{id:'aura'},defs);
   svg('stop',{offset:'0%','stop-color':'#15666b','stop-opacity':'.17'},gl);
   svg('stop',{offset:'84%','stop-color':'#165460','stop-opacity':'.075'},gl);
   svg('stop',{offset:'100%','stop-color':'#165460','stop-opacity':0},gl);
   svg('circle',{r:251,fill:'url(#aura)'},wheel);
   const guide=svg('g',{fill:'none',stroke:'#3d6778','stroke-width':.7,'pointer-events':'none'},wheel);
   for (const [r,o,dash] of [[70,.34,'2 6'],[109,.34,'2 5'],[145,.7,'none'],[163,.42,'1 4'],[191,.32,'1 5'],[216,.88,'none'],[226,.75,'none'],[259,.36,'1 5']]){
     svg('circle',{r,opacity:o,'stroke-dasharray':dash},guide);
   }
   for(let t=0;t<27;t++){
     svg('path',{d:'M'+pt(t,145)+' L'+pt(t,216),opacity:.24,'stroke-dasharray':'1 4'},guide);
     node(guide,t,145,1.4,'#557182');
     for(let i=0;i<8;i++){
       const p=t+i/8;
       svg('path',{d:'M'+pt(p,226)+' L'+pt(p,i===0?234:i===4?231:229),stroke:i===0?'#9ebaca':'#547483',opacity:i===0?.9:.69},guide);
     }
   }
   const lines=svg('g',{fill:'none','stroke-linecap':'round'},wheel);
   const colors=['#56dbd0','#70b6f1','#cc9dfb'];
   const linesAt=[],spotAt=[];
   const col=t=>values[t]===0?'#ffca7e':colors[t%3];
   const sequence=Array.from({length:27},(_,t)=>t).sort((a,b)=>(Number(values[a]===0)-Number(values[b]===0)));
   // The endpoints encode exactly T and g(T) mod 27. Curvature just separates paths.
   for(const t of sequence){
     const z=values[t], isRoot=z===0;
     const g=svg('g',{class:'case-line',stroke:col(t),opacity:isRoot?.97:.88},lines);
     const sign=t%3===1?-1:1;
     linesAt[t]=g;
     for(let k=-6;k<=6;k++){
       const a=t+sign*(5.5+.121*k),b=z-sign*(5.9-.127*k);
       const path='M'+pt(t,216)+' C'+pt(a,144+3*k)+' '+pt(b,162-2*k)+' '+pt(z,145);
       const thickness=k===0?1.15:.62,opacity=k===0?.99:(.46-.035*Math.abs(k));
       svg('path',{d:path,'stroke-width':thickness,opacity},g);
     }
   }
   for(const z of new Set(values)){
     const color=z===0?'#ffcc87':'#acecf2';
     node(wheel,z,145,11,color).setAttribute('opacity','.11');
     node(wheel,z,145,5.15,'#0d2731',color,1.15);
     node(wheel,z,145,2.5,color);
   }
   const label='g(T) = '+formula(n,s);
   const key=roots.length?'Gold paths end at zero':'No path ends at zero';
   function trace(t){
     const on=t!==null;
     wheel.classList.toggle('tracing',on);
     for(let i=0;i<27;i++){
       linesAt[i].classList.toggle('active',t===i);
       spotAt[i].classList.toggle('isOn',t===i);
     }
     set('live-formula',on?'g('+t+') ≡ '+values[t]+'  (mod 27)':label);
     set('wheel-key',on?(values[t]===0?'Root at T = '+t:'Input '+t+'  ·  output '+values[t]):key);
   }
   for(let t=0;t<27;t++){
     const spot=svg('g',{class:'spot'+(values[t]===0?' hot':''),role:'button',tabindex:t===0?0:-1,'aria-label':'T = '+t+', output '+values[t]+' modulo 27'},wheel);
     const [x,y]=xy(t,246);
     svg('text',{x,y,'text-anchor':'middle','dominant-baseline':'central'},spot,t);
     node(spot,t,216,8,col(t)).setAttribute('opacity','.13');
     node(spot,t,216,3.45,col(t),'#000000',1);
     node(spot,t,234,23,'transparent').setAttribute('class','hit');
     spotAt[t]=spot;
     spot.addEventListener('pointerenter',()=>trace(t));
     spot.addEventListener('pointerleave',e=>{if(e.pointerType!=='touch')trace(null)});
     spot.addEventListener('click',()=>trace(t));
     spot.addEventListener('focus',()=>trace(t));
     spot.addEventListener('blur',()=>trace(null));
     spot.addEventListener('keydown',ev=>{
       if(ev.key==='Enter'||ev.key===' '){ev.preventDefault();trace(t);return}
       if(ev.key==='Escape'){ev.preventDefault();trace(null);return}
       if(!['ArrowLeft','ArrowRight','ArrowDown','ArrowUp'].includes(ev.key))return;
       ev.preventDefault();
       const q=mod(t+(['ArrowLeft','ArrowUp'].includes(ev.key)?-1:1),27);
       spot.setAttribute('tabindex',-1);spotAt[q].setAttribute('tabindex',0);spotAt[q].focus();
     });
   }
   wheel.onpointerleave=()=>trace(null);
   wheel.onclick=ev=>{if(!ev.target.closest('.spot'))trace(null)};
   trace(null);
 }
 const filter=get('filter');
 const order=samples.map((_,i)=>i).sort((a,b)=>{
   for(let j=0;j<3;j++){const r=samples[a][j]-samples[b][j];if(r!==0)return r}return 0
 });
 for(const d of new Set(order.map(i=>samples[i][0]))){
   filter.add(new Option('d = '+d,String(d)));
 }
 function initCases(){
   const f=filter.value;
   const keys=f==='featured'?[0,1,2,3,4,5]:order.filter(i=>{
     const [d,s,h,n]=samples[i];
     return f==='all'||(f==='exception'?n%3===0&&n%9!==0&&s%9===0&&s%27!==0:d===Number(f));
   });
   select.replaceChildren();
   let group=select,oldD;
   for(const i of keys){
     const row=samples[i],d=row[0];
     if((f==='all'||f==='exception')&&d!==oldD){
       group=document.createElement('optgroup');
       group.label='d = '+d;select.append(group);
     }
     group.append(new Option(name(row),String(i)));oldD=d;
   }
   set('case-caption', f==='featured'?'Six featured examples from 1,143 noncubes.':f==='exception'?'47 cases beyond the original norm restriction where the table and cubic disagree.':fmt(keys.length)+(keys.length===1?' noncube':' noncubes')+(f==='all'?' across all sampled fields.':' for d = '+f+'.'));
   select.selectedIndex=0;render(keys[0]);
 }
 const notes=[
   'The first two examples have the same norm and the same trace modulo 9. Changing the trace modulo 27 changes the answer.',
   'Compared with the next example, the trace is the same modulo 27 and the norm root is the same modulo 3. The norm root modulo 9 separates them.',
   'The previous example has the same trace modulo 27. Changing n from −8 to −2 changes the answer.',
   'Conjecture 7.4 assumes a norm prime to 3. Here the norm is −27. Extending the published table would predict inclusion incorrectly.',
   'The factor 3 in c combines with a second 3 from the failed congruence. The first successful index is 9.',
   'The congruence has a solution. The odd part of c is 5, so every multiple of 5 works.'
 ];
 function render(index){
   const row=samples[index];
   const [d,s,h,n,c,cp,hit,power,m,checked,yes]=row;
   const v=Array.from({length:27},(_,t)=>mod(t**3-3*n*t-s,27));
   const roots=v.flatMap((z,i)=>z?[]:[i]);
   const predicted=(c%2?c:c/2)*(roots.length?1:3);
   if(predicted!==m||Number(roots.length>0)!==hit||s*s-d*h*h!==4*n**3)throw Error('Invalid arithmetic record');
   set('trace',fmt(s));set('norm',fmt(n**3));set('product',fmt(c));
   set('expr','g(T) = '+formula(n,s));
   set('outcome','Least index  '+m);
   set('roots',roots.length?'Roots modulo 27 are '+roots.join(', ')+'.':'There is no root modulo 27.');
   const exceptional=n%3===0&&n%9!==0&&s%9===0&&s%27!==0;
   set('case-note',((index>2||filter.value==='featured')&&notes[index])||(
      exceptional?'This is one of the 47 disagreements outside the original norm restriction. The published table would accept it, but the cubic has no root modulo 27.':
      'The signed cube root of the norm is '+intText(n)+'. '+(n%3?'This example satisfies the norm restriction in Conjecture 7.4.':'The norm is divisible by 3. This tests the broader criterion.')+
      (cp===c?'':' Here the discriminant calculation uses the odd part of c.')));
   const levels=get('levels');levels.replaceChildren();
   let count=0;
   for(let e=1;e<=9;e++){
     const bit=1<<(e-1),inside=e%m===0,observed=Boolean(checked&bit);
     if(observed)count++;
     if(observed&&inside!==Boolean(yes&bit))throw Error('Mismatch with field data');
     const node=document.createElement('span');
     node.className=(inside?'inside':'outside')+(observed?'':' pending');
     node.textContent=e;
     const description='Index '+e+' · '+(inside?'included':'excluded')+' · '+(observed?'directly checked':'prediction only');
     node.setAttribute('aria-label',description);node.title=description;levels.append(node);
   }
   set('level-summary',(m===1?'Every positive index works.':'Exactly the multiples of '+m+' work.')+' '+(count===9?'All nine displayed indices were checked.':count+' of these nine indices were checked directly.'));
   set('d-norm',({0:'1',6:'3⁶',8:'3⁸',18:'3¹⁸'})[power]);
   draw(row,v,roots);
 }
 filter.value='featured';initCases();
 filter.addEventListener('change',initCases);
 select.addEventListener('change',()=>render(Number(select.value)));
 get('next').addEventListener('click',()=>{select.selectedIndex=(select.selectedIndex+1)%select.options.length;render(Number(select.value))});
})();
