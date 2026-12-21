'use strict';
(() => {
  const $ = id => document.getElementById(id);
  const {scene, plane, start} = window.cubeView;
  const svg = $('cube');
  const buttons = Array.from(document.querySelectorAll('.choice button'));
  const dimensions = Array.from(document.querySelectorAll('.ks button'));
  let [yaw, pitch] = start, which=2, drag=null, frame=0;
  const repaint = () => {
    if(frame) return;
    frame = requestAnimationFrame(() => {
      frame=0;
      svg.innerHTML=scene(which,yaw,pitch);
    });
  };
  function select(i) {
    which=i;
    const {hits,formula}=plane(i);
    const label=hits.length+(hits.length===1?' vertex':' vertices');
    buttons.forEach((el,j)=>el.setAttribute('aria-pressed',i===j));
    $('hits').textContent=label;
    $('coords').textContent=hits.map(p=>'('+p.join(', ')+')').join(' · ');
    svg.setAttribute('aria-label',formula+' contains '+label+' of the cube.');
    repaint();
  }
  buttons.forEach((b,i)=>b.addEventListener('click',()=>select(i)));
  function rotate(h,v) {
    yaw+=h; pitch=Math.max(-1.51,Math.min(1.51,pitch+v));repaint();
  }
  function reset(){[yaw,pitch]=start;repaint();}
  $('reset').addEventListener('click',reset);
  svg.addEventListener('pointerdown',e=>{
    if(!e.isPrimary || e.button!==0) return;
    drag={id:e.pointerId,x:e.clientX,y:e.clientY};
    svg.setPointerCapture(e.pointerId);
  });
  svg.addEventListener('pointermove',e=>{
    if(!drag || drag.id!==e.pointerId) return;
    const speed=4/svg.getBoundingClientRect().width;
    rotate((e.clientX-drag.x)*speed,(e.clientY-drag.y)*speed);
    drag.x=e.clientX;drag.y=e.clientY;
  });
  for(const event of ['lostpointercapture','pointercancel','pointerup'])
    svg.addEventListener(event,e=>{if(drag && e.pointerId===drag.id) drag=null;});
  svg.addEventListener('keydown',e=>{
    const change={ArrowRight:[.14,0],ArrowLeft:[-.14,0],ArrowUp:[0,-.14],ArrowDown:[0,.14]}[e.key];
    if(change || e.key==='Home'){e.preventDefault();change?rotate(...change):reset();}
  });
  function show(k){
    const half=2**(k-1);
    const possible=new Set(Array.from({length:k},(_,i)=>half+2**i));
    possible.add(35*2**(k-6));
    const counts=[...possible].sort((a,b)=>a-b);
    dimensions.forEach(b=>b.setAttribute('aria-pressed',Number(b.textContent)===k));
    $('available').textContent=counts.length+' of '+half+' counts are possible from '+(half+1)+' to '+(2*half)+'.';
    $('numbers').dataset.size=k;
    $('numbers').replaceChildren(...Array.from({length:half},(_,i)=>{
      const n=half+i+1, yes=possible.has(n), cell=document.createElement('span');
      if(yes) cell.className='possible';
      cell.title=n+' · '+(yes?'possible':'impossible');
      return cell;
    }));
    $('lowest').textContent=half+1;
    $('highest').textContent=half*2;
    $('list').textContent='Possible counts are '+counts.slice(0,-1).join(', ')+' and '+counts.at(-1)+'.';
  }
  dimensions.forEach(b=>b.addEventListener('click',()=>show(Number(b.textContent))));
  select(2);show(7);
})();
