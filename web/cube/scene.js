'use strict';
// CPU projection keeps the plot usable without WebGL. Repaint only on interaction.
function createPrimeScene(canvas, onPick, onMove, onHover) {
  const {count, cells, childZ} = PrimeGrid;
  const ctx = canvas.getContext('2d');
  const n = count * 2, colors = ['#ffb46c','#74f5ed','#c0ddff'];
  const sx = new Float32Array(n), sy = new Float32Array(n), depth = new Float32Array(n);
  const next = new Int32Array(n), buckets = new Int32Array(3 * 24);
  const active = new Uint16Array(n);
  const tau = Math.PI * 2, lerp = (a,b,t) => a + (b-a)*t;
  const clamp = (a,lo,hi) => Math.min(hi, Math.max(lo,a));
  const prefersLess = window.matchMedia('(prefers-reduced-motion: reduce)');
  const defaultYaw = Math.PI + .62, defaultTilt = .284;
  let w, h, dpr, a = defaultYaw, e = defaultTilt, zoom = 1;
  let selected = 148, layer = false, phase = 2, motion = 0;
  let used = 0, pending = 0, atlasKey = '', stamps;
  function invalidate() {
    if (!pending) pending = requestAnimationFrame(draw);
  }
  function resize() {
    w = canvas.clientWidth; h = canvas.clientHeight;
    dpr = Math.min(2.5, Math.max(1, window.devicePixelRatio || 1));
    canvas.width = Math.round(w*dpr); canvas.height = Math.round(h*dpr);
    invalidate();
  }
  // Cache the dots, including their faint halos, rather than painting 32,768 gradients.
  function dotAtlas(radius, history) {
    const key = [Math.round(radius*10),dpr,Math.round(history*6)].join('/');
    if (key === atlasKey) return;
    atlasKey = key;
    stamps = Array.from({length:buckets.length}, (_, i) => {
      const t = (i%24)/23, type = Math.floor(i/24);
      const r = Math.max(.72, radius*(.51+.66*t)*dpr);
      const size = Math.ceil(r*2.0)*2;
      const c = document.createElement('canvas');
      c.height = c.width = size;
      const g = c.getContext('2d'), mid = size/2;
      const rgb = type === 0 ? [255,153+42*t,76+47*t] : type === 1 ? [37+106*t,187+66*t,201+44*t] : [120+85*t,166+68*t,255];
      const value = rgb.map((v,j)=>Math.round(lerp(v,[159,198,245][j],history))).join(',');
      const gradient = g.createRadialGradient(mid,mid,0,mid,mid,2*r);
      gradient.addColorStop(0,'rgba('+value+',1)');
      gradient.addColorStop(.28,'rgba('+value+',.98)');
      gradient.addColorStop(.48,'rgba('+value+',.47)');
      gradient.addColorStop(.57,'rgba('+value+',.10)');
      gradient.addColorStop(1,'rgba('+value+',0)');
      g.fillStyle = gradient; g.fillRect(0,0,size,size);
      return {c, mid, alpha:.14+.86*t*t};
    });
  }
  function draw() {
    pending = 0;
    if (!w || !h) return;
    const compact = w < 650, phone = w <= 520;
    const split = Math.max(0,phase-1), open = Math.min(1,phase);
    const ca = Math.cos(a), sa = Math.sin(a), ce = Math.cos(e), se = Math.sin(e);
    const [selX,selY,selZ] = cells[selected];
    // In split view, separate the outcomes and show their original layers in order.
    // In cube view, their exact Gray cells are adjacent. History view merges them.
    function level(z, end) {
      const base = layer ? 0 : z-7.5;
      const low = ((childZ(z,end)&1)-.5);
      const initial = 1.26*base;
      const full = 2*base+low;
      return lerp(lerp(initial,full,open),.78*base + (end-.5)*(layer ? 19 : 27),split);
    }
    const az = layer ? selZ : 0, bz = layer ? selZ : 15;
    const zLo = Math.min(level(az,0),level(az,1)), zHi = Math.max(level(bz,0),level(bz,1));
    const top = phone ? 54 : 10, bottom = 8;
    const perspective = .0037;
    const span = 15.5*(Math.abs(sa)+Math.abs(ca));
    const height = Math.max(Math.abs(zLo),Math.abs(zHi));
    const fitX = span*1.035, fitY = (span*Math.abs(se)+height*ce)*1.06;
    const widthSpace = compact ? w-36 : w-150;
    const scale = zoom * Math.min(widthSpace/(2*fitX),(h-top-bottom)/(2*fitY));
    const ox = w*.5, oy = top+(h-top-bottom)*.5;
    const radius = clamp(scale*(layer ? .207 : .143),.87,3.3);
    function project(x,y,z) {
      const u = ca*x-sa*y, d = sa*x+ca*y, s = scale/(1-(ce*d+se*z)*perspective);
      return [ox+u*s,oy+(se*d-ce*z)*s];
    }
    ctx.setTransform(dpr,0,0,dpr,0,0);
    ctx.clearRect(0,0,w,h);
    // Very fine box edges keep the boundary readable even at a grazing angle.
    function box(lo,hi,tint) {
      ctx.beginPath();
      for(let i=0;i<8;i++) {
        const pos = k => project(k&1 ? 15.5:-15.5,k&2 ? 15.5:-15.5,k&4 ? hi:lo);
        for(const step of [1,2,4]) if (!(i&step)){
          ctx.moveTo(...pos(i)); ctx.lineTo(...pos(i+step));
        }
      }
      ctx.lineWidth=.75; ctx.strokeStyle=tint; ctx.globalAlpha=.34; ctx.stroke();
    }
    if (split>.57) {
      for (let j=0;j<2;j++) box(level(az,j),level(bz,j),colors[j]);
    } else box(zLo,zHi,colors[2]);
    buckets.fill(-1); used=0;
    const zVals = Array.from({length:32},(_,v)=>level(v%16,v>>4));
    const limit = open<.002 ? 1 : 2;
    const range = Math.max(1,span*ce+height*Math.abs(se));
    for (let m=0;m<count;m++) {
      const [x,y,z] = cells[m];
      if(layer && z!==selZ) continue;
      const u = ca*(x-15.5)-sa*(y-15.5), d = sa*(x-15.5)+ca*(y-15.5);
      const side = (x===(sa>=0?31:0) || y===(ca>=0?31:0) || z===(se>=0?15:0));
      for(let end=0;end<limit;end++) {
        const i = m + count*end, v = zVals[z+16*end];
        const forward = ce*d+se*v;
        const factor = scale/(1-forward*perspective);
        const px = ox+u*factor, py = oy+(se*d-ce*v)*factor;
        sx[i]=px; sy[i]=py; depth[i]=forward;
        if(px < -5 || px>w+5 || py < -5 || py>h+5) continue;
        active[used++] = i;
        // Shade exposed faces and near points. All interior points are drawn too.
        const t = clamp(.5+(forward-(end-.5)*split*(layer?19:27)*se)/(2*range),0,1);
        const shade = layer ? .35+.65*t : side ? .56+.44*t : .02+.69*t;
        const k = (limit===1 ? 48 : 24*end)+Math.round(23*shade);
        next[i]=buckets[k]; buckets[k]=i;
      }
    }
    dotAtlas(radius,1-open);
    ctx.setTransform(1,0,0,1,0,0);
    for (let j=0;j<24;j++) for(let k=j;k<72;k+=24) {
      if (buckets[k]===-1) continue;
      const {c,mid,alpha} = stamps[k];
      ctx.globalAlpha = alpha * (layer?1:.94);
      for(let i=buckets[k];i>=0;i=next[i])
        ctx.drawImage(c,Math.round(sx[i]*dpr)-mid,Math.round(sy[i]*dpr)-mid);
    }
    ctx.setTransform(dpr,0,0,dpr,0,0); ctx.globalAlpha=1;
    const p0 = [sx[selected],sy[selected]], p1 = [sx[selected+count],sy[selected+count]];
    function point([x,y],color,r) {
      ctx.shadowColor=color; ctx.shadowBlur=10*dpr;
      ctx.beginPath();ctx.arc(x,y,r,0,tau);
      ctx.fillStyle='#05111e';ctx.fill();ctx.shadowBlur=0;
      ctx.strokeStyle=color;ctx.lineWidth=1.6;ctx.stroke();
      ctx.fillStyle=color;ctx.beginPath();ctx.arc(x,y,r*.53,0,tau);ctx.fill();
      ctx.fillStyle='white';ctx.beginPath();ctx.arc(x,y,r*.235,0,tau);ctx.fill();
    }
    const near = ([x,y]) => x>=0&&x<=w&&y>=0&&y<=h;
    if (limit===1) point(p0,colors[2],8);
    else {
      // These overlay lines are a selection guide only. The endpoints are the data.
      const x = (p0[0]+p1[0])*.5, y = (p0[1]+p1[1])*.5;
      const length = Math.hypot(p0[0]-p1[0],p0[1]-p1[1]);
      const dir = x>=ox ? 1 : -1;
      const word = '#'+selected;
      ctx.font='600 12px "DM Sans",sans-serif';
      const tw = ctx.measureText(word).width+20;
      const maxX = w-tw/2-(phone?7:62),minX = tw/2+7;
      let tx = clamp(ox+dir*(span*scale+tw*.5+18),minX,maxX);
      if (Math.abs(tx-x)<tw*.5+23) tx = clamp(x-dir*(tw*.5+44),minX,maxX);
      const ty = clamp(y,phone?70:22,h-18);
      const showLabel = (near(p0)||near(p1)) && Math.abs(tx-x)>tw/2+16 && (split>.05 || length>20);
      if (showLabel) {
        const joint = tx+Math.sign(x-tx)*tw*.5;
        for (let b=0;b<2;b++) {
          const [ex,ey] = b?p1:p0;
          ctx.beginPath();ctx.moveTo(joint,ty);
          ctx.bezierCurveTo(lerp(joint,ex,.48),ty,lerp(joint,ex,.47),ey,ex,ey);
          ctx.strokeStyle='rgba(1,9,18,.68)';ctx.lineWidth=4;ctx.stroke();
          ctx.strokeStyle=colors[b];ctx.lineWidth=1.6;ctx.stroke();
        }
        ctx.fillStyle='#0a1e30';ctx.strokeStyle='#7390a8';ctx.lineWidth=1;
        ctx.beginPath();ctx.roundRect(tx-tw/2,ty-12,tw,24,6);ctx.fill();ctx.stroke();
        ctx.fillStyle='#f7fbff';ctx.textAlign='center';ctx.textBaseline='middle';
        ctx.fillText(word,tx,ty+.5);
      }
      const r = clamp(length*.44,3.3,7.1);
      point(p0,colors[0],r); point(p1,colors[1],r);
    }
  }
  function moveTo(dest, duration=610, done) {
    cancelAnimationFrame(motion);
    const start = phase, t0 = performance.now();
    if (prefersLess.matches || !duration || dest===start) {
      phase = dest; invalidate(); done?.(); return;
    }
    function tick(time) {
      const t = clamp((time-t0)/duration,0,1);
      phase = lerp(start,dest,t*t*(3-2*t));
      invalidate();
      if (t<1) motion=requestAnimationFrame(tick); else done?.();
    }
    motion=requestAnimationFrame(tick);
  }
  function reset() {a=defaultYaw;e=defaultTilt;zoom=1;invalidate()}
  function magnify(f) {zoom=clamp(zoom*f,.65,4);invalidate()}
  function orbit(dx,dy) {
    a += dx*.007; e=clamp(e+dy*.006,-1.50,1.50); invalidate();
  }
  function hit(x,y) {
    let best=-1,dist=12*12,front=-Infinity;
    for (let k=0;k<used;k++) {
      const i=active[k],dx=sx[i]-x,dy=sy[i]-y,d=dx*dx+dy*dy;
      if (d<dist || (Math.abs(d-dist)<.09 && depth[i]>front)) {dist=d;best=i;front=depth[i]}
    }
    return best;
  }
  const pointers = new Map();
  let dragged=false, downX=0,downY=0,pinch=0;
  function spacing() {
    const [p,q]=pointers.values();
    return Math.max(1,Math.hypot(q.x-p.x,q.y-p.y));
  }
  const locate = ev => {
    const bounds=canvas.getBoundingClientRect();
    return {x:ev.clientX-bounds.left,y:ev.clientY-bounds.top};
  };
  canvas.onpointerdown = ev => {
    if(ev.button!==0) return;
    canvas.setPointerCapture(ev.pointerId);
    const p=locate(ev);pointers.set(ev.pointerId,p);
    if(pointers.size===1){dragged=false;downX=p.x;downY=p.y}
    else {dragged=true;pinch=spacing()}
    onHover(-1);
  };
  canvas.onpointermove = ev => {
    const p=locate(ev), last=pointers.get(ev.pointerId);
    if (!last) {
      if(!pointers.size&&ev.pointerType!=='touch') onHover(hit(p.x,p.y),p);
      return;
    }
    pointers.set(ev.pointerId,p);
    if (pointers.size>1) {const d=spacing();magnify(d/pinch);pinch=d;return}
    if (Math.hypot(p.x-downX,p.y-downY)>4) dragged=true;
    if (dragged) orbit(p.x-last.x,p.y-last.y);
  };
  canvas.onpointerup = ev => {
    const p=locate(ev);
    if(pointers.has(ev.pointerId)&&!dragged) {
      const i=hit(p.x,p.y);
      if(i>=0) onPick(i%count);
    }
    pointers.delete(ev.pointerId);
  };
  canvas.onpointercancel = canvas.onlostpointercapture = ev => {pointers.delete(ev.pointerId)};
  canvas.onpointerleave = () => onHover(-1);
  canvas.addEventListener('wheel',ev=>{
    if(ev.ctrlKey||ev.metaKey) return;
    ev.preventDefault();onHover(-1);
    magnify(Math.exp(-clamp(ev.deltaY,-100,100)*.00185));
  },{passive:false});
  canvas.onkeydown = ev => {
    const k=ev.key.toLowerCase();
    if(ev.altKey||ev.metaKey||ev.ctrlKey)return;
    if(k==='arrowleft'||k==='arrowright') orbit(k==='arrowleft'?-12:12,0);
    else if(k==='arrowup'||k==='arrowdown') orbit(0,k==='arrowup'?-12:12);
    else if(k==='home')reset();
    else if(k==='+'||k==='=')magnify(1.2);
    else if(k==='-'||k==='_')magnify(1/1.2);
    else if(['x','y','z'].includes(k))onMove('xyz'.indexOf(k),ev.shiftKey?-1:1);
    else return;
    ev.preventDefault();
  };
  new ResizeObserver(resize).observe(canvas);
  resize();
  return {reset,magnify,moveTo,select(m,isolated){selected=m;layer=isolated;invalidate()}};
}
