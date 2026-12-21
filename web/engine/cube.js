'use strict';
// Offset bits cycle through x, y and z. Binary-reflected Gray decoding matches the 14-bit Atlas.
const OFFSETS=[4,12,22,28,34,42,48,60,64,70,72,78,82,88];
const CUBE_COLORS=['','','#a89cff','#f8ba65','#52ecd4'];
function grayPoint(m){
  const g=[0,0,0];
  for(let i=0;i<14;i++)g[i%3]=2*g[i%3]+((m>>i)&1);
  return g.map(t=>{let v=0;for(;t;t>>>=1)v^=t;return v});
}
function census(data){
  const hex=Uint8Array.from(Array.from(data.mask).reverse(),x=>parseInt(x,16));
  const has=m=> (hex[m>>>2]>>>(m&3))&1;
  const count=[0,0,0,0,0],ends=new Uint8Array(16384),words=new Uint8Array(16384);
  let total=0;
  for(let m=0;m<16384;m++){
    for(let a=0;a<2;a++)for(let b=0;b<2;b++){
      if(has(m|(a<<14)|(b<<15))){ends[m]++;words[m]|=1<<(2*a+b)}
    }
    count[ends[m]]++;total+=ends[m];
  }
  if(count[0]+count[1])throw new Error('Incomplete window index');
  return {count,ends,words,total,step:data.n};
}
const CUBE_POINTS=Array.from({length:16384},(_,i)=>{
  const [x,y,z]=grayPoint(i);return {x:x-15.5,y:y-15.5,z:z-7.5,i};
});
class WindowCube {
  constructor(canvas,onPick){
    this.cv=canvas; this.ctx=canvas.getContext('2d'); this.onPick=onPick;
    this.px=new Float32Array(16384); this.py=new Float32Array(16384);
    this.queue=0; this.pick=-1; this.filter=0; this.zoom=1; this.yaw=.685;this.tilt=.431;
    this.ro=new ResizeObserver(()=>this.request());this.ro.observe(canvas);
    canvas.onpointerdown=e=>{
      if(e.button!==0)return;
      canvas.setPointerCapture(e.pointerId);
      this.drag={x:e.clientX,y:e.clientY,a:this.yaw,t:this.tilt,ptr:e.pointerId};
    };
    canvas.onpointermove=e=>{
      const p=this.drag;if(!p||e.pointerId!==p.ptr)return;
      this.yaw=p.a+(e.clientX-p.x)/110;
      this.tilt=Math.max(-1.55,Math.min(1.55,p.t+(e.clientY-p.y)/130));this.request();
    };
    canvas.onpointerup=e=>{
      const p=this.drag;if(!p||e.pointerId!==p.ptr)return;
      this.drag=null;
      if(Math.hypot(e.clientX-p.x,e.clientY-p.y)>4||!this.data)return;
      const rect=canvas.getBoundingClientRect(),x=e.clientX-rect.left,y=e.clientY-rect.top;
      let best=-1,dist=9**2;
      for(let i=0;i<16384;i++) {
        if(this.filter&&this.data.ends[i]!==this.filter)continue;
        let q=(this.px[i]-x)**2+(this.py[i]-y)**2;
        if(q<dist){best=i;dist=q}
      }
      if(best!==-1)this.onPick(best);
    };
    canvas.onpointercancel=()=>{this.drag=null};
    canvas.onkeydown=e=>{
      switch(e.key){
        case 'ArrowLeft':this.yaw-=.07;break;case 'ArrowRight':this.yaw+=.07;break;
        case 'ArrowUp':this.tilt=Math.max(-1.55,this.tilt-.07);break;
        case 'ArrowDown':this.tilt=Math.min(1.55,this.tilt+.07);break;
        case '+':case '=':this.scale(1.15);break;case '-':this.scale(1/1.15);break;
        case 'Home':this.reset();break;case 'Enter':this.onPick(this.pick<0?2048:this.pick);break;default:return;
      }
      e.preventDefault();this.request();
    };
    this.request();
  }
  reset(){this.yaw=.685;this.tilt=.431;this.zoom=1;this.request()}
  scale(f){this.zoom=Math.max(.65,Math.min(4.4,this.zoom*f));this.request()}
  set(data,pick=-1,filter=0){this.data=data; this.pick=pick; this.filter=filter; this.request()}
  request(){if(!this.queue)this.queue=requestAnimationFrame(()=>{this.queue=0;this.draw()})}
  destroy(){this.ro.disconnect();cancelAnimationFrame(this.queue)}
  draw(){
    const c=this.cv,g=this.ctx,data=this.data;
    if(!c.isConnected||!data)return;
    const w=c.clientWidth,h=c.clientHeight,d=Math.max(1.55,Math.min(2.2,window.devicePixelRatio));
    if(!w||!h)return;
    c.width=Math.round(w*d);c.height=Math.round(h*d);
    g.setTransform(d,0,0,d,0,0);
    const a=Math.cos(this.yaw),b=Math.sin(this.yaw),t=Math.sin(this.tilt),u=Math.cos(this.tilt);
    const scale=Math.min((w-44)/46,(h-26)/34.5)*this.zoom;
    const x0=w/2,y0=h/2-.5;
    const project=(x,y,z)=>{
      const q=x*b+y*a,v=q*u+z*t,mag=scale*175/(175-v);
      return [x0+(a*x-b*y)*mag,y0+(q*t-z*u)*mag,v];
    };
    // Dashed back edges and ticks give a frame of reference, independent of the data.
    function edges(front){
      g.lineWidth=.75;g.setLineDash(front?[]:[2,5]);
      for(let k=0;k<3;k++)for(const i of [-1,1])for(const j of [-1,1]){
        const p=[16,16,8];p[(k+1)%3]*=i;p[(k+2)%3]*=j;
        const v=project(...p);p[k]*=-1;const r=project(...p);
        if((v[2]+r[2]>0)!==front)continue;
        g.strokeStyle=front?'rgba(197,236,230,.42)':'rgba(179,222,224,.26)';
        g.beginPath();g.moveTo(v[0],v[1]);g.lineTo(r[0],r[1]);g.stroke();
        if(front){
          g.fillStyle='rgba(211,255,247,.68)';
          for(const f of [v,r])g.fillRect(f[0]-1,f[1]-1,2,2);
        }
      }
      g.setLineDash([]);
    }
    edges(false);
    let boxes=Array.from({length:18},()=>[[],[],[],[],[]]);
    for(const {x,y,z,i} of CUBE_POINTS){
      const [xx,yy,v]=project(x,y,z);
      this.px[i]=xx;this.py[i]=yy;
      const count=data.ends[i];
      if(!this.filter||this.filter===count)boxes[Math.max(0,Math.min(17,Math.floor((v+25)/2.78)))][count].push(i);
    }
    const rad=Math.min(2,Math.max(.51,scale*.086));
    g.globalCompositeOperation='lighter';
    for(let n=0;n<18;n++)for(let m=2;m<=4;m++){
      const r=rad*(.65+.036*n)*(m===2?.87:m===3?1.01:1.15);
      g.fillStyle=CUBE_COLORS[m];
      g.globalAlpha=(.32+.035*n)*(this.filter?1:m===2?.57:m===3?.85:1);
      for(let j of boxes[n][m])g.fillRect(this.px[j]-r,this.py[j]-r,r*2,r*2);
    }
    g.globalAlpha=1;g.globalCompositeOperation='source-over';edges(true);
    if(this.pick>=0){
      const x=this.px[this.pick],y=this.py[this.pick];
      g.strokeStyle='#0b1010';g.lineWidth=5;g.beginPath();g.arc(x,y,8,0,Math.PI*2);g.stroke();
      g.strokeStyle='#fff';g.lineWidth=1.8;g.stroke();
      g.fillStyle='#fff';g.beginPath();g.arc(x,y,3,0,Math.PI*2);g.fill();
    }
  }
}
