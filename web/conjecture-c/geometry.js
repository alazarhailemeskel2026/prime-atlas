/* Orthographic projection of the real cube and four planes through the origin. */
(function () {
  'use strict';
  const examples = [
    [2, 2, 'z = 2x + 2y'], [2, 1, 'z = 2x + y'], [1, 1, 'z = x + y'], [1, 0, 'z = x']
  ];
  const vertices = Array.from({length:8}, (_,i)=>[i>>2, (i>>1)&1, i&1]);
  const scale = (v,c)=>v.map(x=>x*c);
  const add = (v,w)=>v.map((x,i)=>x+w[i]);
  const dot = (v,w)=>v.reduce((t,x,i)=>t+x*w[i],0);
  const unit = v=>scale(v,1/Math.hypot(...v));
  const fmt = v=>Number(v.toFixed(2));
  const start = [0.64,-0.31];
  function plane(which) {
    const [a,b,formula]=examples[which];
    const hits=vertices.filter(([x,y,z])=>a*x+b*y===z);
    const n = unit([-a,-b,1]), u=unit([b,-a,0]), v=unit([a,b,a*a+b*b]);
    const center=[.5,.5,.5], source=add(center,scale(n,-dot(center,n)));
    function point(x,y){return add(add(source,scale(u,x)),scale(v,y));}
    return {formula,hits,n,u,v,point};
  }
  function scene(which,yaw,pitch,small=false) {
    const {hits,n,point,formula}=plane(which);
    const ca=Math.cos(yaw),sa=Math.sin(yaw),sb=Math.sin(pitch),cb=Math.cos(pitch);
    const view=[-sa*cb,-ca*cb,sb], right=[ca,-sa,0], down=[-sa*sb,-ca*sb,-cb];
    const base = v=>{
      const x=dot(v,right), y=dot(v,down), roll=-.105;
      return [x*Math.cos(roll)-y*Math.sin(roll),x*Math.sin(roll)+y*Math.cos(roll),dot(v,view)];
    };
    const a=1.09,b=.936;
    const rect=[point(-a,-b),point(a,-b),point(a,b),point(-a,b)];
    const all=[...vertices,...rect].map(base);
    const bounds = i=>[Math.min(...all.map(v=>v[i])),Math.max(...all.map(v=>v[i]))];
    const [x0,x1]=bounds(0),[y0,y1]=bounds(1);
    const s=Math.min((small?532:470)/(x1-x0),(small?398:357)/(y1-y0));
    const [xc,yc]=[280,214];
    function project(v) {
      const [x,y,t]=base(v);
      return [fmt(xc+(x-(x0+x1)/2)*s),fmt(yc+(y-(y0+y1)/2)*s),t];
    }
    const pair=v=>project(v).slice(0,2).join(',');
    const line=(p,q)=>'M'+pair(p)+'L'+pair(q);
    const closed=ar=>'M'+ar.map(pair).join('L')+'Z';
    const core=project([.5,.5,.5]);
    const rim1=[],rim2=[],pre=[],post=[],labels=[];
    let grid='',bold='',inner='',glint='';
    const facing=dot(n,view);
    for(let i=-12;i<=12;i++){
      const c=i/12, path=line(point(a*c,-b),point(a*c,b))+line(point(-a,b*c),point(a,b*c));
      if(i%4) grid+=path; else bold+=path;
      for(let j=-12;j<=12;j++) {
        const [x,y]=project(point(a*c,b*j/12));
        if((i+j)%2===0) glint+='M'+x+' '+y+'h.01';
      }
    }
    const lit=hits.slice().sort((p,q)=>Math.atan2(project(p)[1]-yc,project(p)[0]-xc)-Math.atan2(project(q)[1]-yc,project(q)[0]-xc));
    if(hits.length>2) inner='<path d="'+closed(lit)+'" fill="#5ef1d4" fill-opacity=".10" stroke="#98ffec" stroke-width="1.75"/>';
    if(hits.length===2) inner='<path d="'+line(...hits)+'" stroke="#98ffec" stroke-width="2"/>';
    const light=['#c3e0e3','#6b8189'];
    for(let i=0;i<8;i++)for(let j of [1,2,4]){
      if(i&j)continue;
      const p=vertices[i], q=vertices[i|j];
      const hidden=p.every((x,k)=>x!==q[k]||view[k]*(x-.5)<0);
      const behind=(dot(n,p)+dot(n,q))*facing<0;
      const path='<path d="'+line(p,q)+'" stroke="'+light[+hidden]+'" stroke-width="'+(hidden?1.4:1.85)+'" '+(hidden?'stroke-dasharray="5 6" ':'')+'opacity="'+(hidden?.72:behind?.81:.96)+'"/>';
      (behind?rim1:rim2).push(path);
    }
    const points=vertices.slice().sort((p,q)=>dot(p,view)-dot(q,view));
    const centers=vertices.map(project),occupied=[];
    for(let p of points) {
      const [x,y]=project(p), on=hits.includes(p);
      let marker='<g transform="translate('+x+' '+y+')">';
      if(on)marker+='<circle r="32" fill="url(#spark)"/><circle r="11" fill="none" stroke="#ffca7b" stroke-opacity=".78" stroke-width="1.1"/><circle r="6.4" fill="url(#pearl)" stroke="#ffe3a5" stroke-width="1.2"/>';
      else marker+='<circle r="5" fill="#0e181b" stroke="#aac4cd" stroke-width="1.6"/><circle r="2" fill="#e4f5fa"/>';
      marker+='</g>';
      (on||dot(n,p)*facing>=0?post:pre).push(marker);
      if(!small && on){
        const dx=x>core[0]?1:-1,dy=y>core[1]?1:-1;
        const options=[[49*dx,17*dy],[0,30*dy],[51*dx,0],[49*dx,-17*dy],[0,-30*dy],[-49*dx,17*dy],[-51*dx,0],[-49*dx,-17*dy]];
        if(Math.abs(x-core[0])<50) options.unshift([0,30*dy]);
        const room=options.map(([a,b])=>[x+a,y+b]).find(([px,py])=>
          px>38&&px<522&&py>14&&py<414&&
          centers.every(([vx,vy])=>Math.abs(px-vx)>44||Math.abs(py-vy)>23)&&
          occupied.every(([vx,vy])=>Math.abs(px-vx)>75||Math.abs(py-vy)>27));
        if(!room)continue;
        occupied.push(room);
        labels.push('<g transform="translate('+fmt(room[0])+' '+fmt(room[1])+')"><rect x="-36" y="-12" width="72" height="24" rx="5" fill="#070b0b" fill-opacity=".94"/><text x="0" y="5.5" fill="#ffe1ab" font-size="16" text-anchor="middle" font-family="DM Sans, sans-serif">('+p.join(', ')+')</text></g>');
      }
    }
    return '<title>'+formula+' contains '+hits.length+(hits.length===1?' vertex':' vertices')+'</title>'+
    '<defs><linearGradient id="tint" x2=".85" y2="1"><stop stop-color="#2bb59d" stop-opacity=".33"/><stop offset=".54" stop-color="#32877f" stop-opacity=".22"/><stop offset="1" stop-color="#3edec8" stop-opacity=".38"/></linearGradient>'+
    '<radialGradient id="spark"><stop stop-color="#ffca72" stop-opacity=".75"/><stop offset=".4" stop-color="#fcaf50" stop-opacity=".21"/><stop offset="1" stop-color="#fcac4d" stop-opacity="0"/></radialGradient>'+
    '<radialGradient id="pearl" cx=".4" cy=".25" r=".84"><stop stop-color="#fffde4"/><stop offset=".6" stop-color="#ffd285"/><stop offset="1" stop-color="#e29643"/></radialGradient>'+
    '<radialGradient id="air"><stop stop-color="#296658" stop-opacity=".22"/><stop offset="1" stop-color="#2a695d" stop-opacity="0"/></radialGradient></defs>'+
    '<ellipse cx="280" cy="214" rx="280" ry="214" fill="url(#air)"/>'+
    rim1.join('')+pre.join('')+
    '<path d="'+closed(rect)+'" fill="url(#tint)" stroke="#6ee1cb" stroke-width="1.5" stroke-opacity=".9"/>'+
    '<path d="'+grid+'" stroke-width=".85" stroke="#6aebcb" stroke-opacity=".28" fill="none"/>'+
    '<path d="'+bold+'" stroke-width="1.1" stroke="#87ecd4" stroke-opacity=".48" fill="none"/>'+
    '<path d="'+glint+'" fill="none" stroke="#b9ffeb" stroke-opacity=".6" stroke-width="2" stroke-linecap="round"/>'+inner+rim2.join('')+post.join('')+labels.join('');
  }
  if(typeof module!=='undefined' && module.exports) module.exports={scene,plane,start,examples};
  else window.cubeView={scene,plane,start,examples};
})();
