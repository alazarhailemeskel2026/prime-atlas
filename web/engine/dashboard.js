'use strict';
(() => {
  const $ = s => document.querySelector(s), $$ = s => Array.from(document.querySelectorAll(s));
  const fmt = x => x.toLocaleString('en-US');
  const pages = $$('[data-page]');
  const offsets = OFFSETS.concat(90,100);
  const colors = ['comp','prime'];
  let snap, cloud, starts, active='', prefix=2048, filter=0, scene=null, diagram=null;
  const fail = msg => {$('#notice').hidden=false;$('#notice').textContent=msg;};
  const put = (id,txt) => $(id).textContent=txt;

  function loadWords(raw) {
    const lines=raw.trim().split(/\r?\n/);
    if(lines.shift()!=='pattern\tstarting_prime')throw new Error('Header');
    starts=Array(65536).fill(null);
    const mask=new Uint8Array(16384);
    for(const line of lines){
      if(!/^[01]{16}\t[1-9][0-9]{1,18}$/.test(line)) throw new Error('Pattern');
      const [word,p]=line.split('\t');
      const i=parseInt([...word].reverse().join(''),2);
      if(starts[i]!==null)throw new Error('Duplicate');
      starts[i]=BigInt(p); mask[i>>2] |= 1<<(i&3);
    }
    const data=census({mask:Array.from(mask.reverse(),x=>x.toString(16)).join(''),n:snap.windows.step});
    if (data.total!==snap.windows.total || data.count.slice(2).some((n,i)=>n!==snap.windows.classes[i])) throw new Error('Count');
    return data;
  }
  function loadScene(){
    if(scene){scene.destroy(); scene=null;}
    if(!cloud || !['home','cube'].includes(active)) return;
    const cv=$('[data-page="'+active+'"] canvas');
    scene=new WindowCube(cv,n=>{if(active==='home')location.hash='cube/'+n;else choose(n)});
    scene.set(cloud,active==='cube'?prefix:-1,active==='cube'?filter:0);
  }
  function choose(n) {
    if(!cloud || !Number.isInteger(n) || n<0 || n>16383)return;
    prefix=n;if(filter && cloud.ends[prefix]!==filter)filter=0;
    $('#prefix').value=prefix;
    if(location.hash!=='#cube/'+n)history.replaceState(null,'','#cube/'+n);
    $$('[data-filter]').forEach(el=>el.setAttribute('aria-pressed',Number(el.dataset.filter)===filter));
    if(scene)scene.set(cloud,n,filter);
    const flags=OFFSETS.map((o,i)=>'<button type="button" data-bit="'+i+'" aria-label="Toggle offset plus '+o+'" aria-pressed="'+!!(n>>i&1)+'"><b>'+(n>>i&1)+'</b><small>+'+o+'</small></button>').join('');
    const digit=(x,b)=>'<span class="'+colors[b]+'">'+fmt(x)+'</span>';
    let rows='';
    for(const a of [0,1])for(const b of [0,1]){
      const p=starts[n|(a<<14)|(b<<15)];
      rows+='<tr><th scope="row" class="bin">'+a+b+'</th>'+(p===null?'<td colspan="3" class="dim">Unobserved</td>':'<td>'+fmt(p)+'</td><td>'+digit(p+90n,a)+'</td><td>'+digit(p+100n,b)+'</td>')+'</tr>';
    }
    $('#witness').innerHTML='<div class="bits">'+flags+'</div><p class="coords">Grid point ('+grayPoint(n).join(', ')+') · '+cloud.ends[n]+' of 4 endings observed</p>'+
      '<div class="tablewrap" tabindex="0" role="region" aria-label="Starting primes and endings"><table class="witness"><thead><tr><th scope="col">Bits</th><th scope="col">Prime p</th><th scope="col">p + 90</th><th scope="col">p + 100</th></tr></thead><tbody>'+rows+'</tbody></table></div>'+
      '<div class="key"><span class="prime">1 · prime</span><span class="comp">0 · composite</span></div><p class="caption">Prime offsets before +90<br><strong>'+
      (OFFSETS.filter((_,i)=>n>>i&1).map(o=>'+'+o).join('  ')||'None')+'</strong></p>';
    const tbl=$('#witness table'), wrap=tbl.parentElement;
    tbl.classList.toggle('stacked',wrap.scrollWidth>wrap.clientWidth);
    if(tbl.classList.contains('stacked'))wrap.removeAttribute('tabindex');
    put('#outcome','');$('#verify').disabled=false;
  }
  function shuffle(){
    if(!cloud)return;
    const pool=CUBE_POINTS.filter(p=>p.i!==prefix&&(!filter||cloud.ends[p.i]===filter));
    if(pool.length)choose(pool[Math.floor(Math.random()*pool.length)].i);
  }
  let panelSize=0;
  new ResizeObserver(entries=>{
    const size=entries[0].contentRect.width;
    const tbl=$('#witness table');
    if(size!==panelSize&&size&&tbl){
      panelSize=size;
      const wrap=tbl.parentElement;
      tbl.classList.remove('stacked');
      tbl.classList.toggle('stacked',wrap.scrollWidth>wrap.clientWidth);
      if(tbl.classList.contains('stacked'))wrap.removeAttribute('tabindex');
      else wrap.tabIndex=0;
    }
  }).observe($('#witness'));
  $('#choose').addEventListener('submit',e=>{e.preventDefault();choose(Number($('#prefix').value))});
  $('#shuffle').addEventListener('click',shuffle);
  $('#witness').addEventListener('click',e=>{
    const btn=e.target.closest('[data-bit]');if(!btn)return;
    const i=Number(btn.dataset.bit);choose(prefix^(1<<i));$('[data-bit="'+i+'"]').focus({preventScroll:true});
  });
  $$('[data-filter]').forEach(el=>el.addEventListener('click',()=>{
    filter=Number(el.dataset.filter);
    if(cloud && filter && cloud.ends[prefix]!==filter)shuffle();else choose(prefix);
  }));
  $$('[data-rotate]').forEach(el=>el.addEventListener('click',()=>{
    if(!scene)return; const op=el.dataset.rotate;
    if(op==='reset')scene.reset();else scene.scale(op==='plus'?1.15:1/1.15);
  }));

  // Deterministic on this data range. Sorenson and Webster, Theorem 1.1.
  const bases=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n];
  function prime(n) {
    if(n<2n)return false;
    if(n>=318665857834031151167461n)throw new RangeError('Outside verified range');
    for(const a of bases) if(n%a===0n)return a===n;
    let d=n-1n, s=0;
    while(!(d&1n)){d>>=1n;s++}
    outer:for(const a of bases){
      let x=1n, v=a;
      for(let e=d;e>0n;e>>=1n){if(e&1n)x=x*v%n;v=v*v%n}
      if(x===1n||x===n-1n)continue;
      for(let j=1;j<s;j++){x=x*x%n;if(x===n-1n)continue outer}
      return false;
    }
    return true;
  }
  $('#verify').addEventListener('click',()=>{
    if(!cloud)return;
    let count=0, matches=true;
    for(let i=prefix;i<65536;i+=16384){
      const p=starts[i];if(p===null)continue;
      if(p%210n!==109n)matches=false;
      for(let j=0;j<=100;j++){
        const bit=offsets.indexOf(j),expected=!j || bit>=0 && !!(i>>bit&1);
        if(prime(p+BigInt(j))!==expected)matches=false;
        count++;
      }
    }
    put('#outcome',matches?'All '+count+' positions match across '+cloud.ends[prefix]+' windows.':'The example failed a check. Reload the data.');
  });

  function buildGraph(){
    if(diagram||!snap)return;
    const graph=snap.graph;
    const cols=graph.neighbors_of_right.map(row=>row.reduce((m,j)=>m|(1<<j),0));
    const seen=new Uint8Array(1<<graph.left), unions=new Uint32Array(graph.maximal_independent_sets);
    let n=1;seen[0]=1;
    for(const c of cols){
      const limit=n;
      for(let j=0;j<limit;j++){
        const mask=unions[j]|c;
        if(!seen[mask]){unions[n++]=mask;seen[mask]=1}
      }
    }
    if(n!==unions.length){fail('The graph count did not match.');return}
    const ring=(length,radius,offset)=>Array.from({length},(_,i)=>{
      const a=2*Math.PI*(i+offset)/length-Math.PI/2;
      return [310+radius*Math.cos(a),257+radius*Math.sin(a)];
    });
    const left=ring(22,227,0),right=ring(23,140,.32);
    const chart=$('#unionGraph');
    const svg=(type,attr)=>{
      const el=document.createElementNS('http://www.w3.org/2000/svg',type);
      for(const [k,v] of Object.entries(attr))el.setAttribute(k,v);
      chart.append(el);return el;
    };
    const edges=[];
    graph.neighbors_of_right.forEach((list,r)=>list.forEach(l=>{
      const [x1,y1]=left[l],[x2,y2]=right[r];
      edges.push([l,r,svg('line',{x1,y1,x2,y2})]);
    }));
    const circles=left.concat(right).map(([cx,cy],i)=>{
      const point=svg('circle',{cx,cy,r:i<22?16:14});
      svg('text',{x:cx,y:cy+5,'text-anchor':'middle'}).textContent=i<22?i:i-22;
      return point;
    });
    const render=i=>{
      if(!Number.isInteger(i)||i<1||i>n)return;
      const u=unions[i-1], L=left.map((_,j)=>!(u>>j&1)),R=cols.map(c=>(c&~u)===0);
      const valid=cols.every((c,j)=>R[j]===!(c&~u)) && cols.reduce((m,c,j)=>R[j]?m|c:m,0)===u;
      for(const [l,r,line] of edges)line.setAttribute('class',L[l]||R[r]?'incident':'unused');
      circles.forEach((point,j)=>point.setAttribute('class',(j<22?L[j]:R[j-22])?'gold':'other'));
      const indexes=arr=>arr.flatMap((on,i)=>on?[i]:[]).join(', ')||'None';
      put('#graphHeading',fmt(i)+' of '+fmt(n));
      $('#graphNumber').value=i;$('#graphPrev').disabled=i===1;$('#graphNext').disabled=i===n;
      $('#graphReadout').innerHTML='<p>Outer ring</p><b>'+indexes(L)+'</b><p>Inner ring</p><b>'+indexes(R)+'</b>';
      put('#graphState',valid?'Verified. No selected pair shares an edge. Every unselected vertex has a selected neighbor.':'Check failed.');
      if(location.hash!=='#graph/'+i)history.replaceState(null,'','#graph/'+i);
    };
    diagram={render,n};
  }
  $('#graphForm').addEventListener('submit',e=>{e.preventDefault();diagram?.render(Number($('#graphNumber').value))});
  $('#graphPrev').addEventListener('click',()=>diagram?.render(Number($('#graphNumber').value)-1));
  $('#graphNext').addEventListener('click',()=>diagram?.render(Number($('#graphNumber').value)+1));
  $('#graphRandom').addEventListener('click',()=>diagram?.render(1+Math.floor(Math.random()*diagram.n)));
  $$('[data-y]').forEach(b=>b.addEventListener('click',()=>{
    $$('[data-y]').forEach(x=>x.setAttribute('aria-pressed',x===b));
    put('#factor','y = '+b.dataset.y+' · '+b.dataset.proof);
  }));

  function renderPage(ready=false){
    const [route,param]=location.hash.slice(1).split('/');
    if(route==='content')return;
    const key=route==='how'?'cube':pages.some(p=>p.dataset.page===route)?route:'home';
    const changed=key!==active;active=key;
    for(const page of pages)page.hidden=page.dataset.page!==key;
    for(const link of $$('[data-nav]')){
      if(link.dataset.nav===(['graph','minimum'].includes(key)?'checks':key))link.setAttribute('aria-current','page');
      else link.removeAttribute('aria-current');
    }
    document.title=$('[data-page="'+key+'"] h1').textContent+' · Prime Atlas Research Engine';
    if(changed||ready)loadScene();
    if(key==='cube'&&cloud){
      if(changed)filter=0;
      choose(param!==undefined&&/^\d{1,5}$/.test(param)&&Number(param)<=16383?Number(param):route==='how'?prefix:2048);
    }
    if(key==='graph'&&snap) {
      buildGraph();diagram?.render(/^\d+$/.test(param)&&Number(param)>0&&Number(param)<=diagram.n?Number(param):500002);
    }
    let anchor=null;
    if(key==='labs'&&!ready)for(const item of $$('[data-lab]')){
      item.open=param===item.dataset.lab;if(item.open)anchor=item;
    }
    if(route==='how')anchor=$('#coordinates');
    if(!ready){
      if(changed)$('#content').focus({preventScroll:true});
      if(anchor)anchor.scrollIntoView({block:'start'});else window.scrollTo(0,0);
    }
  }
  addEventListener('hashchange',()=>renderPage());
  renderPage();
  Promise.all(['snapshot.json','windows.tsv'].map(f=>fetch(f).then(r=>{
    if(!r.ok)throw new Error('Missing data');return r.text();
  }))).then(([meta,words])=>{
    snap=JSON.parse(meta);cloud=loadWords(words);renderPage(true);
  }).catch(()=>fail('The example data could not be loaded. Reload the page or download the checks.'));
})();
