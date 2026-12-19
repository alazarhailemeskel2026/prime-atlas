'use strict';
(async () => {
  const $ = id => document.getElementById(id);
  const {cells, parent, count, offsets, word, childZ, read} = PrimeGrid;
  const num = v => v.toLocaleString('en-US');
  let starts;
  try {
    const response = await fetch('switches-15.json');
    if (!response.ok) throw new Error('Data unavailable');
    starts = read(await response.json());
  } catch {
    $('load').textContent = 'Could not load the prime windows. Reload this page over HTTP or HTTPS.';
    return;
  }
  const views = ['history','cube','split'];
  const readHash = () => {
    const q = new URLSearchParams(location.hash.slice(1)), s = q.get('w');
    return {
      m: s!==null && /^\d{1,5}$/.test(s) && +s<count ? +s : 148,
      view: views.includes(q.get('view')) ? q.get('view') : 'split',
      one: q.get('layer')==='1'
    };
  };
  const init = readHash();
  let mask=init.m, view=init.view, one=init.one, replayTimer=0, msgTimer=0;
  const buttons = Array.from(document.querySelectorAll('[data-view]'));
  const hover = $('hover');
  const scene = createPrimeScene($('space'), choose, shift, (idx,pos) => {
    if (idx<0) {hover.hidden=true;return}
    const m = idx%count;
    const ending = view==='history' ? 'both endings' : idx>=count?'prime at +90':'composite at +90';
    hover.textContent = '#'+m+' · '+ending+'\n'+word(m)+(view==='history'?'':idx>=count?'1':'0');
    hover.hidden=false;
    const x=pos.x+hover.offsetWidth+26>$('stage').clientWidth ? pos.x-hover.offsetWidth-15 : pos.x+15;
    hover.style.left=Math.max(4,x)+'px';
    hover.style.top=Math.max(4,Math.min(pos.y+15,$('stage').clientHeight-hover.offsetHeight-4))+'px';
  });
  function announce(text,ms=2400) {
    clearTimeout(msgTimer); $('message').hidden=false;
    $('message').textContent=text;
    msgTimer=setTimeout(()=>{$('message').hidden=true},ms);
  }
  function updateLink() {
    const hash='#w='+mask+(view==='split'?'':'&view='+view)+(one?'&layer=1':'');
    if(location.hash!==hash) history.replaceState(null,'',hash);
  }
  const flips = offsets.map((d,j) => {
    const btn=document.createElement('button');
    btn.append(document.createElement('span'),document.createElement('small'));
    btn.lastChild.textContent='+'+d;
    btn.onclick = () => choose(mask^(1<<j));
    $('bits').append(btn);
    return btn;
  });
  // Compare all integer positions, including those forced composite by the wheel.
  const marks = Array.from({length:91},()=>{
    const pair=document.createElement('div');
    pair.append(document.createElement('i'),document.createElement('i'));
    $('marks').append(pair);return pair;
  });
  function isPrimeAt(d,end) {
    if(d===0) return true;
    if(d===90) return Boolean(end);
    const j=offsets.indexOf(d);
    return j>=0 && Boolean(mask & (1<<j));
  }
  function inspectOffset() {
    const d=Number($('offset').value);
    $('marks').style.setProperty('--position', d/90);
    $('offset-label').textContent=(d?'Offset +'+d:'Start')+' · '+(d===90?'Different':'Match');
    for(let end=0;end<=1;end++) {
      const p=starts[mask+count*end], prime=isPrimeAt(d,end);
      const item=$('value'+end);
      item.className=prime?'prime':'composite';
      item.textContent=num(p+BigInt(d))+(prime?' · Prime':' · Composite');
    }
  }
  $('offset').oninput=inspectOffset;
  function showCounts() {
    const history=view==='history', full=view==='cube';
    const total=(one?1024:16384)*(history?1:2);
    $('total').textContent=num(total)+(history?' patterns':' points');
    $('shape').textContent=one ? 'Original layer z = '+cells[mask][2] :
      history?'32 × 32 × 16':full?'32 × 32 × 32':'Two 32 × 32 × 16 halves';
    $('legend').classList.toggle('original',history);
    $('space').setAttribute('aria-label',$('total').textContent+', '+$('shape').textContent+
      '. Selected pattern '+mask+'. '+(history?'14-bit history.':'Teal is prime at +90, amber is composite.'));
    $('isolate').setAttribute('aria-pressed',one);
    $('layerslider').hidden=!one;
    $('layer').value=cells[mask][2];
    $('layername').textContent='z = '+cells[mask][2];
  }
  function choose(m) {
    mask=m; hover.hidden=true;
    const bits=word(mask), [x,y,z]=cells[mask];
    $('pattern').value=mask;
    flips.forEach((btn,j) => {
      const val=bits[j]==='1', d=offsets[j];
      btn.firstChild.textContent=bits[j];
      btn.setAttribute('aria-pressed',val);
      btn.setAttribute('aria-label','Offset +'+d+' is '+(val?'prime':'composite')+' for both starts. Flip bit.');
      btn.title='At +'+d+' · '+num(starts[mask+count]+BigInt(d))+' and '+num(starts[mask]+BigInt(d))+
        ' are both '+(val?'prime':'composite')+'.';
    });
    document.querySelectorAll('.prefix').forEach(el=>el.textContent=bits);
    for(let end=0;end<=1;end++) {
      const p=starts[mask+end*count];
      $('p'+end).textContent=num(p); $('n'+end).textContent=num(p+90n);
      $('old'+end).hidden=p>starts[mask+(1-end)*count];
    }
    marks.forEach((pair,d)=>{
      pair.firstChild.className=isPrimeAt(d,1)?'lit':'';
      pair.lastChild.className=isPrimeAt(d,0)?'lit':'';
    });
    inspectOffset();
    $('origin').href='../Prime%20Atlas%20-%20Coordinates.html#patterns/first/cube/c14/'+(mask^256)+'/'+mask+'/2/0/bit8/1';
    $('location').textContent='Pattern #'+mask+' sits at ('+[x,y,z].join(', ')+') in the original map. Its prime ending is at ('+
      [x,y,childZ(z,1)].join(', ')+') and its composite ending at ('+[x,y,childZ(z,0)].join(', ')+') in the 15-bit cube.';
    $('announcement').textContent='Pattern '+mask+'. '+num(starts[mask+count])+' plus 90 is prime. '+num(starts[mask])+' plus 90 is composite.';
    showCounts(); scene.select(mask,one); updateLink();
  }
  function shift(j,step) {
    const xyz=cells[mask].slice(), size=j===2?16:32;
    xyz[j]+=step;
    if(xyz[j]<0||xyz[j]>=size) {announce('Edge of the original map');return}
    choose(parent(...xyz));
  }
  function stopReplay() {
    clearTimeout(replayTimer); $('replay').disabled=false;
  }
  function setView(name, ms, done) {
    view=name;hover.hidden=true;
    buttons.forEach(b=>b.setAttribute('aria-pressed',b.dataset.view===view));
    showCounts(); updateLink(); scene.moveTo(views.indexOf(name),ms,done);
  }
  buttons.forEach(b=>b.onclick=()=>{stopReplay();setView(b.dataset.view,720)});
  $('replay').onclick=()=>{
    stopReplay(); $('replay').disabled=true;
    setView('history',0);
    replayTimer=setTimeout(()=>setView('cube',1150,()=>{
      replayTimer=setTimeout(()=>setView('split',1250,stopReplay),1050);
    }),850);
  };
  $('prev').onclick=()=>choose((mask+count-1)%count);
  $('nextPair').onclick=()=>choose((mask+1)%count);
  $('random').onclick=()=>choose((mask+1+Math.floor(Math.random()*(count-1)))%count);
  $('pattern').onfocus=()=>$('pattern').select();
  function enter() {
    const raw=$('pattern').value.trim().replace(/^(\d{1,2}),(\d{3})$/,'$1$2');
    if(!/^\d{1,5}$/.test(raw)||Number(raw)>=count){
      $('pattern').value=mask; announce('Enter a pattern number from 0 to 16,383.'); return;
    }
    if(raw!==String(mask)) choose(Number(raw));
  }
  $('choose').onsubmit=ev=>{ev.preventDefault();enter();$('pattern').blur()};
  $('pattern').onchange=enter;
  $('pattern').onkeydown=ev=>{
    if(ev.key==='Escape'){$('pattern').value=mask;$('pattern').blur()}
    if(ev.key==='ArrowUp'||ev.key==='ArrowDown') {
      ev.preventDefault();choose((mask+count+(ev.key==='ArrowUp'?1:-1))%count);
    }
  };
  $('home').onclick=scene.reset;
  $('closer').onclick=()=>scene.magnify(1.22);
  $('farther').onclick=()=>scene.magnify(1/1.22);
  $('isolate').onclick=()=>{one=!one;choose(mask)};
  $('layer').oninput=()=>{
    const [x,y]=cells[mask];
    choose(parent(x,y,Number($('layer').value)));
  };
  $('share').onclick=async()=>{
    updateLink();
    try {
      await navigator.clipboard.writeText(location.href);
      announce('Link copied for pattern #'+mask);
    } catch { announce(location.href,10000) }
  };
  document.querySelectorAll('[data-example]').forEach(b=>b.onclick=()=>{
    one=false;stopReplay();scene.reset();choose(Number(b.dataset.example));setView('split',550);
    document.querySelector('.lab').scrollIntoView({block:'center'});
  });
  window.addEventListener('hashchange',()=>{
    if(location.hash==='#guide') return;
    const state=readHash();one=state.one; stopReplay();choose(state.m);setView(state.view,0);
  });
  const guide=location.hash==='#guide';
  choose(mask);setView(view,0);$('load').hidden=true;
  if(guide) location.hash='guide';
})();
