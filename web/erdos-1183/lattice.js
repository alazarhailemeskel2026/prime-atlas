// Every set is a 4-bit mask. A family is a 16-bit mask indexed by its sets.
(() => {
  'use strict';
  const full = 65535, size = new Uint8Array(full + 1);
  const best = new Uint16Array(full + 1);
  const diamond = (1<<0)|(1<<3)|(1<<12)|(1<<15);
  const need = Array.from({length:16}, (_,a) =>
    Array.from({length:16}, (_,b) => (1<<(a|b)) | (1<<(a&b))));
  function closed(f) {
    let left=f;
    while(left) {
      const a=31-Math.clz32(left);
      left ^= 1<<a;
      for(let right=left;right;right&=right-1) {
        const b=31-Math.clz32(right & -right);
        if ((f & need[a][b]) !== need[a][b]) return false;
      }
    }
    return true;
  }
  // Proper subfamilies occur earlier in the numerical order. The best closed
  // subfamily is either the entire family or contained in a one-set deletion.
  for(let f=1;f<=full;f++) {
    size[f]=size[f & (f-1)]+1;
    if(closed(f)) { best[f]=f; continue; }
    let pick=0;
    for(let bits=f;bits;bits &= bits-1) {
      const candidate=best[f ^ (bits & -bits)];
      if(size[candidate]>size[pick] ||
         (size[candidate]===size[pick] && (candidate===diamond ||
          (pick!==diamond && candidate<pick)))) pick=candidate;
    }
    best[f]=pick;
  }
  const tally = new Uint32Array(17);
  for (let i=0;i<=full;i++) tally[Math.max(size[best[i]],size[best[full^i]])]++;
  if(tally[0]+tally[1]+tally[2] || tally[3]!==248) throw Error('Unexpected four-element count');
  const board=document.getElementById('lattice');
  const nodes=Array.from(board.querySelectorAll('.vertex'));
  const el=id=>document.getElementById(id);
  const coords=[], labels=[];
  let alternating=0,minimum=0;
  nodes.forEach(v=>{
    const a=Number(v.dataset.id);
    const tr=v.transform.baseVal[0].matrix;
    coords[a]=[tr.e,tr.f];
    labels[a]=v.querySelector('text').textContent;
    if(size[a]%2===0) alternating|=1<<a;
    if(size[a]===0 || size[a]===2) minimum|=1<<a;
  });
  // Route a long inclusion around intermediate vertices. The edge joins
  // only the highlighted endpoints, even when several ranks are skipped.
  function line(a,b) {
    const [x,y]=coords[a], [u,v]=coords[b];
    const start='M'+x+' '+y, end=u+' '+v;
    if (y-v<100) return start+'L'+end;
    const midX=(x+u)/2, midY=(y+v)/2;
    for (let step=0;step<=22;step++) {
      const delta=(midX<=272?-1:1)*(step%2?1:-1)*Math.ceil(step/2)*10;
      let clear=true;
      for(let i=1;i<24&&clear;i++) {
        const t=i/24, px=x+t*(u-x)+4*delta*t*(1-t), py=y+t*(v-y);
        if(px<4||px>540){clear=false;break;}
        for(let k=0;k<16;k++) if(k!==a && k!==b) {
          const [nx,ny]=coords[k];
          if((nx-px)**2+(ny-py)**2 < 28**2) {clear=false;break;}
        }
      }
      if(clear) return start+(delta?'Q'+(midX+2*delta)+' '+midY+' ':'L')+end;
    }
    return start+'L'+end;
  }
  function edges(f) {
    // Draw only inclusion covers inside the highlighted family.
    let path='';
    for(let a=0;a<16;a++) if(f>>a&1) {
      next: for(let b=a+1;b<16;b++) if((f>>b&1) && (a&b)===a) {
        for(let c=a+1;c<b;c++) if((f>>c&1) && (a&c)===a && (c&b)===c) continue next;
        path+=line(a,b);
      }
    }
    return path;
  }
  const cleanName=s=>s==='∅'?'∅':'{'+s.split('').join(', ')+'}';
  let coloring=alternating;
  function show(c) {
    coloring=c;
    const gold=best[c], mint=best[full^c];
    const goldWins=size[gold]>=size[mint];
    const f=goldWins?gold:mint;
    const shade=goldWins?'Amber':'Mint', listed=[];
    for (const v of nodes){
      const a=Number(v.dataset.id),on=!!(c>>a&1),inside=!!(f>>a&1);
      v.classList.toggle('gold',on);
      v.classList.toggle('mint',!on);
      v.classList.toggle('in',inside);
      v.setAttribute('aria-pressed',String(on));
      v.setAttribute('aria-label',(a?('Set '+labels[a].split('').join(', ')):'Empty set')+
          (on?', amber':', mint')+(inside?', in highlighted family':'')+'. Change color');
      if (inside) listed.push(labels[a]);
    }
    const path=board.querySelector('.thread');
    path.setAttribute('d',edges(f));
    path.classList.toggle('sea-thread',!goldWins);
    el('amber').textContent=size[gold];
    el('mint').textContent=size[mint];
    el('largest').textContent=size[f];
    el('family').textContent=listed.map(cleanName).join('   ');
    el('legend-color').textContent=shade;
    el('legend-color').className=goldWins?'sun':'aqua';
    el('min').setAttribute('aria-pressed',String(c===minimum));
    el('even').setAttribute('aria-pressed',String(c===alternating));
    el('observation').textContent=c===alternating
      ? 'The two pairs are disjoint. Their intersection is empty and their union is the full set.'
      : size[f]===3 ? 'This reaches the minimum. Every coloring on four elements forces at least three sets.'
      : size[f]===16 ? 'All 16 sets have the same color. The entire lattice is closed.'
      : size[gold]===size[mint] ? 'Both colors tie for the largest family. One example is highlighted.'
      : 'The outlined sets stay in the family after every union and intersection.';
  }
  for (const v of nodes){
    const toggle=()=>show(coloring^(1<<Number(v.dataset.id)));
    v.addEventListener('click',toggle);
    v.addEventListener('keydown',e=>{
      if((e.key==='Enter'||e.key===' ')&&!e.repeat){e.preventDefault();toggle();}
    });
  }
  el('even').addEventListener('click',()=>show(alternating));
  el('min').addEventListener('click',()=>show(minimum));
  el('preset-link').addEventListener('click',()=>show(minimum));
  el('shuffle').addEventListener('click',()=>{
    let next=coloring;
    do { next=Math.floor(Math.random()*(full+1)); } while(next===coloring);
    show(next);
  });
  show(alternating);
  el('buttons').hidden=false;
  el('instruction').textContent='Select any set to change its color. The label 12 means {1, 2}.';
})();
