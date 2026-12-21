'use strict';
(() => {
  const $ = id => document.getElementById(id), fmt = n => n.toLocaleString('en-US');
  const svg = $('diagram'), ns = 'http://www.w3.org/2000/svg';
  let orders, minimum, down, up, covers, ideals, positions, nodes, edges, levels;
  let k = 6911, rank = 6911, graph = false, width = 0;
  const bits = x => {
    const result = [];
    while (x) { result.push(31 - Math.clz32(x & -x)); x &= x - 1; }
    return result;
  };
  function element(name, attrs, parent = svg) {
    const e = document.createElementNS(ns, name);
    for (const [a, v] of Object.entries(attrs)) e.setAttribute(a, String(v));
    parent.append(e);
    return e;
  }
  function maxima(mask) {
    let result = mask;
    for (const i of bits(mask)) result &= ~(down[i] ^ (1 << i));
    return result;
  }
  function countIdeals(d) {
    const valid = new Uint8Array(1 << d.length), result = [0];
    valid[0] = 1;
    for (let s = 1; s < valid.length; s++) {
      const j = 31 - Math.clz32(s);
      if (valid[s ^ (1 << j)] && (d[j] & s) === d[j]) {
        valid[s] = 1;
        result.push(s);
      }
    }
    return result;
  }
  function build(value) {
    const order = orders[value - 1], sets = countIdeals(order);
    if (sets.length !== value) throw Error('Inconsistent order');
    down = order; k = value; ideals = sets;
    up = down.map((_,i) => down.reduce((m,d,j) => d & 1 << i ? m | 1 << j : m, 0));
    covers = down.map((d,i) => maxima(d ^ 1 << i));
    const depth = [];
    levels = [];
    if (k === 6910 || k === 6911) {
      // Horizontal order agrees with Figure 1 and keeps point 15 easy to find.
      levels = [[0,1,2,9,10,3,4,5,8,6,7],[11,12,14,13,15]];
      if (k === 6911) levels.push([16]);
    } else covers.forEach((c,i) => {
      depth[i] = c ? 1 + Math.max(...bits(c).map(j => depth[j])) : 0;
      (levels[depth[i]] ||= []).push(i);
    });
    $('target').value = String(k);
    $('target').removeAttribute('aria-invalid');
    $('error').textContent = '';
    $('rank').max = k;
    $('boundary').textContent = k === 6911 ? 'Remove top point' : k === 6910 ? 'Add top point' : 'See the first gap';
    document.querySelectorAll('[data-k]').forEach(el => el.setAttribute('aria-pressed', +el.dataset.k === k));
    $('overview').textContent = (down.length === 1 ? '1 point' : down.length + ' points') + ' in this example';
    const m = minimum[k];
    $('minimum').textContent = 'The smallest topology with ' + fmt(k) + ' open sets needs ' + m + (m === 1 ? ' point.' : ' points.') +
      (m < down.length ? ' This example uses ' + down.length + '.' : '');
    // Open at the end for the two boundary cases. Otherwise show a nontrivial example.
    rank = k >= 6910 ? k : Math.ceil(k * 0.62);
    draw();
  }
  function coordinates(w,h) {
    const n = down.length, pos = [];
    if (graph) {
      const r = Math.min(w,h) * 0.415;
      down.forEach((_,i) => {
        const a = Math.PI * 2 * i / n - Math.PI/2;
        pos[i] = n === 1 ? [w/2,h/2] : [w/2 + Math.cos(a) * Math.min(r*1.42, w * .42), h/2 + r*Math.sin(a)];
      });
    } else {
      const spacing = Math.min(138,(h - 83)/Math.max(1,levels.length-1));
      levels.forEach((row,j) => {
        const gap = Math.min(119,(w-54)/Math.max(1,row.length-1));
        row.forEach((i,q) => {
          let x = w/2 + (q-(row.length-1)/2)*gap;
          let y = h/2 + ((levels.length-1)/2-j)*spacing;
          if (row.length > 1 && gap < 34) y += q%2 ? 16 : -16;
          if (k >= 6910 && j === 1) x = 24 + (w-48)*[.1,.43,.67,.87,1][q];
          pos[i] = [x,y];
        });
      });
    }
    return pos;
  }
  function draw() {
    const focus = document.activeElement?.getAttribute('data-point');
    svg.replaceChildren(); nodes = []; edges = [];
    width = Math.floor(svg.getBoundingClientRect().width);
    const w = Math.max(288, width), h = Math.max(312,Math.min(390,w*.47),levels.length*46+30);
    svg.setAttribute('viewBox','0 0 '+w+' '+h);
    svg.setAttribute('width',w); svg.setAttribute('height',h);
    svg.setAttribute('aria-label',graph ? 'Graph joining incomparable points' : 'Order diagram. Higher points include all points connected below them.');
    positions = coordinates(w,h);
    const layer = element('g',{'aria-hidden':'true'});
    for (let j=0;j<down.length;j++) for(let i=0;i<j;i++) {
      if (!(graph ? !(down[j] & 1 << i) : covers[j] & 1 << i)) continue;
      const [x1,y1] = positions[i], [x2,y2] = positions[j];
      edges.push({i,j,e:element('line',{x1,y1,x2,y2},layer)});
    }
    const r = w < 460 ? 12.3 : 15.3;
    positions.forEach(([x,y], i) => {
      const g = element('g',{transform:'translate('+x+' '+y+')',role:'button',tabindex:0,'data-point':i});
      element('circle',{r:r+4,class:'ring'},g);
      element('circle',{r,class:'disc'},g);
      element('text',{'text-anchor':'middle',y:4.45},g).textContent = i;
      g.addEventListener('click', () => toggle(i));
      g.addEventListener('keydown', e => {
        if (e.key==='Enter' || e.key===' ') { e.preventDefault();toggle(i); }
      });
      nodes.push(g);
    });
    if (focus !== null && focus !== undefined) nodes[+focus]?.focus({preventScroll:true});
    render();
  }
  function toggle(i) {
    const bit = 1 << i, s = ideals[rank-1], a = maxima(s);
    let next = 0;
    if (!graph) next = s & bit ? s & ~up[i] : s | down[i];
    else {
      // Preserve the other clique members whenever they still fit.
      const clique = a & bit ? a ^ bit : (a & ~(up[i]|down[i])) | bit;
      for (const j of bits(clique)) next |= down[j];
    }
    select(ideals.indexOf(next)+1);
  }
  function select(i) {
    rank = Math.max(1,Math.min(k,i));
    render();
  }
  function render() {
    const s = ideals[rank-1], a = maxima(s), selected = graph ? a : s;
    const listed = bits(selected), pointCount = listed.length;
    nodes.forEach((e,i) => {
      const on = !!(selected & 1 << i);
      e.setAttribute('class', a & 1 << i ? 'high' : on ? 'inside' : 'outside');
      e.setAttribute('aria-pressed',String(on));
      e.setAttribute('aria-label','Point '+i+(on?' selected':' unselected')+(a & 1 << i && !graph ? ', maximal':''));
    });
    for (const {i,j,e} of edges) {
      const on = selected & 1 << i && selected & 1 << j;
      e.setAttribute('class',on ? graph || a & 1 << j ? 'strong' : 'joined' : 'faint');
    }
    $('order').setAttribute('aria-pressed',String(!graph));
    $('clique').setAttribute('aria-pressed',String(graph));
    $('lab').classList.toggle('graph-mode',graph);
    $('rankNow').textContent = fmt(rank);
    $('rank').value = rank;
    $('rank').setAttribute('aria-valuetext',fmt(rank)+' of '+fmt(k));
    $('countText').textContent = graph ? 'Clique' : 'Open set';
    $('total').textContent = fmt(k);
    $('previous').disabled = rank===1;
    $('next').disabled = rank===k;
    $('reading').textContent = !pointCount ? 'The empty '+(graph?'clique':'set')+' counts once.' :
      graph ? (pointCount===1 ? 'The singleton clique contains point ' + listed[0] + '.' :
       'These '+pointCount+' points form a clique. Every pair is joined.') :
      (k===6911 && rank===k ? 'Only the full set contains the new point, labeled 16.' :
       (pointCount===1?'1 point selected':pointCount+' points selected')+' · '+bits(a).length+' maximal.');
    $('action').textContent = graph ? 'Select a point to add or remove it. Any incompatible points drop out.' :
      'Select a point to include it and everything below it, or remove it and everything above it.';
    document.querySelector('.key-dot.top').textContent = graph?'In clique':'Maximal';
    document.querySelector('.key-dot.out').textContent = graph?'Outside clique':'Outside set';
    $('explanation').textContent = graph ?
      'Gold points form the clique. Switching back to the order recovers the open set by taking those points and everything below them.' :
      'Each open set contains everything below its points. The gold points are maximal in this set. Switch to the clique graph to see how they fit together.';
  }
  async function init() {
    const [a,b] = await Promise.all(['orders.json','minimum-points.csv'].map(url=>fetch(url)));
    if (!a.ok || !b.ok) throw Error('Missing data');
    orders = (await a.json()).orders;
    minimum = (await b.text()).trim().split(/\r?\n/).map(line => +line.split(',')[1]);
    if (orders.length !== 6911 || minimum[6911] !== 17) throw Error('Incomplete data');
    $('lab').hidden = false;
    $('show').disabled = false;
    build(6911);
    $('targetForm').addEventListener('submit',e=>{
      e.preventDefault();
      const raw = $('target').value.trim();
      const n = /^(\d+|\d,\d{3})$/.test(raw) ? Number(raw.replace(',','')) : NaN;
      if (!Number.isInteger(n) || n < 2 || n > 6911) {
        $('target').setAttribute('aria-invalid','true');
        $('error').textContent='Enter a whole number from 2 to 6,911.';
        $('target').focus();return;
      }
      build(n);
    });
    document.querySelectorAll('[data-k]').forEach(e => e.addEventListener('click',()=> build(+e.dataset.k)));
    $('boundary').addEventListener('click',()=>build(k===6911 ? 6910 : 6911));
    $('order').addEventListener('click',()=>{graph=false;draw()});
    $('clique').addEventListener('click',()=>{graph=true;draw()});
    $('previous').addEventListener('click',()=>select(rank-1));
    $('next').addEventListener('click',()=>select(rank+1));
    $('rank').addEventListener('input',e=>select(+e.target.value));
    new ResizeObserver(()=>{if(Math.floor(svg.getBoundingClientRect().width)!==width)draw()}).observe(svg);
  }
  init().catch(() => {
    $('lab').hidden=true;
    $('error').textContent='The diagram could not load. Reload this page or use the examples in the proof files.';
  });
})();
