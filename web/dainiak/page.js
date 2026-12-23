// Prime Atlas · Dainiak’s conjecture. The workbench and the sentences beside each picture.
// Scrolling, camera, labels, pausing and stepping inside live in world/acts.js, the pictures in scenes.js.
import {Acts, $$, write, press} from '../world/acts.js';
import {Net, Edges, Tree, Square, Horn, upper} from './scenes.js';
import * as M from '../world/math.js';
import * as facts from '../world/facts.js';

const PA = window.PA, {fmt} = M, id = s => document.getElementById(s), LIMIT = 10n ** 18n;
const needed = k => k > 1n ? (k - 1n).toString(2).length : 0;                     // ⌈log₂ k⌉
const whole = (text, top) => { const t = text.trim().replace(/[\s,_]/g, ''); if (!/^\d{1,28}$/.test(t)) return null; const v = BigInt(t); return v >= 1n && v <= top ? v : null; };
const many = (n, one, more = one + 's') => `${fmt(n)} ${n === 1 ? one : more}`;

// ==== The workbench
const lab = {
  s: null, seen: '', used: false,
  build(k) { const s = this.s; this.used = true; s.over = -1; s.aim(k); s.pick(s.part(.618)); this.seen = ''; this.say(''); this.bad(''); A.request(); },
  go(q) { this.used = true; this.s.pick(q); this.say(''); this.bad(''); A.request(); },
  say(text) { write(id('lab-said'), text); }, bad(text, box = 'lab-bad') { for (const b of ['lab-bad', 'set-bad']) write(id(b), b === box ? text : ''); if (text) this.say(''); },
  name(v) { const n = this.s.g.G.n; return `${v < n ? 'Top' : 'Bottom'} ${v % n + 1}`; },
  toggle(v) {
    const s = this.s; this.used = true; this.bad(''); const more = s.toggle(v) - 1, on = s.g.chosen[v]; id('vertex').value = v;
    this.say(`${this.name(v)} is now ${on ? 'in' : 'outside'} the set. ` + (more ? `${many(more, 'other pair')} had to switch with it.` : 'No other pair had to change.')); A.request();
  },
  show() {
    const s = this.s, {G, chosen} = s.g, {k, n, edges} = G, key = `${k}/${s.rank}`; if (key === this.seen) return;
    if (!this.seen.startsWith(k + '/')) {                                          // another graph
      id('vertex').replaceChildren(...Array.from({length: 2 * n}, (_, v) => new Option(this.name(v), v)));
      if (document.activeElement !== id('target')) id('target').value = fmt(k); write(id('set-label'), `Set number, from 1 to ${fmt(k)}`);
      const low = 2 * needed(k), have = 2 * n; id('gauge').style.setProperty('--a', (have ? low / have * 100 : 100) + '%');
      write(id('gauge-out'), have === low ? `${have} vertices, the fewest possible for this count.` : `${have} vertices here. At least ${low} are needed for this count.`);
      write(id('specific'), G.w ? `For ${fmt(k)} the ${G.w} × ${G.w} binary square fixes the ${G.r === 1 ? 'last binary digit' : `lowest ${G.r} binary digits`}. Its ${fmt(G.c)} ideals give the first term, and the correction supplies the rest.` : `For ${fmt(k)} the square is empty. Doubling and adding one according to the binary digits gives the whole order.`);
      write(id('digit'), `${fmt(G.c)} + ${fmt(G.d)} × ${fmt(2n ** BigInt(G.r))} = ${fmt(k)}`);
    }
    this.seen = key; let inside = 0; const touch = new Uint8Array(2 * n);
    for (const [a, b] of edges) { if (chosen[a] && chosen[n + b]) inside++; if (chosen[a]) touch[n + b] = 1; if (chosen[n + b]) touch[a] = 1; }
    let out = 0, met = 0; for (let v = 0; v < 2 * n; v++) if (!chosen[v]) { out++; met += touch[v]; }
    write(id('inside'), fmt(inside)); write(id('inside-of'), edges.length === 1 ? 'of 1 edge joins two gold vertices' : `of ${fmt(edges.length)} edges join two gold vertices`); write(id('touched'), fmt(met)); write(id('touched-of'), out === 1 ? 'of 1 other vertex touches a gold one' : `of ${fmt(out)} other vertices touch a gold one`);
    if (document.activeElement !== id('set')) id('set').value = fmt(s.rank);
    id('set-prev').disabled = s.rank === 1n; id('set-next').disabled = s.rank === k; id('set-jump').disabled = k === 1n; id('vertex-switch').disabled = !n;
  },
  save() {
    const {G, chosen} = this.s.g, {k, n, names, down} = G, all = names.map((_, i) => i), rank = this.s.rank;
    const data = {target: String(k), set_number: String(rank), order: n, point_names: names, convention: 'Two copies of each point. Indices start at 0. Each list gives the top neighbors of one bottom vertex.',
      left_neighbors: down.map(x => all.filter(i => x >> BigInt(i) & 1n)), selected_top: all.filter(i => chosen[i]), selected_bottom: all.filter(i => chosen[n + i])};
    const a = document.createElement('a'); a.href = URL.createObjectURL(new Blob([JSON.stringify(data, null, 2)], {type: 'application/json'})); a.download = `graph-${k}-set-${rank}.json`; a.click(); setTimeout(() => URL.revokeObjectURL(a.href), 5000);
  }
};

const panels = {
  graph: {
    made(s) {
      lab.s = s; const box = id('target'), set = id('set'), vertex = id('vertex');
      id('target-form').addEventListener('submit', e => { e.preventDefault(); const k = whole(box.value, LIMIT); if (!k) { lab.bad('Enter a whole number from 1 to 10¹⁸.'); box.select(); return; } box.blur(); lab.build(k); });
      for (const b of $$('[data-k]')) b.onclick = () => lab.build(b.dataset.k === 'mine' ? BigInt(PA.number) : BigInt(b.dataset.k));
      id('set-form').addEventListener('submit', e => { e.preventDefault(); const q = whole(set.value, s.g.G.k); if (!q) { lab.bad(`Choose a whole number from 1 to ${fmt(s.g.G.k)}.`, 'set-bad'); set.select(); return; } set.blur(); lab.go(q); });
      id('set-prev').onclick = () => lab.go(s.rank - 1n); id('set-next').onclick = () => lab.go(s.rank + 1n);
      id('set-jump').onclick = () => { const {k} = s.g.G; lab.go(1n + (s.rank - 1n + k * 618033988749895n / 1000000000000000n) % k); };
      vertex.onchange = vertex.onfocus = () => { s.hover(+vertex.value); A.request(); }; vertex.onblur = () => { s.hover(-1); A.request(); };
      id('vertex-switch').onclick = () => lab.toggle(+vertex.value); id('save').onclick = () => lab.save();
    },
    show(s, act) {
      if (!s) return; const {k, n} = s.g.G;
      if (act.variant === 'open') write(id('open-out'), `Set ${fmt(s.rank)} of ${fmt(k)}`);
      else if (act.variant === 'lab') lab.show();
      else write(id('side-out'), k > 1n ? `To tell ${fmt(k)} sets apart, each side needs at least ${many(needed(k), 'vertex', 'vertices')}. This graph has ${n} on each side.` : 'One set needs no vertices at all, and this graph has none.');
    }
  },
  edges: { show(s) { if (s) write(id('edges-out'), `This set spells ${fmt(s.spelled)}`); } },
  tree: {
    show(s) {
      if (!s) return; const n = s.n, list = id('ladder');
      if (s.told !== n) {                                                          // another number
        s.told = n; const ones = s.rows.filter((r, i) => i && r.bit).length;
        list.replaceChildren(...s.rows.map((r, i) => { const e = document.createElement('li'); e.textContent = fmt(r.count); e.className = i && r.bit ? 'one' : ''; return e; }));
        write(id('tree-out'), n === 1 ? 'The empty order has one ideal, the empty set.' : `${fmt(n)} is ${n.toString(2)} in binary. That takes ${many(s.h, 'doubling')} and ${many(ones, 'addition')}, so ${many(s.points, 'point')}.`);
      }
      [...list.children].forEach((e, i) => e.toggleAttribute('data-on', i <= s.level));
    }
  },
  square: {
    made(s) {
      id('switches').append(...Array.from({length: 16}, (_, i) => { const b = document.createElement('button'); b.type = 'button'; b.textContent = fmt(2 ** i); b.onclick = () => { s.flip(i); A.request(); }; return b; }));
      id('spell').onclick = () => { s.scrub = false; s.write(s.spell(PA.number)); A.request(); }; id('clear').onclick = () => { s.scrub = false; s.write(0); A.request(); };
    },
    show(s) { if (!s || s.told === s.bits) return; s.told = s.bits; const {ideals, rest} = s.tally(); [...id('switches').children].forEach((b, i) => press(b, !!(s.bits >> i & 1))); write(id('square-out'), `This order has ${fmt(ideals)} ideals. Divided by 65,536 that leaves ${fmt(rest)}.`); }
  },
  horn: {
    show(s) {
      if (!s) return; const y = Math.round(s.y), r = upper(y), e = r < 1.1 ? 1000 : 100; write(id('horn-out'), `Near log₂ k = ${fmt(y)} the minimum is at most ${(Math.ceil(r * e - 1e-9) / e).toFixed(e > 100 ? 3 : 2)} times 2 log₂ k.`);          // rounded up, it is a bound
      const digits = s.n.toString(2), plain = 2 * (digits.length + digits.split('1').length - 3);        // one point for each digit after the first, one more for each of these that is 1
      write(id('horn-you'), s.mine ? `The graph for ${fmt(s.n)} has ${s.mine.v} vertices, ${s.mine.r.toFixed(2)} times 2 log₂ ${fmt(s.n)}.` + (plain < s.mine.v ? ` Doubling alone needs only ${plain}, because ${fmt(s.n)} is small.` : '') : '');
    }
  }
};

const KINDS = {graph: Net, edges: Edges, tree: Tree, square: Square, horn: Horn};
const A = new Acts({
  make: Object.fromEntries(Object.entries(KINDS).map(([kind, Kind]) => [kind, (world, slot, n) => new Kind(world, slot, n)])), panels,
  arrive(act) { if (act.variant === 'lab' && !lab.used) { const s = A.scenes.graph; s.pick(s.part(.618)); } },
  tap(i, s, act) {
    if (i < 0) return; const v = s.vertex?.(i) ?? -1;
    if (act.variant === 'lab') { if (v >= 0) { lab.toggle(v); A.bubble(s.tell(i)); } return true; }
    if (act.kind === 'edges' && v >= 0) { s.toggle(v); A.bubble(''); return true; }
    if (act.kind === 'square' && s.switchAt(i) >= 0) { s.flip(s.switchAt(i)); A.bubble(s.tell(i)); return true; }
  }
});
const words = () => { for (const e of $$('[data-fact]')) write(e, facts.every(PA.number)); };
document.addEventListener('pa:number', words); words();
if (A.start()) A.prepare();
