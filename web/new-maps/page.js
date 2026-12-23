// Prime Atlas · One more prime. The workbenches, the old addresses, the downloads and the sentences beside each picture.
// Scrolling, camera, labels, pausing and stepping inside live in world/acts.js, the pictures in scenes.js.
// Every control also works without WebGL. Then only the pictures are missing.
import {Acts, $$, write, press, slide, lerp} from '../world/acts.js';
import {D, read, Strands, Sieve, Clock, Lattice, Grid, FILTERS, LIMIT, OPEN, setOf, after, indexOf, isPrime, killer, cells, pack, sample} from './scenes.js';
import {product} from '../world/scenes.js';
import * as M from '../world/math.js';

const PA = window.PA, {fmt} = M, id = s => document.getElementById(s), MAX = LIMIT, MIN = 1000000;
const many = (n, one, more = one + 's') => `${fmt(n)} ${n === 1 ? one : more}`;
const typed = text => { const t = String(text).trim().replace(/[\s,_#]/g, ''); return /^\d{1,9}$/.test(t) ? +t : -1; };
const EXPLAIN = ['Five strands have a built-in obstruction. On each of them, adding 58 always gives a multiple of 5 or 7.', 'Only three of the eight strands remain. Each gold point now represents five primes.', 'The small factors 5 and 7 are gone. The three remaining strands still contain composite values at +58.', 'The sieve now excludes 11 as a factor of p + 58. Compare the surviving count with the previous step.', 'Every surviving p + 58 avoids the primes through 13. Many still have a larger factor.', 'Pick any point. Its value at +58 has a factor of 5 or 7, so it cannot be a fifth prime.'];
const TAGGED = ['All 12,288 lines avoid column 58, and the majority is right on all 32,768 rows.', 'This packing is just as full, but it only works without column 58. Extended that far, the 4,096 orange lines hit the protected region. The majority is wrong on 8,192 rows.', 'The rule changes on one row in four within each block. There are 2,048 fewer lines, and the majority is wrong on 8,192 rows.', 'As many lines fit as in packing A, yet the majority is wrong on 12,288 rows. The arrangement of the lines matters.'];
const COMPARE = ['Remove 58', 'Protect 58', 'Packing B', 'Packing A'];
const link = h => PA.address(h);
const redraw = () => A.request();

// ==== Every set, one by one. Filter, limit and selection follow the old first view.
const sets = {
  filter: 0, limit: MAX, p: -1, used: false, cache: null, s: null,
  list() { const k = this.filter + '/' + this.limit; if (this.cache?.k !== k) { const out = []; for (let i = 0; i < D.N && D.p[i] <= this.limit; i++) if (FILTERS[this.filter](D.f[i])) out.push(i); this.cache = {k, out}; } return this.cache.out; },
  // The selected set stays if it is shown. Otherwise the last one shown takes its place, as on the old page.
  settle() { const l = this.list(), i = indexOf(this.p); if (!l.length) { this.p = -1; return; } if (i < 0 || D.p[i] > this.limit || !FILTERS[this.filter](D.f[i])) this.p = D.p[l.at(-1)]; },
  get i() { return indexOf(this.p); },
  set(change, {quiet = false, said = ''} = {}) {
    Object.assign(this, change); this.settle(); if (!quiet) { this.used = true; this.link(); } write(id('find-bad'), ''); write(id('said'), said); this.show(); this.picture();
  },
  picture(ms) { const s = this.s; if (s) { s.choose({filter: this.filter, limit: this.limit, sel: this.i}, ms); redraw(); } },
  link() { link(`#strands/${this.filter}/${this.p}/${this.limit}`); },
  shift(d) { const l = this.list(); if (!l.length) return; const k = l.indexOf(this.i); this.set({p: D.p[l[(k + d + l.length) % l.length]]}); },
  surprise() { const l = this.list(); if (l.length) this.set({p: D.p[l[Math.floor(Math.random() * l.length)]]}); },
  // A set number, or a larger starting prime, or any larger number up to 100 million.
  enter() {
    const box = id('number'), x = typed(box.value); let i = -1, said = '';
    if (x >= 1 && x <= MAX) i = x <= D.N ? x - 1 : indexOf(x);
    if (x < 1 || x > MAX) { write(id('said'), ''); write(id('find-bad'), `Enter a set number from 1 to ${fmt(D.N)}, or a larger p up to 100,000,000.`); box.select(); return; }
    if (i < 0) { const j = after(x), why = x === 1 ? '1 is not prime' : !isPrime(x) ? `${fmt(x)} = ${product(x)}` : [64, 70, 82].map(h => x + h).filter(v => !isPrime(v)).map(v => `${fmt(v)} = ${product(v)}`)[0] ?? ''; said = `No set starts at ${fmt(x)}${why ? `: ${why}` : ''}.${j < D.N ? ` The next one starts at ${fmt(D.p[j])}.` : ''}`; i = j < D.N ? j : D.N - 1; }
    const shown = D.p[i] <= this.limit && FILTERS[this.filter](D.f[i]); box.blur(); this.set(shown ? {p: D.p[i]} : {p: D.p[i], filter: 0, limit: MAX}, {said});
  },
  show() {
    const i = this.i, l = this.list(); id('filter').value = this.filter; write(id('explain'), EXPLAIN[this.filter]);
    write(id('shown'), fmt(l.length)); write(id('fives'), fmt(l.filter(k => !D.f[k]).length)); write(id('limit-text'), `p ≤ ${fmt(this.limit)}`); const r = id('limit'); if (document.activeElement !== r) r.value = this.limit; slide(r, this.limit, MIN, MAX); r.setAttribute('aria-valuetext', fmt(this.limit));
    id('all-limit').disabled = this.limit === MAX; if (i < 0) return; if (document.activeElement !== id('number')) id('number').value = fmt(i + 1);
    const p = D.p[i]; [0, 58, 64, 70, 82].forEach((h, k) => { const row = id('five').rows[k], n = p + h, yes = isPrime(n); write(row.cells[1], fmt(n)); write(row.cells[2], yes ? 'prime' : product(n)); row.className = yes ? (h === 58 ? 'gold' : 'teal') : 'no'; });
    write(id('foot'), `Remainders ${p % 210} · ${p % 11} · ${p % 13} modulo 210, 11 and 13.`); write(id('set-n'), `Set ${fmt(i + 1)} of ${fmt(D.N)}${D.f[i] ? '' : ', all five prime'}`);
    id('mine').disabled = setOf(PA.number) < 0 || setOf(PA.number) === i;
  }
};

// ==== Which remainders occur? Cells modulo 30,030. F 0 is five primes and F 1 four primes, as in the old addresses.
const lattice = {
  F: 0, limit: MAX, key: 27679, used: false, s: null, cache: null,
  get T() { return cells(); },
  pool(F) { return F === 0 ? c => c.fives : c => c.sets; },
  // Cells with at least one set up to the limit, in the order in which they first fill.
  items(F = this.F, limit = this.limit) { const k = F + '/' + limit; if (this.cache?.k !== k) { const l = this.pool(F), out = this.T.list.filter(c => l(c).length && D.p[l(c)[0]] <= limit).sort((a, b) => D.p[l(a)[0]] - D.p[l(b)[0]]); this.cache = {k, out}; } return this.cache.out; },
  settle() { const it = this.items(); if (it.length && !it.some(c => c.key === this.key)) this.key = it.at(-1).key; },
  // The first time the visitor touches a control, the picture's state becomes theirs.
  take() { const s = this.s; if (s && s.scrub !== false) { const m = s.mode; this.F = m.five > .5 ? 0 : 1; this.limit = Math.min(MAX, Math.max(MIN, m.limit)); if (m.sel >= 0) this.key = this.T.list[m.sel].key; else { const it = this.items(); if (it.length) this.key = it.at(-1).key; } } },
  set(change, quiet) { if (!quiet) this.take(); Object.assign(this, change); this.settle(); if (!quiet) { this.used = true; link(`#lattice/${this.F}/${this.key}/${this.limit}`); } this.picture(); this.seen = ''; this.show(this.state); },
  picture() { const s = this.s; if (s) { s.choose({five: this.F === 0 ? 1 : 0, limit: this.limit, sel: this.T.byKey.get(this.key) ?? -1}); redraw(); } },
  get state() { return {F: this.F, limit: this.limit, key: this.key}; },
  last(F) { const c = this.T.list[this.T.last[F]], l = this.pool(F)(c); return {key: c.key, p: D.p[l[0]]}; },
  once() { const one = this.T.list.filter(c => c.fives.length === 1); return one.length === 1 ? {key: one[0].key, p: D.p[one[0].fives[0]]} : null; },
  // The old function jump: the last cell to fill, or the class that occurs only once.
  jump(kind, F = this.F) { if (kind === 'only') { const o = this.once(); if (o) this.set({F: 0, limit: MAX, key: o.key}); return; } const l = this.last(F); this.set({F, limit: l.p, key: l.key}); },
  shift(d) { this.take(); const it = this.items(); if (!it.length) return; const k = it.findIndex(c => c.key === this.key); this.set({key: it[(k + d + it.length) % it.length].key}); },
  surprise() { this.take(); const it = this.items(); if (it.length) this.set({key: it[Math.floor(Math.random() * it.length)].key}); },
  show({F, limit, key}) {
    const k = `${F}/${limit}/${key}`; if (k === this.seen) return; this.seen = k; const it = this.items(F, limit), l = this.pool(F), all = this.T.list.filter(c => F === 1 || c.five).length, count = it.reduce((s, c) => s + l(c).filter(i => D.p[i] <= limit).length, 0), open = all - it.length, last = this.last(F);
    $$('[data-cells]').forEach(b => press(b, +b.dataset.cells === F)); write(id('filled'), `${fmt(it.length)} / ${fmt(all)}`); write(id('groups'), fmt(count));
    write(id('cells-text'), `p ≤ ${fmt(limit)}`); const r = id('cells-limit'); if (document.activeElement !== r) r.value = Math.max(MIN, limit); slide(r, Math.max(MIN, limit), MIN, MAX); r.setAttribute('aria-valuetext', fmt(limit)); id('cells-all').disabled = limit === MAX;
    write(id('cells-say'), open ? `${fmt(open)} admissible ${open === 1 ? 'cell still has' : 'cells still have'} no example. The last empty cell fills at ${fmt(last.p)}.` : `Every admissible cell has appeared. The last one first appeared at ${fmt(last.p)}.`);
    const c = it.find(c => c.key === key) ?? it.at(-1), box = id('cell');
    if (!c) { write(id('cell-name'), 'No cell has an example yet'); for (const e of $$('#cell dd')) write(e, ''); id('first-set').disabled = true; return; }
    const sets = l(c).filter(i => D.p[i] <= limit); write(id('cell-name'), `Class ${fmt(c.key)} · ${c.mod.join(' · ')}`); write(id('cell-first'), fmt(D.p[sets[0]])); write(id('cell-last'), fmt(D.p[sets.at(-1)])); write(id('cell-total'), many(sets.length, 'group')); id('first-set').disabled = false; box.dataset.key = c.key;
  }
};

// ==== Prime tags. Four packings, a sample of layers and one selected line.
const tags = {
  f: 0, showN: 32, sel: 0, used: false, s: null,
  take() { const s = this.s; if (s && s.scrub !== false) { const m = s.mode; this.f = m.k > .5 ? 1 : 0; this.sel = this.f === 1 ? 1 : 0; } },
  set(change, quiet) { if (!quiet) this.take(); Object.assign(this, change); if (!pack(this.f).lines[this.sel]) this.sel = 0; if (!quiet) { this.used = true; link(`#tags/${this.f}/${this.sel}/${this.showN}`); } this.picture(); this.seen = ''; this.show(this.state); },
  picture() { const s = this.s; if (s) { s.choose({f: this.f, showN: this.showN, sel: this.sel}); redraw(); } },
  get state() { return {f: this.f, showN: this.showN, sel: this.sel}; },
  // The old changeFilter: each packing opens on a line that shows its point.
  packing(n) { this.take(); this.set({f: n, sel: n === 1 ? 1 : n === 2 ? 9 : 0}); },
  shift(d) { this.take(); const n = pack(this.f).lines.length; this.set({sel: (this.sel + d + n) % n}); },
  surprise() { this.take(); this.set({sel: Math.floor(Math.random() * pack(this.f).lines.length)}); },
  show({f, showN, sel}) {
    const k = `${f}/${showN}/${sel}`; if (k === this.seen) return; this.seen = k; const P = pack(f), a = P.lines[sel] ?? P.lines[0], drawn = sample(P, showN); drawn.add(a.id);
    $$('[data-pack]').forEach(b => press(b, +b.dataset.pack === f)); write(id('tags-n'), fmt(P.lines.length)); write(id('errors'), fmt(P.errors)); write(id('tags-say'), TAGGED[f]); write(id('compare'), COMPARE[f]);
    write(id('layers-text'), `Sample ${showN} layers`); const r = id('layers'); if (document.activeElement !== r) r.value = showN; slide(r, showN, 4, 128); r.setAttribute('aria-valuetext', `${showN} layers`); id('reset-sample').disabled = showN === 32;
    write(id('drawn'), `${fmt(drawn.size)} lines drawn from ${fmt(P.lines.length)}. The selected line is brighter and carries its prime.`);
    write(id('q'), fmt(a.q)); write(id('r58'), fmt(a.extra)); write(id('r58-is'), a.leak ? 'inside' : 'outside'); id('r58-row').className = a.leak ? 'no' : ''; write(id('r64'), fmt(a.x)); write(id('r70'), fmt(a.y)); write(id('r82'), fmt(a.z));
    write(id('line-foot'), `The row changes by ${fmt(a.y - a.x)} every six columns${a.leak ? '. With the guard, this line would be forbidden.' : ' and falls outside the grid at 58.'}`); write(id('line-name'), `Line ${fmt(a.id)}`);
  }
};

// ==== What each picture says while you scroll
const ladder = (box, k) => [...id(box).children].forEach((e, j) => e.toggleAttribute('data-on', j <= k));
const panels = {
  strands: {made(s) { sets.s = s; sets.picture(0); }},
  sieve: {
    show(s) {
      // The count moves only when a whole column has landed.
      if (!s) return; const k = s.done; if (k === this.k) return; this.k = k; ladder('ladder', k);
      const q = [5, 7, 11, 13], fell = s.size, left = D.N - fell.slice(0, k).reduce((a, b) => a + b, 0); write(id('sieve-out'), k === 0 ? `${fmt(D.N)} sets of four primes` : k < 5 ? `${fmt(q[k - 1])} stops ${fmt(fell[k - 1])}. ${fmt(left)} are left` : `Larger factors stop ${fmt(fell[4])}. ${fmt(left)} are left`);
    }
  },
  clock: {
    show(s) {
      if (!s) return; const k = s.rung; if (k === this.k) return; this.k = k; ladder('rungs', k); const left = [210, ...[2, 3, 5, 7].map(q => clockLeft(q))];
      write(id('clock-out'), k === 0 ? '210 remainders' : k < 5 ? `Avoid ${[2, 3, 5, 7][k - 1]}: ${left[k]} remainders are left` : `Ask for +58: ${OPEN.length} remainders are left`);
    }
  },
  lattice: {
    made(s) { lattice.s = s; if (lattice.used) lattice.picture(); },
    show(s) { if (!s) return; if (s.scrub === false) { lattice.show(lattice.state); return; } const m = s.mode, F = m.five > .5 ? 0 : 1; lattice.show({F, limit: m.limit, key: m.sel >= 0 ? s.cells[m.sel].key : -1}); }
  },
  grid: {
    made(s) { tags.s = s; if (tags.used) tags.picture(); },
    show(s) { if (!s) return; if (s.scrub === false) { tags.show(tags.state); return; } const m = s.mode, f = m.k > .5 ? 1 : 0; tags.show({f, showN: m.showN, sel: m.sel}); }
  }
};
// How many remainders are left once four numbers avoid the primes up to q.
const clockLeft = q => { let n = 0; for (let r = 0; r < 210; r++) { const k = killer(r); if (!k || k > q) n++; } return n; };

const KINDS = {strands: Strands, sieve: Sieve, clock: Clock, lattice: Lattice, grid: Grid};
const A = new Acts({
  make: Object.fromEntries(Object.entries(KINDS).map(([kind, Kind]) => [kind, (world, slot, n) => new Kind(world, slot, n)])), panels,
  tap(i, s, act) {
    if (i < 0) return;
    if (act.id === 'sets' && i < D.N) { sets.set({p: D.p[i]}); A.bubble(s.tell(i)); return true; }
    if (act.kind === 'lattice' && i < D.N) { lattice.set({key: s.cells[s.cellOf[i]].key}); A.bubble(s.tell(i)); return true; }
    if (act.kind === 'grid' && s.pack.lines[i]) { tags.set({sel: i}); A.bubble(s.tell(i)); return true; }
  }
});

// ==== Wiring
const go = (act, at = .42) => { const a = A.list.find(a => a.id === act); if (A.stage) { A.measure(); scrollTo({top: lerp(a.enter, a.leave, at), behavior: 'instant'}); } else a.el.scrollIntoView({behavior: 'instant'}); };
function wire() {
  id('filter').onchange = () => sets.set({filter: +id('filter').value});
  id('find').addEventListener('submit', e => { e.preventDefault(); sets.enter(); });
  id('prev').onclick = () => sets.shift(-1); id('next').onclick = () => sets.shift(1); id('surprise').onclick = () => sets.surprise();
  id('limit').oninput = () => sets.set({limit: +id('limit').value}); id('all-limit').onclick = () => sets.set({limit: MAX});
  id('mine').onclick = () => { const i = setOf(PA.number); if (i >= 0) sets.set({p: D.p[i]}); };
  id('see-cell').onclick = () => { const i = sets.i; if (i < 0) return; lattice.set({F: D.f[i] ? 1 : 0, limit: sets.limit, key: D.p[i] % 30030}); go('lattice', .5); };
  for (const b of $$('[data-cells]')) b.onclick = () => { const F = +b.dataset.cells; lattice.take(); lattice.set({F, key: lattice.last(F).key}); };
  id('cells-limit').oninput = () => lattice.set({limit: +id('cells-limit').value}); id('cells-all').onclick = () => lattice.set({limit: MAX});
  id('last-cell').onclick = () => { lattice.take(); lattice.jump('last'); }; id('only-once').onclick = () => lattice.jump('only');
  id('cell-prev').onclick = () => lattice.shift(-1); id('cell-next').onclick = () => lattice.shift(1);
  id('first-set').onclick = () => { const c = lattice.T.list[lattice.T.byKey.get(+id('cell').dataset.key)]; if (!c) return; const F = lattice.F, l = lattice.pool(F)(c); sets.set({filter: F === 0 ? 1 : 0, limit: lattice.limit, p: D.p[l[0]]}); go('sets', .4); };
  for (const b of $$('[data-pack]')) b.onclick = () => tags.packing(+b.dataset.pack);
  id('compare').onclick = () => { tags.take(); tags.packing(tags.f ^ 1); };
  id('layers').oninput = () => tags.set({showN: +id('layers').value}); id('reset-sample').onclick = () => tags.set({showN: 32});
  id('line-prev').onclick = () => tags.shift(-1); id('line-next').onclick = () => tags.shift(1); id('line-surprise').onclick = () => tags.surprise();
  id('csv-strands').onclick = () => { const rows = sets.list().map(i => { const p = D.p[i]; return [p, p + 58, p + 64, p + 70, p + 82, D.f[i] ? 0 : 1, D.f[i] || '', p % 210, p % 11, p % 13]; }); csv([['p', 'p_plus_58', 'p_plus_64', 'p_plus_70', 'p_plus_82', 'plus_58_is_prime', 'least_factor_if_composite', 'mod210', 'mod11', 'mod13'], ...rows], `prime-atlas-strands-${sets.filter}-${sets.limit}.csv`); };
  id('csv-lattice').onclick = () => { const {F, limit} = lattice, l = lattice.pool(F), rows = lattice.items(F, limit).map(c => { const s = l(c).filter(i => D.p[i] <= limit); return [c.key, ...c.mod, s.length, D.p[s[0]], D.p[s.at(-1)]]; }); csv([['residue_mod30030', 'mod210', 'mod11', 'mod13', 'groups', 'first_prime', 'last_prime'], ...rows], `prime-atlas-lattice-${F}-${limit}.csv`); };
  id('csv-tags').onclick = () => { const P = pack(tags.f); csv([['assigned_prime', 'row64', 'row70', 'row82', 'projected_row58', 'hits_column58', 'low_bits'], ...P.lines.map(a => [a.q, a.x, a.y, a.z, a.extra, +a.leak, a.i])], `prime-atlas-tags-${tags.f}.csv`); };
}
function csv(rows, name) { const a = document.createElement('a'); a.href = URL.createObjectURL(new Blob([rows.map(r => r.join(',')).join('\r\n') + '\r\n'], {type: 'text/csv;charset=utf-8'})); a.download = name; document.body.append(a); a.click(); a.remove(); setTimeout(() => URL.revokeObjectURL(a.href), 15000); }

// ==== Old addresses: #strands/F/ID/LIMIT, #lattice/F/ID/LIMIT, #tags/F/ID/SHOW, #last and #only. Missing or wrong parts fall back as in the old route().
function route(first) {
  const parts = location.hash.slice(1).split('/'), key = parts[0], bare = parts.length === 1;
  if (key === 'last' || key === 'only') { lattice.jump(key, 0); if (lattice.s) lattice.s.scrub = false; then(first, () => go('lattice', .5)); return; }
  const next = ['strands', 'lattice', 'tags'].indexOf(key); if (next < 0 || bare && key === 'lattice') return;
  const [, f, n, limit] = parts, F = Number.isInteger(+f) && +f >= 0 && +f < [6, 2, 4][next] ? +f : 0, ID = Number.isSafeInteger(+n) && +n >= 0 ? +n : undefined;
  if (next === 2) tags.set({f: F, showN: Number.isInteger(+limit) && +limit >= 4 && +limit <= 128 && +limit % 4 === 0 ? +limit : 32, sel: ID ?? (F === 1 ? 1 : 0)}, true);
  else { const L = Number.isInteger(+limit) && +limit >= MIN && +limit <= MAX ? +limit : MAX; if (next === 0) sets.set({filter: F, limit: L, p: ID ?? 93330889}, {quiet: true}); else lattice.set({F, limit: L, key: ID ?? 27679}, true); }
  if (next === 0) sets.used = true; else if (next === 1) { lattice.used = true; if (lattice.s) lattice.s.scrub = false; } else { tags.used = true; if (tags.s) tags.s.scrub = false; }
  then(first, () => go(['sets', 'lattice', 'grid'][next], bare ? 0 : .42));
}
const then = (first, f) => { f(); if (first) requestAnimationFrame(() => { f(); A.request(); }); };

// ==== The sentences about the visitor's number
const words = () => {
  const n = PA.number, i = setOf(n), p = i < 0 ? 0 : D.p[i];
  for (const e of $$('[data-fact]')) write(e, i < 0 ? `Your number is ${fmt(n)}, but the map ends at set ${fmt(D.N)}, which starts at ${fmt(D.p[D.N - 1])}.` : `Set ${fmt(n)} starts at ${fmt(p)}. Adding 64, 70 and 82 gives the primes ${fmt(p + 64)}, ${fmt(p + 70)} and ${fmt(p + 82)}. At +58 it meets ${fmt(p + 58)}, ${D.f[i] ? `a multiple of ${fmt(D.f[i])}` : 'a fifth prime'}.`);
  write(id('sieve-you'), i < 0 ? '' : D.f[i] ? `Set ${fmt(n)} falls into the column of ${fmt(D.f[i])}.` : `Set ${fmt(n)} stays: ${fmt(p + 58)} is prime.`);
  const T = cells(), c = i < 0 ? null : T.list[T.of[i]]; write(id('cells-you'), c ? `Set ${fmt(n)} lies in class ${fmt(c.key)}, with ${many(c.sets.length, 'set')} up to 100 million.` : '');
  if (!sets.used) { const j = i >= 0 ? i : indexOf(93330889); sets.set({p: D.p[j]}, {quiet: true}); } else sets.show();
};

try {
  const answer = await fetch('sets.json'); if (!answer.ok) throw Error(answer.status); read(await answer.json());
  wire(); words(); document.addEventListener('pa:number', words); lattice.show(lattice.state); tags.show(tags.state);
  if (A.start()) A.prepare(); route(true); addEventListener('hashchange', () => route());
} catch (e) { console.error(e); document.documentElement.classList.add('world-off', 'no-data'); }
