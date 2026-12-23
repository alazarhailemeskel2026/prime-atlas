// Prime Atlas · Research Engine. The controls and the sentences beside each picture.
// Scrolling, camera, labels, pausing and stepping inside live in world/acts.js, the pictures in scenes.js.
import {Acts, $, $$, write, press, slide, lerp} from '../world/acts.js';
import {D, Histories, LAST, Losses, PIPES, Pipes, SIEVE, Traces, Web, cellOf, leftAfter, read} from './scenes.js';
import * as M from '../world/math.js';

const PA = window.PA, {COUNT, SITES, fmt, pop} = M, id = s => document.getElementById(s), ALL = [...SITES, 90, 100];
const list = a => a.length < 2 ? a.join('') : a.slice(0, -1).join(', ') + ' and ' + a.at(-1), number = text => { const t = text.trim().replace(/[\s,_#]/g, ''); return /^\d{1,8}$/.test(t) ? +t : -1; };

// ==== Exact on this range of numbers (Sorenson and Webster, Theorem 1.1).
const BASES = [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n];
function prime(n) {
  if (n < 2n) return false; if (n >= 318665857834031151167461n) throw RangeError('Outside the verified range');
  for (const a of BASES) if (n % a === 0n) return a === n;
  let d = n - 1n, s = 0; while (!(d & 1n)) { d >>= 1n; s++; }
  outer: for (const a of BASES) {
    let x = 1n, v = a; for (let e = d; e; e >>= 1n) { if (e & 1n) x = x * v % n; v = v * v % n; }
    if (x === 1n || x === n - 1n) continue; for (let j = 1; j < s; j++) { x = x * x % n; if (x === n - 1n) continue outer; } return false;
  }
  return true;
}

// ==== Inspect a history
const lab = {
  s: null, m: PA.number % COUNT, filter: 0, used: false,
  bad(text) { write(id('bad'), text); }, say(text) { write(id('outcome'), text); },
  choose(m, quiet) {
    this.m = m; this.bad(''); this.say(''); if (!quiet) this.used = true; if (this.filter && D.ends[m] !== this.filter) this.show(0); const s = this.s; if (s) { s.follow = !this.used; s.choose(m); } this.paint(); if (!quiet) this.link(); A.request();
  },
  link() { PA.address('#cube/' + this.m); },
  paint() {
    const {m} = this, bits = M.word(m), k = D.ends[m]; if (document.activeElement !== id('prefix')) id('prefix').value = fmt(m);
    [...id('bits').children].forEach((b, j) => { const on = bits[j] === '1', d = SITES[j]; write(b.firstChild, bits[j]); press(b, on); b.setAttribute('aria-label', `Offset +${d} is ${on ? 'prime' : 'composite'}. Switch it.`); });
    [...id('witness').tBodies[0].rows].forEach((row, i) => {
      const a = i >> 1, b = i & 1, p = D.starts[m | a << 14 | b << 15], [, start, x, y] = row.cells; row.className = p === null ? 'none' : ''; write(start, p === null ? 'not observed so far' : fmt(p));
      for (const [cell, d, on] of [[x, 90n, a], [y, 100n, b]]) { write(cell, p === null ? '' : fmt(p + d)); cell.className = p === null ? '' : on ? 'prime' : 'comp'; cell.title = p === null ? '' : `p + ${d} is ${on ? 'prime' : 'composite'}`; }
    });
    write(id('spot'), `Grid point (${cellOf(m).join(', ')}) · ${k} of 4 endings observed`);
  },
  show(f) { this.filter = f; $$('[data-filter]').forEach(b => press(b, +b.dataset.filter === f)); if (this.s) { this.s.filter = f; this.s.dirty = true; } A.request(); },
  shuffle() { const f = this.filter, pool = []; for (let m = 0; m < COUNT; m++) if (m !== this.m && (!f || D.ends[m] === f)) pool.push(m); this.choose(pool[Math.floor(Math.random() * pool.length)]); },
  enter() { const m = number(id('prefix').value); if (m < 0 || m >= COUNT) { this.bad('Enter a history ID from 0 to 16,383.'); id('prefix').select(); return; } id('prefix').blur(); this.choose(m); },
  // Tests every integer from p to p + 100 for each observed ending.
  verify() {
    let count = 0, ok = true; for (let w = this.m; w < 65536; w += COUNT) { const p = D.starts[w]; if (p === null) continue; if (p % 210n !== 109n) ok = false; for (let j = 0; j <= 100; j++) { const bit = ALL.indexOf(j); if (prime(p + BigInt(j)) !== (!j || bit >= 0 && !!(w >> bit & 1))) ok = false; count++; } }
    this.say(ok ? `All ${count} positions match across ${D.ends[this.m]} windows.` : 'The example failed a check. Reload the data.');
  }
};

// ==== One of several texts, chosen by a button, a bar in the picture, or scrolling
function chooser(box, key, find) {
  const keys = $$(`#${box} [data-pick]`).map(b => b.dataset.pick), stack = $$(`#${box} .stack>*`); let now = '';
  return {
    keys, get now() { return now; },
    show(k) { if (k === now || !keys.includes(k)) return; now = k; $$(`#${box} [data-pick]`).forEach(b => press(b, b.dataset.pick === k)); for (const e of stack) e.classList.toggle('on', e.dataset[key] === k); },
    wire(kind) {
      // A link that has the focus keeps its row, also while the page moves to this picture.
      $(`#${box} .stack`).addEventListener('focusin', e => { const k = e.target.closest('article')?.dataset[key], s = A.scenes[kind]; if (!k) return; if (s) { s.scrub = false; s.pick(find(k)); } this.show(k); A.request(); });
      $$(`#${box} [data-pick]`).forEach(b => b.onclick = () => { const s = A.scenes[kind]; if (s) { s.scrub = false; s.pick(find(b.dataset.pick)); } this.show(b.dataset.pick); if (key === 'lab') PA.address('#labs/' + b.dataset.pick); A.request(); }); }
  };
}
const labs = chooser('labs', 'lab', k => D.snap.labs.findIndex(l => l.lab === k)), rules = chooser('learning', 'rule', k => D.snap.learning.streams.findIndex(l => l.lab === k));

// ==== The graph
const web = {
  s: null, go(k) { const s = this.s; if (!s) return; s.scrub = false; s.pick(k); write(id('graph-bad'), ''); PA.address('#graph/' + s.rank); A.request(); },
  enter() { const s = this.s, k = number(id('graphNumber').value); if (!s) return; if (k < 1 || k > s.total) { write(id('graph-bad'), `Choose a whole number from 1 to ${fmt(s.total)}.`); id('graphNumber').select(); return; } id('graphNumber').blur(); this.go(k); },
  show() {
    const s = this.s; if (!s || s.rank === this.seen) return; this.seen = s.rank; const box = id('graphNumber'), bar = id('graph-bar'); if (document.activeElement !== box) box.value = fmt(s.rank); bar.value = s.rank; slide(bar, s.rank, 1, s.total); id('graphPrev').disabled = s.rank === 1; id('graphNext').disabled = s.rank === s.total;
    const v = s.verify(), [l, r] = s.sides(); write(id('inside'), v.inside); write(id('touched'), `${v.touched} of ${v.out}`); write(id('left-side'), l.join(', ') || 'none'); write(id('right-side'), r.map(v => v + '′').join(', ') || 'none'); write(id('graph-size'), `${v.size} vertices in this set`); id('graph').classList.toggle('failed', !v.ok);
  }
};

// ==== The candidates 17,737 + 2y²
const pipes = {
  s: null, go(y) { const s = this.s; if (!s) return; s.pick(y); this.seen = ''; A.request(); },
  show(s) {
    const k = s.done, key = k + '/' + s.sel; if (key === this.seen) return; this.seen = key; const q = PIPES[s.sel - 1], left = leftAfter(k); id('candidate').value = s.sel; slide(id('candidate'), s.sel, 1, LAST);
    write(id('sieve'), !k ? `${LAST} candidates` : k < SIEVE.length ? `Tried ${list(SIEVE.slice(0, k))}: ${left} left` : `Tried ${list(SIEVE)}: only ${fmt(PIPES.at(-1).n)} left`);
    write(id('factor'), `y = ${q.y} · ${fmt(q.n)} ${q.prime ? 'is prime' : `= ${fmt(q.d)} × ${fmt(q.n / q.d)}`}`);
  }
};

const column = k => { const n = [0, 0, 0, 0, 0]; for (let m = 0; m < COUNT; m++) if (pop[m] === k) n[D.ends[m]]++; return n; };
const few = {k: -1, show(k) { if (k === this.k) return; this.k = k; const n = column(k), all = n[2] + n[3] + n[4], parts = [4, 3, 2].filter(e => n[e]).map(e => `${fmt(n[e])} with ${['', '', 'two', 'three', 'all four'][e]}`); write(id('few-out'), `${k} ${k === 1 ? 'prime' : 'primes'}: ${fmt(all)} ${all === 1 ? 'history' : 'histories'}, ${list(parts)}`); }};

const panels = {
  cube: {made(s) { lab.s = s; s.filter = lab.filter; if (lab.used) { s.follow = false; s.choose(lab.m); } }, show(s, act) { if (s && act.variant === 'few' && !few.held) few.show(pop[s.n % COUNT]); }, leave(s, act) { if (act.variant === 'few') few.held = false; }},
  steps: {show(s) { if (s && s.sel >= 0) labs.show(D.snap.labs[s.sel].lab); }},
  loss: {show(s) { if (s) rules.show(D.snap.learning.streams[s.sel].lab); }},
  web: {made(s) { web.s = s; }, show(s) { if (s) web.show(); }},
  pipes: {made(s) { pipes.s = s; }, show(s) { if (s) pipes.show(s); }}
};
const KINDS = {cube: Histories, steps: Traces, loss: Losses, web: Web, pipes: Pipes};
const A = new Acts({
  make: Object.fromEntries(Object.entries(KINDS).map(([kind, Kind]) => [kind, (world, slot, n) => new Kind(world, slot, n)])), panels,
  // The history chosen at the switches stays there. Everywhere else the cube shows yours.
  arrive(act) { const s = A.scenes.cube; if (s && act.variant === 'lab') { s.follow = !lab.used; s.choose(lab.used ? lab.m : s.n % COUNT); } else if (s) s.follow = true; },
  tap(i, s, act) {
    if (i < 0) return;
    if (act.variant === 'lab') { if (i < COUNT) lab.choose(i); A.bubble(s.tell(i)); return true; }
    if (act.variant === 'few') { few.held = true; few.show(pop[i % COUNT]); return; }
    if (act.kind === 'steps') { const r = s.rowAt(i); if (r >= 0) { s.scrub = false; s.pick(r); PA.address('#labs/' + D.snap.labs[r].lab); } A.bubble(s.tell(i)); return true; }
    if (act.kind === 'loss') { const j = s.streamAt(i); if (j >= 0) { s.scrub = false; s.pick(j); } A.bubble(s.tell(i)); return true; }
    if (act.kind === 'pipes') { const y = s.pipeAt(i); if (y) pipes.go(y); A.bubble(s.tell(i)); return true; }
  }
});

// ==== Wiring
id('bits').append(...SITES.map((d, j) => { const b = document.createElement('button'), s = document.createElement('small'); b.type = 'button'; b.dataset.bit = j; s.textContent = '+' + d; b.append(document.createElement('span'), s); b.onclick = () => lab.choose(lab.m ^ 1 << j); return b; }));
const jump = act => { const a = A.list.find(a => a.id === act); if (A.stage) scrollTo({top: lerp(a.enter, a.leave, .4), behavior: 'instant'}); else a.el.scrollIntoView({behavior: 'instant'}); };
function wire() {
  id('choose').addEventListener('submit', e => { e.preventDefault(); lab.enter(); }); id('prev').onclick = () => lab.choose((lab.m + COUNT - 1) % COUNT); id('next').onclick = () => lab.choose((lab.m + 1) % COUNT); id('shuffle').onclick = () => lab.shuffle(); id('mine').onclick = () => lab.choose(PA.number % COUNT);
  for (const b of $$('[data-set]')) b.onclick = () => { lab.choose(+b.dataset.set); if (!b.closest('#cube')) jump('cube'); };
  for (const b of $$('[data-filter]')) b.onclick = () => { const f = +b.dataset.filter; lab.show(f); if (f && D.ends[lab.m] !== f) lab.shuffle(); };
  id('verify').onclick = () => lab.verify(); labs.wire('steps'); rules.wire('loss');
  id('graphForm').addEventListener('submit', e => { e.preventDefault(); web.enter(); }); id('graphPrev').onclick = () => web.go(web.s?.rank - 1); id('graphNext').onclick = () => web.go(web.s?.rank + 1); id('graphRandom').onclick = () => web.go(1 + Math.floor(Math.random() * web.s?.total)); id('graph-bar').oninput = () => web.go(+id('graph-bar').value); id('graph-mine').onclick = () => web.go(PA.number); id('graph-middle').onclick = () => web.go(500002);
  id('candidate').oninput = () => pipes.go(+id('candidate').value);
}
// Addresses of the earlier page: #cube/2048, #labs/windows, #graph/500002
function address(first) {
  const [route, part] = location.hash.slice(1).split('/'); if (!part) return; let act = '';
  if (route === 'cube' && /^\d{1,5}$/.test(part)) { act = route; if (+part < COUNT) { lab.used = true; lab.choose(+part, true); } }
  else if (route === 'labs' && labs.keys.includes(part)) { act = route; const s = A.stage && A.scene('steps'); labs.show(part); if (s) { s.scrub = false; s.pick(D.snap.labs.findIndex(l => l.lab === part)); } }
  else if (route === 'graph' && /^\d{1,7}$/.test(part)) { act = route; const s = A.stage && A.scene('web'); if (s && +part >= 1 && +part <= s.total) { s.scrub = false; s.pick(+part); } }
  if (!act) return; const go = () => { jump(act); A.request(); }; go(); if (first) requestAnimationFrame(go);
}
const words = () => {
  const m = PA.number % COUNT, k = D.ends[m], p = pop[m]; for (const e of $$('[data-fact]')) write(e, `Your number is history #${fmt(m)}. ${k === 4 ? 'All four of its endings have' : `${k === 2 ? 'Two' : 'Three'} of its four endings have`} been observed so far.`);
  for (const e of $$('[data-few]')) write(e, `History #${fmt(m)} has ${p === 0 ? 'no primes' : p === 1 ? 'one prime' : p + ' primes'} and ${k === 4 ? 'all four' : k === 3 ? 'three' : 'two'} endings so far.`); if (!lab.used) lab.choose(m, true);
};

try {
  const [snap, table] = await Promise.all(['snapshot.json', 'windows.tsv'].map(f => fetch(f).then(r => { if (!r.ok) throw Error(r.status); return r.text(); }))); read(JSON.parse(snap), table);
  wire(); labs.show(labs.keys[0]); rules.show(rules.keys[0]); words(); document.addEventListener('pa:number', words); if (A.start()) A.prepare(); address(true); addEventListener('hashchange', () => address());
} catch (e) { console.error(e); document.documentElement.classList.add('world-off', 'no-data'); }
