// Prime Atlas · The first gap on 16 points. The explorer, the matrix you can change and the sentences beside each picture.
// Scrolling, camera, labels, pausing and stepping inside live in world/acts.js, the pictures in scenes.js.
// Every control computes its answer here and then tells the picture, so the text also works where the picture cannot run.
import {Acts, $$, write, press, slide} from '../world/acts.js';
import {Strings, Lantern, Blocks, Search, Stairs, GAP, FULL16, SAMPLE, STEPS, LOWER, LEFT, MATRICES, PAIRS, SEARCH, free, hits, list, many, members, order, total} from './scenes.js';
import {fewest} from './fewest.js';
import * as M from '../world/math.js';
import * as facts from '../world/facts.js';

const PA = window.PA, {fmt, COUNT, popcount} = M, id = s => document.getElementById(s);
const whole = text => { const t = text.trim().replace(/[\s,_]/g, ''); return /^\d{1,9}$/.test(t) ? +t : null; };

// ==== The 6,911 recorded orders. They arrive when the explorer comes near. The two orders around the gap are always here.
let records = null, asked = null;
const load = () => asked ??= fetch('orders.json').then(r => { if (!r.ok) throw Error('orders.json'); return r.json(); }).then(d => { if (d.format !== 'prime-atlas-ideals-v1' || d.orders.length !== GAP) throw Error('orders.json'); records = d.orders; }).catch(e => { asked = null; throw e; });
const downOf = k => k === GAP ? M.order17 : k === GAP - 1 ? FULL16 : records?.[k - 1] ?? null;

// ==== The explorer. One order, one of its open sets, and two ways of looking at them.
const lab = {
  s: null, P: order(M.order17), rank: GAP, clique: 0, seen: '', job: 0,
  start() {
    id('count-form').addEventListener('submit', e => { e.preventDefault(); this.ask(id('count').value, true); });
    for (const b of $$('[data-k]')) b.onclick = () => this.ask(b.dataset.k === 'mine' ? String(PA.number) : b.dataset.k);
    id('set-form').addEventListener('submit', e => { e.preventDefault(); const q = whole(id('set').value); if (!q || q > this.P.k) { this.bad(`Choose a whole number from 1 to ${fmt(this.P.k)}.`, 'set-bad'); id('set').select(); return; } id('set').blur(); this.go(q); });
    id('set-prev').onclick = () => this.go(this.rank - 1); id('set-next').onclick = () => this.go(this.rank + 1); id('walk').oninput = e => this.go(+e.target.value);
    for (const b of $$('[data-mode]')) b.onclick = () => { this.clique = +b.dataset.mode; this.now(); };
    id('dots').append(...Array.from({length: 17}, (_, j) => { const b = document.createElement('button'); b.type = 'button'; b.textContent = j; b.onclick = () => this.toggle(j); return b; }));
    id('top').onclick = () => { if (this.P.k === GAP) this.build(GAP - 1, Math.min(this.rank, GAP - 1)); else this.build(GAP, GAP); }; this.show();
  },
  now() { this.bad(''); this.s?.bring(this.P.down, this.rank, this.clique); this.show(); A.request(); },
  bad(text, box = 'lab-bad') { for (const b of ['lab-bad', 'set-bad']) write(id(b), b === box ? text : ''); },
  // A count typed by the visitor, or one of the examples.
  async ask(text, typed) {
    const k = whole(text), job = ++this.job; this.bad('');
    if (k === null || k < 2 || k > GAP) {
      this.bad(k > GAP ? `My examples end at 6,911. The theorem makes no claim about ${fmt(k)}.` : k === 1 ? 'Only the empty space has a single open set. Enter a whole number from 2 to 6,911.' : 'Enter a whole number from 2 to 6,911.');
      if (typed) id('count').select(); return;
    }
    if (!downOf(k)) { write(id('lab-said'), 'Loading the examples.'); this.seen = ''; try { await load(); } catch { if (job === this.job) { this.show(); this.bad('The examples could not load. Reload this page or use the examples in the proof files.'); } return; } if (job !== this.job) return; }
    if (typed) id('count').blur(); this.build(k);
  },
  // Large orders open at the whole space, smaller ones at a set in the middle of the list.
  build(k, rank = k >= GAP - 1 ? k : Math.ceil(.62 * k)) { const P = order(downOf(k)); if (P.k !== k) throw Error('Check failed: open sets of the example for ' + k); this.P = P; this.rank = rank; this.now(); },
  go(q) { this.rank = Math.min(this.P.k, Math.max(1, q)); this.now(); },
  toggle(j) { const {P} = this, s = P.sets[this.rank - 1]; this.rank = P.rank(this.clique ? P.flipClique(s, j) : P.flip(s, j)); this.now(); },
  show() {
    const {P, rank, clique} = this, {k} = P, key = `${k}/${rank}/${clique}`; for (const [e, n] of [[id('count'), k], [id('set'), rank]]) if (document.activeElement !== e) e.value = fmt(n);
    if (key === this.seen) return; this.seen = key;
    const S = P.sets[rank - 1], Q = P.cliques[rank - 1], n = popcount(S), q = members(Q), top = k === GAP && S >> 16 & 1, name = clique ? 'Clique' : 'Open set';
    write(id('set-label'), `${name}, from 1 to ${fmt(k)}`); const bar = id('walk'); bar.max = k; bar.value = rank; slide(bar, rank, 1, k); bar.setAttribute('aria-valuetext', `${name} ${fmt(rank)} of ${fmt(k)}`);
    id('set-prev').disabled = rank === 1; id('set-next').disabled = rank === k; for (const b of $$('[data-mode]')) press(b, +b.dataset.mode === clique);
    write(id('top'), k === GAP ? 'Remove top point' : k === GAP - 1 ? 'Add top point' : 'See the first gap');
    write(id('lab-size'), `${many(P.n, 'point')} in this example`); write(id('key-top'), clique ? 'In clique' : 'Maximal'); write(id('key-out'), clique ? 'Outside clique' : 'Outside set'); id('key-in').hidden = !!clique;
    [...id('dots').children].forEach((b, j) => { const gold = Q >> j & 1, on = clique ? gold : S >> j & 1; b.hidden = j >= P.n; b.className = gold ? 'gold' : on ? 'teal' : ''; press(b, !!on); b.setAttribute('aria-label', `Point ${j}${gold && !clique ? ', maximal' : ''}`); });
    write(id('lab-key'), clique ? 'Each light is one clique. A point in the clique moves it one step up and toward that point.' : 'Each light is one open set. A point in the set moves it one step up and toward that point.');
    write(id('lab-said'), !n ? `The empty ${clique ? 'clique' : 'set'} counts once.` : clique ? top ? 'The new point has no neighbor. It adds one clique, itself.' : q.length === 1 ? `The singleton clique contains point ${q[0]}.` : `These ${q.length} points form a clique. Every pair is joined.` : top ? 'Only the full set contains the new point, labeled 16.' : `${many(n, 'point')} selected, ${q.length} maximal.`);
    write(id('lab-help'), clique ? 'Select a point to add or remove it. Any incompatible points drop out.' : 'Select a point to include it and everything below it, or remove it and everything above it.');
    write(id('lab-least'), `${k === GAP ? 'The' : 'By Rafael Ayala’s data, the'} smallest topology with ${fmt(k)} open ${k === 1 ? 'set' : 'sets'} needs ${many(fewest(k), 'point')}.` + (P.n === fewest(k) ? '' : ` This example uses ${many(P.n, 'point')}.`));
  }
};

// ==== From 6,910 to 6,911: the matrix of the five added points. While you scroll, the picture counts. After the first change, the total is yours.
const grid = {
  s: null, seen: '', own: false, D: [...LOWER], top: false,
  start() {
    id('grid').append(...Array.from({length: 5}, (_, i) => {
      const row = document.createElement('div'), name = document.createElement('span'); row.setAttribute('role', 'group'); row.setAttribute('aria-label', `Points below point ${i + 11}`); name.textContent = i + 11; name.setAttribute('aria-hidden', 'true');
      row.append(name, ...Array.from({length: 11}, (_, j) => { const b = document.createElement('button'); b.type = 'button'; b.textContent = j; b.setAttribute('aria-label', `Point ${j} below point ${i + 11}`); b.onclick = () => this.set(this.D.map((d, q) => q === i ? d ^ 1 << j : d)); return b; })); return row;
    }));
    id('grid-back').onclick = () => this.set([...LOWER], false); id('grid-top').onclick = () => this.set(this.D, !this.capped); this.show();
  },
  get capped() { return this.own ? this.top : this.s?.crowned > .5; },
  set(D, top = this.capped) { this.top = top; this.own = true; this.D = D; this.s?.change(D, top); this.show(); A.request(); },
  reset() { this.own = false; this.D = [...LOWER]; this.show(); },
  show() {
    const {s, own, D, capped} = this, c = own || !s ? total(D) + (capped ? 1 : 0) : s.counted, S = own || !s ? -1 : s.current, key = `${D.join()}/${own}/${capped}/${c}/${S}`; if (key === this.seen) return; this.seen = key;
    [...id('grid').children].forEach((row, i) => [...row.querySelectorAll('button')].forEach((b, j) => press(b, !!(D[i] >> j & 1)))); const d = c - GAP, r = S < 0 ? 0 : free(D, S), thin = own && s?.per > 1 ? ` One light now stands for up to ${s.per} open sets.` : '';
    write(id('sum'), own || !s ? `${fmt(c)} open sets on ${capped ? 17 : 16} points` : `${many(c, 'open set')} counted`);
    write(id('sum-said'), own || !s ? (d ? `${fmt(Math.abs(d))} ${d > 0 ? 'more' : 'fewer'} than 6,911.` : 'The greatest point adds only the whole space.') + thin
      : c === GAP ? 'The greatest point adds only the whole space.' : c === GAP - 1 ? 'Point 15 is above nothing, so it doubles the first 3,455.' : S >= 0 && S < 16 ? `With ${S ? list(members(S).map(j => j + 11)) : 'none of the five'} chosen, ${many(r, 'point')} ${r === 1 ? 'is' : 'are'} free: ${many(2 ** r, 'open set')}.` : c ? 'These are the open sets without point 15.' : 'Each block is one choice of the five added points.');
    write(id('grid-top'), capped ? 'Remove top point' : 'Add top point');
  }
};

// ==== Why 16 points fall short
const halls = {
  only: -1,
  start() { id('halls').append(...SEARCH.map((h, z) => { const b = document.createElement('button'); b.type = 'button'; b.className = 'pa-btn'; b.innerHTML = `<i>t</i> = ${h.t}`; b.onclick = () => { this.only = z === this.only ? -1 : z; this.say(); A.request(); }; return b; })); this.say(); this.show(null); },
  say() {
    const z = this.only, h = SEARCH[z]; [...id('halls').children].forEach((b, i) => press(b, i === z));
    write(id('halls-said'), z < 0 ? 'Choose t to see its share of the search.' : h.upper ? `${fmt(h.all)} matrices. ${fmt(h.upper)} pass the upper-bound test and ${fmt(h.exact)} the sum test. They give ${fmt(h.pairs)} pairs.` : `${fmt(h.all)} matrices. None passes the upper-bound test.`);
  },
  show(s) {
    if (s && s.only !== this.only) { s.only = this.only; s.dirty = true; A.request(); } const g = s?.stage ?? 4;
    write(id('search-out'), g < 2 ? `${fmt(MATRICES)} matrices` : g < 3 ? `${fmt(LEFT[0])} pass the upper-bound test` : g < 4 ? `${fmt(LEFT[1])} pass the sum test, ${fmt(PAIRS)} pairs remain` : `${hits(GAP - 1)}\u00a0pairs\u00a0give\u00a06,910, ${hits(GAP + 1)}\u00a0give\u00a06,912, none\u00a0gives\u00a06,911`);
    write(id('search-key'), g < 4 ? 'One light stands for about 117 matrices with similar upper bounds on the number of independent sets. Its height shows this bound. The gold level is 6,911.' : 'Now one light is one pair, and each count has its own floor. These are the pairs that come within 7 of 6,911.');
  }
};

// ==== When you need one more point
const stairs = {
  s: null, m: null, seen: '',
  start() { id('climb').oninput = e => { this.m = +e.target.value; this.s?.climb(this.m); this.show(); A.request(); }; this.show(); },
  show() {
    const m = this.m ?? this.s?.level ?? 17; if (m === this.seen) return; this.seen = m; const all = STEPS[m], bar = id('climb'); bar.value = m; slide(bar, m, 0, 17); bar.setAttribute('aria-valuetext', many(m, 'point'));
    write(id('stairs-out'), m ? `${fmt(all[0])} is the first count that needs ${many(m, 'point')}` : 'One open set needs no points');
    write(id('stairs-said'), m === 17 ? '17 points: this step ends at 6,911, and nothing is drawn beyond it.' : `${many(m, 'point')}: ${many(all.length, 'count')}${all.length > 1 ? `, from ${fmt(all[0])} to ${fmt(all.at(-1))}` : ''}.`);
  }
};

// ==== One order, two lists. The same open set as in the picture, in words.
const two = {
  start() { for (const b of $$('[data-two]')) b.onclick = () => { const s = A.scenes.order; if (s) { s.turnTo(s.rank, +b.dataset.two); A.request(); } else this.say(+b.dataset.two); }; },
  say(clique, back = false, P = order(FULL16), rank = P.rank(P.close(SAMPLE))) {
    const q = members(P.cliques[rank - 1]), n = popcount(P.sets[rank - 1]), one = q.length === 1; for (const b of $$('[data-two]')) press(b, +b.dataset.two === clique);
    write(id('two-key'), clique ? 'Gold points form the clique. Switching back to the order recovers the open set by taking those points and everything below them.' : 'Each open set contains everything below its points. The gold points are maximal in this set. Switch to the clique graph to see how they fit together.');
    write(id('two-out'), !n ? `The empty ${clique ? 'clique' : 'set'} counts once.` : clique ? one ? `Point ${q[0]} is a clique by itself, number ${fmt(rank)} of ${fmt(P.k)}.` : `The maximal points ${list(q)} are pairwise joined. This is clique ${fmt(rank)} of ${fmt(P.k)}.`
      : back ? `Take ${list(q)} and everything below ${one ? 'it' : 'them'}, and the open set is back.` : `Open set ${fmt(rank)} of ${fmt(P.k)}: ${many(n, 'point')}, of which ${list(q)} ${one ? 'is' : 'are'} maximal.`);
  }
};

const panels = {
  strings: { show(s) { if (s) write(id('open-out'), s.crown > .5 ? '6,911 needs a seventeenth point' : '6,911 is missing from both lists'); } },
  order: {
    made(s) { lab.s = s; s.bring(lab.P.down, lab.rank, lab.clique); },
    show(s, act) {
      if (!s || act.variant === 'lab') return; const key = `${s.want}/${s.rank}/${act.p > .5}`; if (s.said !== key) { s.said = key; two.say(s.want, act.p > .5, s.P, s.rank); }
    }
  },
  blocks: { made(s) { grid.s = s; }, show() { grid.show(); }, leave() { grid.reset(); } },
  search: { show(s) { if (s) halls.show(s); }, leave() { halls.only = -1; halls.say(); } },
  stairs: { made(s) { stairs.s = s; }, show() { stairs.show(); }, leave() { stairs.m = null; } }
};

const KINDS = {strings: Strings, order: Lantern, blocks: Blocks, search: Search, stairs: Stairs};
let eye = '';
const A = new Acts({
  make: Object.fromEntries(Object.entries(KINDS).map(([kind, Kind]) => [kind, (world, slot, n) => new Kind(world, slot, n)])), panels,
  // The scenes thin out their labels with the camera of the last frame, so one more frame follows every movement.
  after() { const {view, turn, zoom} = A.stage, key = [...Object.values(view), turn.yaw, turn.pitch, zoom, innerWidth, innerHeight].map(v => v.toFixed(4)).join(); if (key !== eye) { eye = key; A.request(); } },
  // Select a point to switch it. In the explorer, a small light brings its open set forward.
  tap(i, s, act) {
    if (i < 0 || act.kind !== 'order') return; const j = i - COUNT;
    if (act.variant === 'lab') { if (j >= 0) lab.toggle(j); else lab.go(i); } else if (j >= 0) s.turnTo(s.P.rank(s.want ? s.P.flipClique(s.set, j) : s.P.flip(s.set, j)), s.want); else return;
    A.bubble(s.tell(i)); A.request(); return true;
  }
});
const words = () => {
  const n = PA.number; for (const e of $$('[data-fact]')) write(e, facts.theFirst(n));
  write(id('stairs-you'), n > GAP ? `${fmt(n)} lies beyond the first gap, where the theorem makes no claim.` : n === 1 ? 'One open set needs no points at all.' : `${fmt(n)} open sets need at least ${many(fewest(n), 'point')}.`);
};
document.addEventListener('pa:number', words); words(); lab.start(); grid.start(); halls.start(); stairs.start(); two.start();
if (A.start()) A.prepare(); else two.say(0);
// The examples are fetched shortly before the explorer comes into view, never before the first picture.
new IntersectionObserver((e, o) => { if (e.some(x => x.isIntersecting)) { o.disconnect(); load().catch(() => {}); } }, {rootMargin: '30% 0px'}).observe(id('explore'));
