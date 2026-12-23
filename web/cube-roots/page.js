// Prime Atlas · Cube roots in ring class fields. The dial workbench and the sentences beside each picture.
// Scrolling, camera, labels, pausing and stepping inside live in world/acts.js, the pictures in scenes.js.
import {Acts, $$, write, html, press, slide} from '../world/acts.js';
import {Dial} from '../world/scenes.js';
import {Clock, Tree, Fields, Rooms, Wall, PAIR, CHOICES, RINGS, FIELDS, data, sorted, judge, g, v3, sup, totals} from './scenes.js';
import * as M from '../world/math.js';
import * as facts from '../world/facts.js';

const PA = window.PA, {fmt, mod, COUNT} = M, id = s => document.getElementById(s);
const Mi = k => `<i>M</i><sub>${k}</sub>`, pow3 = k => k ? `3<sup>${k}</sup>` : '1', big = s => s.replace(/^./, c => c.toUpperCase());
const NUMBER = ['no', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine'], word = k => NUMBER[k] ?? fmt(k);
const poly = (n, s) => '<i>T</i>³' + (n ? ` ${n < 0 ? '+' : '−'} ${fmt(Math.abs(3 * n))}<i>T</i>` : '') + (s ? ` ${s > 0 ? '−' : '+'} ${fmt(Math.abs(s))}` : '');

// ==== The workbench: choose u, turn T, and read what Theorems A, B and C say about u
const NOTES = [
  'The first two examples have the same norm and the same trace modulo 9. Changing the trace modulo 27 changes the answer.',
  'Compared with the next example, the trace is the same modulo 27 and the norm root is the same modulo 3. The norm root modulo 9 separates them.',
  'The previous example has the same trace modulo 27. Changing n from −8 to −2 changes the answer.',
  'Conjecture 7.4 assumes a norm prime to 3. Here the norm is −27. Extending the published table would predict inclusion incorrectly.',
  'The factor 3 in c combines with a second 3 from the failed congruence. The first successful index is 9.',
  'The congruence has a solution. The odd part of c is 5, so every multiple of 5 works.'
];
const CAPTION = {featured: 'Six featured examples from 1,143 noncubes.', all: '1,143 noncubes across all sampled fields.', table: '47 cases beyond the original norm restriction where the table and cubic disagree.'};
const fold = t => t.toLowerCase().replace(/sqrt|v(?=\d)/g, '√').replace(/[−–]/g, '-').replace(/[\s,]/g, '');
// d = 17, s = 218 and n = −8 look for that coefficient. A plain number looks for d or s. Anything else is part of the number itself.
function search(text) {
  const t = fold(text), R = sorted(); let m;
  if ((m = t.match(/^([dsn])=?(-?\d+)$/))) return R.filter(r => r[m[1]] === +m[2]);
  if (/^-?\d+$/.test(t)) return R.filter(r => r.d === +t || r.s === +t);
  return R.filter(r => fold(r.name).includes(t));
}
// A norm root n and a trace s typed by the visitor. Returns the input u = (s + h√d)/2, or the reason it can't be used.
export function own(nText, sText) {
  const clean = t => String(t).trim().replace(/[\s,_]/g, '').replace(/[−–]/g, '-'), a = clean(nText), b = clean(sText);
  if (!/^-?\d{1,7}$/.test(a) || !/^-?\d{1,7}$/.test(b)) return {bad: 'Enter whole numbers, for example n = −8 and s = 218.'};
  const n = +a, s = +b;
  if (Math.abs(n) > 10000 || Math.abs(s) > 1000000) return {bad: 'Choose n from −10,000 to 10,000 and s from −1,000,000 to 1,000,000.'};
  if (n === 0) return {bad: 'n can’t be 0, since a nonzero u has a nonzero norm n³.'};
  const D = s * s - 4 * n ** 3;
  if (D < 0) return {bad: `Here s² − 4n³ = ${fmt(D)} is negative, so u would not be real. Choose a larger s or a smaller n.`};
  const r = Math.round(Math.sqrt(D)); if (r * r === D) return {bad: `Here s² − 4n³ = ${fmt(D)} is a square, so u = ${fmt((s + r) / 2)} is a rational integer, not in a real quadratic field.`};
  let rest = D, d = 1, h = 1;                                                   // s² − 4n³ = d·h² with d squarefree
  for (let p = 2; p * p <= rest; p += p === 2 ? 1 : 2) { let e = 0; while (rest % p === 0) { rest /= p; e++; } if (e % 2) d *= p; h *= p ** (e >> 1); }
  d *= rest;
  return sorted().find(x => x.d === d && x.s === s && x.n === n && x.h === h) ?? {...judge(d, s, h, n), own: true};
}

const lab = {
  s: null, list: 'featured', pool: [], at: 0, j: null, T: 0, sweep: -1, caption: '', seen: '',
  start() {
    id('levels').append(...Array.from({length: 9}, (_, i) => { const e = document.createElement('li'); e.textContent = i + 1; return e; }));
    id('list').addEventListener('change', e => this.setList(e.target.value));
    id('find-form').addEventListener('submit', e => { e.preventDefault(); this.find(id('find').value); });
    id('find').addEventListener('input', e => { if (!e.target.value.trim() && /match/.test(this.caption)) this.setList('all'); });     // clearing a search returns to all noncubes
    id('next').onclick = () => this.next();
    id('own-form').addEventListener('submit', e => { e.preventDefault(); this.mine(); });
    const turn = id('turn'); turn.oninput = () => this.turnTo(+turn.value);
    id('sweep').onclick = () => { const on = this.sweep < 0; this.sweep = on ? 0 : -1; press(id('sweep'), on); if (on) this.turnTo(0, true); this.seen = ''; this.render(); A.request(); };
    for (const a of $$('[data-list]')) a.addEventListener('click', () => this.setList(a.dataset.list));
    press(id('sweep'), false); this.setList('featured');
  },
  bad(text, box = 'lab-bad') { write(id('lab-bad'), ''); write(id('own-bad'), ''); write(id(box), text); },
  setList(list) {
    this.list = list; id('list').value = list; const mine = list === 'own'; id('own-form').hidden = !mine; id('find-form').hidden = mine; id('next').hidden = mine; this.bad('');
    if (mine) { this.caption = ''; this.mine(); return; }
    id('find').value = ''; const R = data(); this.pool = list === 'featured' ? R.slice(0, 6) : list === 'table' ? sorted().filter(r => r.table) : sorted(); this.caption = CAPTION[list]; this.at = 0; this.choose(this.pool[0]);
  },
  mine() { const j = own(id('own-n').value, id('own-s').value); if (j.bad) { this.bad(j.bad, 'own-bad'); return; } this.choose(j); },
  find(text) {
    if (!text.trim()) { this.setList(this.list === 'own' ? 'all' : this.list); return; }
    const hits = search(text); if (!hits.length) { this.bad(`No noncube in the experiment matches “${text.trim()}”. Try d = 17, s = 218 or 109 + 27√17.`); return; }
    this.list = 'all'; id('list').value = 'all'; this.pool = hits; this.at = 0; this.caption = `${hits.length === 1 ? 'One noncube matches' : `${fmt(hits.length)} noncubes match`} “${text.trim()}”.`; this.choose(hits[0]);
  },
  next() { if (!this.pool.length || this.list === 'own') return; this.at = (this.at + 1) % this.pool.length; this.choose(this.pool[this.at]); },
  choose(j) { this.j = j; this.bad(''); this.s?.show(j); this.render(); for (const e of $$('[data-fact]')) write(e, facts.exactlyWhen(PA.number, M.residues(j.n, j.s))); A.request(); },
  turnTo(T, sweeping) { if (!sweeping && this.sweep >= 0) { this.sweep = -1; press(id('sweep'), false); } this.T = mod(T, 27); if (this.s) { this.s.scrub = false; this.s.pick(this.T); } this.render(); A.request(); },
  // The angle of the pointer around the middle of the dial picks T, as on a real dial.
  dragTo() {
    const {world, pointer} = A.stage, c = world.project(0, .34, 0); if (!c) return; const a = Math.atan2(pointer.y - c.y, pointer.x - c.x); let best = this.T, gap = 9;
    for (let T = 0; T < 27; T++) { const q = world.project(...Dial.place(T, 1.18, .34)); if (!q) continue; const b = Math.atan2(q.y - c.y, q.x - c.x), d = Math.abs(Math.atan2(Math.sin(a - b), Math.cos(a - b))); if (d < gap) { gap = d; best = T; } }
    if (best !== this.T) this.turnTo(best);
  },
  run(dt) {
    if (this.sweep < 0) return false; this.sweep += dt; const T = Math.floor(this.sweep / .17);
    if (T > 26) { this.sweep = -1; press(id('sweep'), false); this.render(); return false; } if (T !== this.T) this.turnTo(T, true); return true;
  },
  render() {
    const j = this.j; if (!j) return; const T = this.T, key = [j.name, j.n, j.s, T, this.list, this.caption, this.sweep < 0].join('|'); if (key === this.seen) return; this.seen = key;
    const v = mod(g(j.n, j.s, T), 27), turn = id('turn'), k = j.roots.length, cIs = Mi(fmt(j.c)), known = !j.own;
    write(id('u-name'), j.name); html(id('u-facts'), `<i>d</i> = ${j.d} · <i>s</i> = ${fmt(j.s)} · <i>n</i>³ = ${fmt(j.n ** 3)} · <i>c</i> = ${fmt(j.c)}` + (j.cStar !== j.c ? ` · <i>c</i><sub>*</sub> = ${fmt(j.cStar)}` : ''));
    if (document.activeElement !== turn) turn.value = T; slide(turn, T, 0, 26); turn.setAttribute('aria-valuetext', `T = ${T}, g(T) is ${v} modulo 27`);
    html(id('turn-out'), `<i>g</i>(${T}) = ${fmt(g(j.n, j.s, T))} ≡ ${v} <span class="nb">(mod 27)</span>`); id('turn-out').classList.toggle('miss', v !== 0);
    const verdict = !j.whole ? `27 divides <i>u</i>, so the dial alone does not decide. Theorem C first divides out ${fmt(j.q)}³.` : k ? `Roots modulo 27 are ${j.roots.join(', ')}. So the real cube root of <i>u</i> lies in ${cIs}.` : `There is no root modulo 27. So the real cube root of <i>u</i> is not in ${cIs}.`;
    html(id('verdict'), verdict + (this.sweep < 0 ? '' : ' Turning through all 27.'));
    let checked = 0;
    [...id('levels').children].forEach((li, i) => {
      const e = i + 1, inside = e % j.m === 0, tested = known && !!(j.tested >> i & 1); checked += tested;
      li.className = (inside ? 'in' : 'out') + (e === j.m ? ' least' : '') + (tested ? '' : ' guess');
      const say = `Index ${e}: ${inside ? 'included' : 'excluded'}, ${tested ? 'directly checked' : 'prediction only'}`; li.title = say; li.setAttribute('aria-label', say);
    });
    const works = j.m === 1 ? 'Every positive index works.' : `Exactly the multiples of ${fmt(j.m)} work.`;
    const check = !known ? 'All nine are predictions.' : checked === 9 ? 'All nine displayed indices were checked.' : `${big(word(checked))} of these nine indices ${checked === 1 ? 'was' : 'were'} checked directly. Dashed ones are predictions.`;
    html(id('summary'), `<b>Least index ${fmt(j.m)}.</b> ${works} ${check}` + (j.inS ? ` Normalized discriminant norm <b>${pow3(j.power)}</b>.` : ''));
    write(id('note'), this.note(j));
  },
  note(j) {
    const tail = `The signed cube root of the norm is ${fmt(j.n)}. ` + (j.n % 3 ? 'This example satisfies the norm restriction in Conjecture 7.4.' : 'The norm is divisible by 3. This tests the broader criterion.');
    if (j.own) return 'Your own input. ' + (j.cube ? `u is a cube in ℚ(√${j.d}), so its real cube root lies in the ring class field of every index.` : j.q > 1 ? `The largest rational cube dividing u is ${fmt(j.q)}³. Theorem C uses u/${fmt(j.q ** 3)}, with trace ${fmt(j.sw)} and norm root ${fmt(j.nw)}. Theorem B needs an input without such a factor.` : tail);
    const i = data().indexOf(j); if (i >= 0 && i < 6 && (i > 2 || this.list === 'featured')) return NOTES[i];
    if (j.table) return 'This is one of the 47 disagreements outside the original norm restriction. The published table would accept it, but the cubic has no root modulo 27.';
    return `${this.caption} ${tail}` + (j.cStar === j.c ? '' : ' Here the discriminant calculation uses the odd part of c.');
  }
};

// ==== The sentences beside the other pictures
const whole = t => t.replace(/ /g, '\u00a0');                                // a number such as 10 + 6√17 stays on one line
const count = (list, top) => list.slice(0, top).map(fmt).join(', ');
const mods = top => { const m = Array.from({length: top}, (_, k) => fmt(3 ** (k + 1))); return m.length < 3 ? m.join(' and ') : m.slice(0, -1).join(', ') + ' and ' + m.at(-1); };
// Your number has a remainder on every ring. Its path stays lit while 3^k divides g(n).
function path(n) {
  const k = Math.min(RINGS, v3(g(PAIR[0].n, PAIR[0].s, n)));
  if (!k) return `For 109 + 27√17, 3 does not divide g(${fmt(n)}), so the white path of your number ${fmt(n)} is dark from the first ring.`;
  if (k >= RINGS) return `For 109 + 27√17, 3⁸ divides g(${fmt(n)}), so the white path of ${fmt(n)} stays lit through all eight rings.`;
  return `For 109 + 27√17, g(${fmt(n)}) is divisible by 3${sup(k)} but not by 3${sup(k + 1)}, so the white path of ${fmt(n)} stays lit for ${word(k)} ${k === 1 ? 'ring' : 'rings'}.`;
}
function fieldsText(i) {
  const j = CHOICES[i], n = PA.number; [...id('choices').children].forEach((x, k) => press(x, k === i));
  write(id('fields-out'), j.m === 1 ? `${j.name} has m = 1. Its real cube root lies in all 16,383 of these fields.` : `${j.name} has m = ${j.m}. Its real cube root lies in ${fmt(Math.floor(FIELDS / j.m))} of these 16,383 fields, the multiples of ${j.m}.`);
  write(id('fields-you'), `The real cube root of ${j.name} ${n % j.m ? 'is not' : 'is'} in the field with index ${fmt(n)}, because ${j.m} ${n % j.m ? 'does not divide' : 'divides'} ${fmt(n)}.`);
}
function fieldsButtons() {
  id('choices').append(...CHOICES.map((j, i) => {
    const b = document.createElement('button'); b.type = 'button'; b.className = 'pa-btn'; b.innerHTML = `${j.name} <small>m = ${j.m}</small>`; b.setAttribute('aria-label', `${j.name}, m = ${j.m}`);
    b.onclick = () => { const s = A.scenes.fields; if (s) { s.scrub = false; s.choose(i); A.request(); } else fieldsText(i); }; return b;
  }));
}
const ROOMS = () => `${fmt(186)} inputs in the room for 1, ${fmt(51)} for ${pow3(6)}, ${fmt(708)} for ${pow3(8)} and ${fmt(198)} for ${pow3(18)}.`;
const WALL = () => `The wall holds the ${fmt(totals.tests)} checks on the ${fmt(totals.rows)} noncubes: ${fmt(totals.included)} inclusions and ${fmt(totals.excluded)} exclusions, each one as Theorem C predicts.`;

const panels = {
  dial: {
    made(s) { lab.s = s; s.show(lab.j ?? PAIR[0], true); s.pick(-1); },
    show(s, act) {
      if (!s) return;
      if (act.variant === 'lab') { if (s.sel >= 0 && s.sel !== lab.T) { lab.T = s.sel; lab.render(); } return; }
      const D = s.now, k = D.roots.length; html(id('open-out'), `${whole(D.name)} gives <span class="nb"><i>g</i>(<i>T</i>) = ${poly(D.n, D.s)}.</span> ` + (k ? `${big(word(k))} of its 27 paths reach zero.` : 'None of its 27 paths reaches zero.'));
    },
    run(dt) { return lab.run(dt); },
    leave(s, act) { if (act.variant === 'lab' && lab.sweep >= 0) { lab.sweep = -1; press(id('sweep'), false); lab.seen = ''; lab.render(); } }
  },
  tree: {
    show(s, act) {
      if (!s) return; const top = s.top, c = s.swap > .5 ? 2 : 1, key = `${top}/${c}/${PA.number}`; s.told ??= {}; if (s.told[act.variant] === key) return; s.told[act.variant] = key;
      if (act.variant === 'past') write(id('past-out'), `Lit remainders modulo ${mods(top)}: ${count(s.counts[0], top)} for ${whole(PAIR[0].name)}, and ${count(s.counts[c], top)} for ${whole(PAIR[c].name)}.`);
      else write(id('tree-out'), `Lit remainders modulo ${mods(top)}: ${count(s.counts[0], top)} for ${whole(PAIR[0].name)}, and ${count(s.counts[1], top)} for ${whole(PAIR[1].name)}.`);
    }
  },
  fields: { show(s) { if (!s) return; const key = `${s.choice}/${PA.number}`; if (s.told === key) return; s.told = key; fieldsText(s.choice); } },
  rooms: { show(s) { if (s && !s.told) { s.told = 1; html(id('rooms-out'), ROOMS()); } } },
  wall: { show(s) { if (s && !s.told) { s.told = 1; write(id('wall-out'), WALL()); } } }
};

const KINDS = {dial: Clock, tree: Tree, fields: Fields, rooms: Rooms, wall: Wall};
const A = new Acts({
  make: Object.fromEntries(Object.entries(KINDS).map(([kind, Kind]) => [kind, (world, slot, n) => new Kind(world, slot, n)])), panels,
  tap(i, s, act) { if (act.variant === 'lab' && i >= 0 && i < COUNT) { lab.turnTo(i % 27); A.bubble(s.tell(i)); return true; } },
  drag(dx, dy, act) { if (act.variant !== 'lab') return false; lab.dragTo(); return true; }
});
const words = () => {
  const j = lab.j ?? PAIR[0]; for (const e of $$('[data-fact]')) write(e, facts.exactlyWhen(PA.number, M.residues(j.n, j.s)));
  write(id('tree-you'), path(PA.number)); fieldsText(A.scenes.fields?.choice ?? CHOICES.length - 1); if (A.scenes.fields) A.scenes.fields.told = '';
};
document.addEventListener('pa:number', words);
fieldsButtons(); lab.start(); html(id('rooms-out'), ROOMS()); write(id('wall-out'), WALL());
if (A.start()) {
  id('explore').querySelector('.view').addEventListener('keydown', e => { const d = {ArrowLeft: -1, ArrowRight: 1}[e.key]; if (!d) return; e.preventDefault(); e.stopImmediatePropagation(); lab.turnTo(lab.T + d); }, true);
  A.prepare();
}
words();
