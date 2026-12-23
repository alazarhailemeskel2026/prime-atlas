// Prime Atlas · Erdős–Ulam problem 1183, Part I. The example with four elements, the rule you write and the sentences beside each picture.
// Scrolling, camera, labels, pausing and stepping inside live in world/acts.js, the pictures in scenes.js.
// Every control computes its answer here and then tells the picture, so the text also works where the picture cannot run.
import {Acts, $$, write, press, slide} from '../world/acts.js';
import {Lamp, Four, All, Words, ORDER, ALTERNATING, MINIMUM, TALLY, coloring, judge, label, named} from './scenes.js';
import * as rules from '../world/rules.js';
import * as M from '../world/math.js';
import * as facts from '../world/facts.js';

const PA = window.PA, {fmt, pop} = M, id = s => document.getElementById(s), many = (n, one, more = one + 's') => `${fmt(n)} ${n === 1 ? one : more}`, color = amber => amber ? 'amber' : 'mint', BEST = rules.WAY.at(-1);
const paint = (b, amber, inside, name) => { b.className = `${amber ? 'gold' : 'teal'}${inside ? ' in' : ''}`; press(b, !!amber); b.setAttribute('aria-label', name); };

// ==== Four elements. Your number colors the 14 sets between the empty and the full set, both of them amber.
const lab = {
  s: null, c: ALTERNATING,
  start() {
    for (const b of $$('[data-set]')) b.onclick = () => this.set(this.c ^ 1 << b.dataset.set);
    id('even').onclick = () => this.set(ALTERNATING); id('min').onclick = () => this.set(MINIMUM); id('own').onclick = () => this.set(coloring(PA.number)); id('preset-link').addEventListener('click', () => this.set(MINIMUM));
    id('shuffle').onclick = () => { let c = this.c; while (c === this.c) c = Math.floor(Math.random() * 65536); this.set(c); }; this.show();
  },
  set(c) { this.c = c; this.s?.show(c); this.show(); A.request(); },
  show() {
    const {c} = this, {amber, mint, best, wins, family} = judge(c), inside = ORDER.filter(a => family >> a & 1);
    for (const b of $$('[data-set]')) { const a = +b.dataset.set, on = c >> a & 1, is = family >> a & 1; paint(b, on, is, `${a ? 'Set ' + label(a).split('').join(', ') : 'Empty set'}, ${color(on)}${is ? ', in the family' : ''}`); }
    press(id('even'), c === ALTERNATING); press(id('min'), c === MINIMUM); press(id('own'), c === coloring(PA.number)); write(id('amber'), amber); write(id('mint'), mint);
    write(id('largest'), `Largest closed family: ${best} ${color(wins)} sets`); id('largest').className = wins ? '' : 'teal'; write(id('family'), inside.map(named).join('\u2002'));
    write(id('observation'), c === ALTERNATING ? 'The two pairs are disjoint. Their intersection is empty and their union is the full set.' : best === 3 ? 'This reaches the minimum. Every coloring on four elements forces at least three sets.' : best === 16 ? 'All 16 sets have the same color. The entire lattice is closed.'
      : amber === mint ? 'Both colors tie for the largest family. One example is highlighted.' : 'The highlighted sets stay in the family after every union and intersection.');
  }
};

// ==== All colorings of four elements. Your number, or the light you selected, names one of them.
const all = {
  i: -1, seen: '',
  start() { id('take').onclick = () => lab.set(coloring(this.i < 0 ? PA.number : this.i)); },
  show(s) {
    const i = this.i < 0 ? PA.number : this.i, key = `${i} ${s?.down}`; if (key === this.seen) return; this.seen = key; const {amber, mint} = judge(coloring(i));
    write(id('all-out'), s && s.down < 32768 ? `${fmt(2 * s.down)} of 65,536 have stopped` : `${TALLY[3]} colorings reach 3, none gives fewer`);
    write(id('all-said'), `${this.i < 0 ? `Your number, ${fmt(i)}, is the coloring with` : 'This coloring has'} largest closed families of ${amber} amber and ${mint} mint sets.`);
  }
};

// ==== Your rule for the 15 sizes of 14 elements
const own = {
  s: null, rule: 0, mine: true, seen: -1,
  start() {
    id('sizes').append(...Array.from({length: 15}, (_, k) => { const b = document.createElement('button'); b.type = 'button'; b.textContent = k; b.onclick = () => this.set(this.rule ^ 1 << k); return b; }));
    const make = {mine: () => Lamp.rule(PA.number), alternating: () => rules.word('amamamamamamama'), third: () => rules.word('ammammammammamm'), best: () => BEST, shuffle: () => { let r = this.rule; while (r === this.rule) r = Math.floor(Math.random() * 32768); return r; }};
    for (const b of $$('[data-rule]')) b.onclick = () => this.set(make[b.dataset.rule](), b.dataset.rule === 'mine'); this.number();
  },
  number() { if (this.mine) this.rule = Lamp.rule(PA.number); this.show(); },
  set(rule, mine = false) { this.rule = rule; this.mine = mine; if (this.s) { this.s.write(rule); if (mine) this.s.own = -1; } this.show(); A.request(); },
  show() {
    const {rule} = this; if (rule === this.seen) return; this.seen = rule; const [a, m] = rules.score(rule), n = Math.max(a, m), F = rules.family(a >= m ? rule : rules.EVERY ^ rule, PA.number), used = new Set(F.sets.map(s => pop[s]));
    [...id('sizes').children].forEach((b, k) => { const on = rule >> k & 1; paint(b, on, used.has(k), `Size ${k}, ${color(on)}${used.has(k) ? ', in the family' : ''}`); });
    write(id('rule-out'), `Largest families: ${fmt(a)} amber, ${fmt(m)} mint`);
    write(id('rule-said'), n === 8 ? 'Both colors are down to 8. No coloring can do better, because 15 nested sets always give 8 of one color.' : `${a >= m ? 'Amber' : 'Mint'} still has a closed family of ${fmt(n)} sets.${n > 100 ? ' Look for sizes in equal steps.' : ' Only 32 of the 32,768 rules reach 8.'}`);
  }
};

// ==== Equal steps
const NAMES = {1: 'one', 2: 'two', 3: 'three', 4: 'four'};
const steps = {
  start() { for (const b of $$('[data-d]')) b.onclick = () => { const d = +b.dataset.d, s = A.scenes.lamp; this.d = d; if (s) { s.d = d; s.again(); } this.show(s); A.request(); }; this.show(null); }, d: 2,
  show(s) {
    const {d} = this, n = Math.floor(14 / d), j = s?.blocks?.d === d ? s.blocks.j : n, on = Array.from({length: n + 1}, (_, i) => i * d); for (const b of $$('[data-d]')) press(b, +b.dataset.d === d);
    write(id('block-sizes'), on.length > 5 ? `${on.slice(0, 3).join(', ')}, …, ${on.at(-1)}` : `${on.slice(0, -1).join(', ')} and ${on.at(-1)}`); write(id('block-size'), NAMES[d]);
    write(id('block-out'), j ? `${many(j, 'block')}: ${Array(Math.min(j, 7)).fill(2).join(' · ')}${j > 7 ? ' · …' : ''}${j > 1 ? ` = ${fmt(2 ** j)}` : ''} sets` : 'No block yet: 1 set');
  }
};

// ==== The tree of rules
const tree = {
  start() {
    id('limit').oninput = e => {
      const s = A.scenes.words, C = Math.round(e.target.value * 20) / 20;
      if (s) { s.scrub = false; s.show(C); }
      this.show(s || Words.count(C, PA.number));
      A.request();
    };
  },
  withoutGraphics() {
    const update = () => this.show(Words.count(Number(id('limit').value), PA.number));
    document.addEventListener('pa:number', update);
    update();
  },
  show(s) {
    if (!s) return; const {limit: C, rows, end} = s, bar = id('limit'), key = `${C} ${PA.number}`; if (this.seen === key) return; this.seen = key; if (document.activeElement !== bar || +bar.value !== C) bar.value = C; slide(bar, C, 1, 2); bar.setAttribute('aria-valuetext', C.toFixed(2));
    const last = rows.findLastIndex(n => n > 0), n = fmt(PA.number); write(id('word-out'), last < 15 ? `C = ${C.toFixed(2)}: the last rule has ${last} sizes` : `C = ${C.toFixed(2)}: ${fmt(rows[15])} rules with 15 sizes`);
    write(id('word-said'), end < 15 ? `The rule from your number, ${n}, stops after ${many(end, 'size')}.` : `The rule from your number, ${n}, is still there after 15 sizes, where this picture ends.`);
  }
};

const panels = {
  lamp: {
    made(s) { own.s = s; if (!own.mine) s.own = own.rule; s.d = steps.d; },
    show(s, act) {
      if (!s) return; const v = act.variant;
      if (v === 'open') write(id('open-out'), `Largest closed family: ${fmt(s.best)} sets`);
      else if (v === 'chain' && s.chain) { const {amber, mint, seen, seenAmber, end} = s.chain; write(id('chain-out'), end ? `${Math.max(amber, mint)} of the 15 nested sets are ${color(amber > mint)}` : `${many(seen, 'nested set')}: ${seenAmber} amber, ${seen - seenAmber} mint`); id('chain-out').className = end && mint > amber ? 'teal' : ''; }
      else if (v === 'blocks') steps.show(s);
    }
  },
  four: {made(s) { lab.s = s; s.show(lab.c, 0); }},
  all: {show: s => all.show(s), leave() { all.i = -1; }},
  words: {show: s => tree.show(s)}
};
const KINDS = {lamp: Lamp, four: Four, all: All, words: Words};
const A = new Acts({
  make: Object.fromEntries(Object.entries(KINDS).map(([kind, Kind]) => [kind, (world, slot, n) => new Kind(world, slot, n, {rules})])), panels,
  // Select a set to change its color, or a light of a size to change the whole size.
  tap(i, s, act) {
    if (i < 0) return; if (act.kind === 'four') lab.set(lab.c ^ 1 << Math.floor(i / 1024)); else if (act.variant === 'rule') own.set(own.rule ^ 1 << pop[i]); else if (act.kind === 'all') { all.i = i; all.show(s); return; } else return;
    A.bubble(s.tell(i)); A.request(); return true;
  }
});
const words = () => { for (const e of $$('[data-fact]')) write(e, facts.yourSet(PA.number)); own.seen = -1; own.number(); all.seen = ''; all.show(A.scenes.all); lab.show(); };
document.addEventListener('pa:number', words); lab.start(); all.start(); own.start(); steps.start(); tree.start(); words();
for (const [b, turn] of [['flip', s => s.seed++], ['other', s => s.turn++]]) id(b).onclick = () => { const s = A.scenes.lamp; if (s) { turn(s); s.again(); A.request(); } };
if (A.start()) A.prepare();
else tree.withoutGraphics();
