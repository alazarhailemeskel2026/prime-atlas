// Prime Atlas · Sun’s Conjecture 8.1. The workbench and the sentences beside each picture.
// Scrolling, camera, labels, pausing and stepping inside live in world/acts.js, the pictures in scenes.js.
import {Acts, $$, write, html, press, slide} from '../world/acts.js';
import {triple} from '../world/scenes.js';
import {Layers, Maps, Turn, Cell, Towers, Coins, Canyon, FOUR, FAMILY, PAIRS, MEET, BEST, step, change, times, settle, minus} from './scenes.js';
import * as M from '../world/math.js';
import * as facts from '../world/facts.js';

const PA = window.PA, {fmt} = M, id = s => document.getElementById(s);
const tight = t => t.replace(/[[(][^\])]{1,24}[\])]/g, q => q.replaceAll(' ', '\u00a0')), put = (el, text) => write(el, tight(text));     // a triple or a point stays on one line if it is short
const long = v => minus(v.toString().replace(/\B(?=(\d{3})+(?!\d))/g, ',')), show3 = f => `[${f.map(minus).join(', ')}]`,                 // coefficients stand without commas in their numbers, like every triple on this site
  point = ([x, y]) => `(${minus(x)}, ${minus(y)})`;
const FORMS = ['x² + 32y²', '3x² − 2xy + 11y²', '3x² + 2xy + 11y²', '4x² + 4xy + 9y²'];
const sum = ([a, B, c]) => { const k = (v, name) => (v === 1n ? '' : minus(v)) + name; return k(a, 'x²') + (B ? (B < 0n ? ' − ' : ' + ') + k(B < 0n ? -B : B, 'xy') : '') + ' + ' + k(c, 'y²'); };

// Where the four forms take the value n: for each form one integer point, or null.
const places = n => FOUR.map(([a, B]) => { for (let y = 0; 32 * y * y <= a * n; y++) { const d = 4 * (a * n - 32 * y * y), r = Math.round(Math.sqrt(d)); if (r * r === d) for (const s of [r, -r]) { const x = (s - B * y) / (2 * a); if (Number.isInteger(x)) return [x, y]; } } return null; });
const taken = n => { const p = places(n), on = p.flatMap((q, k) => q ? [`${FORMS[k]} at ${point(q)}`] : []); return on.length ? `${fmt(n)} is a value of ${on.length > 1 ? on.slice(0, -1).join(', ') + ' and ' : ''}${on.at(-1)}.` : `None of the four forms takes the value ${fmt(n)}.`; };

// ==== The workbench. A form is followed in exact whole numbers, however large they get.
const DET = {'x+y': 'x → x + y', 'x-y': 'x → x − y', 'y+x': 'y → y + x', 'y-x': 'y → y − x', swap: '(x, y) → (−y, x)'}, BACK = {'x+y': 'x-y', 'x-y': 'x+y', 'y+x': 'y-x', 'y-x': 'y+x', swap: ''};
const lab = {
  s: null, f: null, id: 2, T: null, log: [], used: false,
  say(text) { put(id('lab-said'), text); }, bad(text) { put(id('lab-bad'), text); },
  take() { const s = this.s; this.used = true; s.scrub = false; s.held = true; this.bad(''); if (s.queue.length) { const q = s.queue.at(-1); s.queue = []; s.show(q.f, q.id, q.T, ''); } },
  start(f, note = '') { this.take(); const g = f.map(BigInt), r = settle(g), [p, q, x, y] = r.T; this.f = g; this.id = r.id; this.T = [y, -q, -x, p]; this.log = [g]; this.s.show(g, r.id, this.T); this.say(note); A.request(); },
  push(k) { this.f = change(this.f, step[k]); this.T = times(this.T, step[k]); return {f: this.f, id: this.id, T: this.T, way: k}; },
  move(k) { this.take(); const q = this.push(k); this.log.push(q.f); this.s.show(q.f, q.id, q.T, k); this.say(`${DET[k]} has determinant 1. The class stays the same.`); A.request(); },
  scramble() {
    this.take(); const names = ['x+y', 'x-y', 'y+x', 'y-x'], n = 9 + Math.floor(Math.random() * 5), out = []; let last = ''; for (let i = 0; i < n; i++) { const pool = names.filter(k => k !== BACK[last]), k = pool[Math.floor(Math.random() * pool.length)]; out.push({...this.push(k), wait: .17}); last = k; }
    this.s.queue = out; this.s.wait = 0; this.say(`${n} random moves with determinant 1. Settle brings the form back to ${triple(FOUR[this.id])}.`); A.request();
  },
  settle() {
    this.take(); const r = settle(this.f), start = this.T; if (r.path.length < 2) { this.say(`${show3(this.f)} is already one of the four.`); A.request(); return; }
    this.s.queue = r.path.slice(1).map(q => ({f: q.f, id: this.id, T: times(start, q.T), way: 'settle', wait: Math.min(.42, 5 / r.path.length)})); this.s.wait = 0; this.log = [this.f]; this.f = r.path.at(-1).f; this.T = times(start, r.T); const n = r.path.length - 1; this.say(`It settles in ${n} ${n === 1 ? 'step' : 'steps'}. Every step has determinant 1.`); A.request();
  },
  far(f) { const r = settle(f), n = r.path.length - 1; return n ? `Settle takes it to ${triple(FOUR[r.id])} in ${n} ${n === 1 ? 'step' : 'steps'}.` : `It is already one of the four.`; },
  // The reflection y → −y. It exchanges the classes of [3, −2, 11] and [3, 2, 11] and keeps the other two.
  mirror() {
    this.take(); const old = this.id, [p, q, x, y] = this.T, [a, B, c] = this.f; this.id = [0, 2, 1, 3][old]; this.f = [a, -B, c]; this.T = [p, -q, -x, y]; if (old === 3) this.T = times(step['x-y'], this.T);
    this.log.push(this.f); this.s.show(this.f, this.id, this.T, 'mirror'); this.say(old === this.id ? 'Determinant −1. This class is its own mirror image, so the form stays in it.' : 'Determinant −1. The form is now in the other mirror class.'); A.request();
  },
  // Any three whole numbers. The answer says what is wrong with them.
  read(text) {
    const t = text.replace(/[−–]/g, '-').replace(/[[\]()]/g, ' ').trim(), all = t.split(/[\s,;]+/).filter(Boolean); if (all.length !== 3 || !all.every(v => /^[+-]?\d{1,40}$/.test(v))) { this.bad('Enter three whole numbers a, B and c, separated by commas.'); return null; }
    const f = all.map(v => BigInt(v.replace('+', ''))), [a, B, c] = f, D = B * B - 4n * a * c, g = f.map(v => v < 0n ? -v : v).reduce((x, y) => { while (y) [x, y] = [y, x % y]; return x; });
    if (D !== -128n) { this.bad(`${show3(f)} has discriminant B² − 4ac = ${long(D)}. This workbench needs −128.`); return null; }
    if (a < 0n) { this.bad(`${show3(f)} takes no positive values. Its first coefficient has to be positive.`); return null; }
    if (g > 1n) { this.bad(`${show3(f)} has the common factor ${long(g)}, so it is not primitive. Sun counts primitive forms.`); return null; } return f;
  },
  show() {
    const s = this.s, now = s.f; if (this.seen === now) return; this.seen = now; if (this.log.at(-1) !== now && this.used) this.log.push(now); const out = id('form-out'); write(out, show3(now)); out.style.setProperty('--n', out.textContent.length); const q = sum(now); put(id('form-of'), `${q.length < 40 ? q + ',' : 'A form'} in the class of ${triple(FOUR[s.id])}`);
    const list = this.used ? this.log : [now], from = Math.max(0, list.length - 60), box = id('path'); html(box, `Path ${from ? '… → ' : ''}` + list.slice(from).map((f, i, all) => `<span${i === all.length - 1 ? ' class="now"' : ''}>${show3(f)}</span>`).join(' → ')); box.scrollTop = box.scrollHeight;
  }
};

const panels = {
  layers: {
    show(s) { if (!s) return; const q = s.apart < .5 ? 0 : s.p < .72 ? 1 : 2; if (q === this.q) return; this.q = q; write(id('open-out'), ['16,384 forms', '4 classes', '4 / 8 = ½'][q]); html(id('open-of'), ['These are the first primitive positive definite forms in order of <span class="nb"><i>a</i> + <i>c</i>.</span>', 'An integer change of variables with determinant 1 never leaves a class.', 'One eighth of four is one half.'][q]); }
  },
  maps: {
    made(s) { for (const b of $$('[data-select]')) b.onclick = () => { s.choose(+b.dataset.select); A.request(); }; },
    show(s) { if (!s || this.sel === s.sel) return; const k = this.sel = s.sel; for (const b of $$('[data-select]')) press(b, +b.dataset.select === k); write(id('solutions'), k < 0 ? '8 lattice points' : '2 lattice points'); put(id('current'), k < 0 ? 'All four forms' : `${FORMS[k]} at ${point(PAIRS[k])} and ${point(PAIRS[k].map(v => -v))}`); }
  },
  turn: {
    made(s) {
      id('angle').oninput = e => { s.turn(+e.target.value); A.request(); };
      id('angle-best').onclick = () => { s.turn(BEST); A.request(); }; id('flip').onclick = () => { s.flip(); A.request(); };
    },
    show(s) {
      if (!s) return; const a = s.goal, key = `${a}/${s.want}/${s.over > .02}/${s.over > .98}`; if (key === this.key) return; this.key = key; const box = id('angle'), k = MEET.find(m => m.deg === a)?.k, v = Math.round(a);
      if (+box.value !== v) box.value = v; slide(box, a, 0, 180); box.setAttribute('aria-valuetext', `${k ? +a.toFixed(2) : v} degrees`); press(id('flip'), !!s.want); write(id('flip'), s.want === 1 ? 'Turn it back' : 'Turn it over');
      write(id('meet-out'), s.over > .02 ? s.over > .98 ? 'Every light meets' : s.want ? 'Turning over' : 'Turning back' : !k ? 'Only the center meets' : k === 2 ? 'Every second light meets' : k === 3 ? 'Every third light meets' : `One light in ${k} meets`);
    }
  },
  cell: {
    made(s) {
      lab.s = s; for (const b of $$('[data-move]')) b.onclick = () => lab.first(() => lab.move(b.dataset.move)); id('mix').onclick = () => lab.first(() => lab.scramble()); id('settle').onclick = () => lab.first(() => lab.settle()); id('reflect').onclick = () => lab.first(() => lab.mirror());
      for (const b of $$('[data-start]')) b.onclick = () => { const mine = b.dataset.start === 'mine', f = mine ? M.allForms()[PA.number].f : FOUR[+b.dataset.start]; lab.start(f, mine ? `This is form ${fmt(PA.number)} of the opening picture. ${lab.far(f)}` : 'Every form of this class settles here.'); };
      const box = id('own'); id('own-form').addEventListener('submit', e => { e.preventDefault(); lab.first(() => {}); lab.take(); lab.say(''); const f = lab.read(box.value); if (!f) { box.select(); A.request(); return; } box.blur(); lab.start(f, lab.far(f)); });
    },
    show(s) { if (s) lab.show(); }
  },
  towers: {
    show(s) {
      if (!s) return; const q = s.stage; if (q === this.q) return; this.q = q; write(id('search-out'), ['21 pairs to test', '8 pairs with integer c', '4 pairs without a common factor', 'Four classes'][q]);
      html(id('search-of'), tight(['Six rows, one for each <i>a</i> from 1 to 6, and every even <i>B</i> in each row.', '13 towers have an unfinished top floor. They fall.', '[2, 0, 16], [4, 0, 8], [6, −4, 6] and [6, 4, 6] have a common factor. They fall too.', 'Every primitive positive definite form of discriminant −128 belongs to exactly one of them.'][q]));
    }
  },
  coins: {
    made(s) { for (const b of $$('[data-coin]')) b.onclick = () => lab.coin(s, +b.dataset.coin); },
    show(s) {
      if (!s) return; const set = s.pick, q = set ? 9 : s.p < .14 ? 0 : s.p < .66 ? 1 : 2, key = q + (set ? [...set].sort().join() : ''); if (key === this.key) return; this.key = key; for (const b of $$('[data-coin]')) press(b, !!set?.has(+b.dataset.coin));
      if (set) { const n = set.size; html(id('count-out'), `${n} ${n === 1 ? 'class' : 'classes'}, not ½`); write(id('count-of'), `${n ? `8 × ${n} = ${8 * n}` : '8 × 0 = 0'}. The formula needs a subset whose size times 8 is 4.`); }
      else { html(id('count-out'), ['<i>h</i>(−128) = 4', '<i>h</i>(−128) / 8 = 4 / 8 = ½', '<i>N</i><sub>0</sub> has one element'][q]); write(id('count-of'), ['Four coins for four classes.', 'Eight equal parts of four classes. One part is half a class, and no subset contains half a class.', 'Index 4 leaves one class, the identity [1, 0, 32]. This step uses Sun’s theorem and is not part of the Lean proof.'][q]); }
    }
  },
  canyon: {
    made(s) { id('step').oninput = e => { s.go(+e.target.value); A.request(); }; id('previous').onclick = () => { s.go(s.now - 1); A.request(); }; id('next').onclick = () => { s.go(s.now + 1); A.request(); }; },
    show(s) { if (!s) return; const j = s.now; if (j === this.j) return; this.j = j; const box = id('step'), [m, n] = FAMILY[j]; if (+box.value !== j) box.value = j; slide(box, j, 0, 24); box.setAttribute('aria-valuetext', `Step ${j}`); write(id('stepno'), String(j)); write(id('m'), m.toString()); write(id('n'), n.toString()); id('previous').disabled = j === 0; id('next').disabled = j === 24; }
  }
};
// The first use of a control takes over the form that the scroll has brought up.
lab.first = go => { const s = lab.s; if (!lab.used) { lab.f = s.f; lab.id = s.id; lab.T = s.T; lab.log = [s.f]; } go(); };
lab.coin = (s, k) => { const set = new Set(s.pick ?? []); if (!set.delete(k)) set.add(k); s.choose(set); A.request(); };

const KINDS = {layers: Layers, maps: Maps, turn: Turn, cell: Cell, towers: Towers, coins: Coins, canyon: Canyon};
const A = new Acts({
  make: Object.fromEntries(Object.entries(KINDS).map(([kind, Kind]) => [kind, (world, slot, n) => new Kind(world, slot, n)])), panels,
  tap(i, s, act) { if (i < 0) return; if (act.kind === 'coins') { lab.coin(s, s.coin[i]); return true; } if (act.kind === 'maps') { s.choose(s.form[i]); } }
});
// The sentences about the visitor's number.
const words = () => {
  const n = PA.number; for (const e of $$('[data-fact]')) put(e, facts.notEvery(n)); put(id('forms-you'), taken(n));
  let i = 0; out: for (let j = 0; j < FAMILY.length; j++) for (const w of [0, 1]) { const d = FAMILY[j][w].toString(2); if (n < i + d.length) { const k = n - i; html(id('digit-you'), `Light ${fmt(n)} is a binary digit of <i>${w ? 'n' : 'm'}</i> at step ${j}, the one for 2<sup>${k}</sup>. It is ${d.at(-1 - k)}.${j > 24 ? ' The slider stops at step 24.' : ''}`); break out; } i += d.length; if (j === FAMILY.length - 1 && w) html(id('digit-you'), `The rows end at step 55. They use 15,979 lights, so light ${fmt(n)} is not needed.`); }
};
document.addEventListener('pa:number', words); words();
// Without WebGL the still pictures stay, and everything that is a calculation keeps working. These four objects then take the place of the scenes.
const plain = {
  maps: {sel: -1, choose(k) { this.sel = k; }},
  cell: {f: FOUR[2].map(BigInt), id: 2, T: [1n, 0n, 0n, 1n], queue: [], show(f, id, T) { Object.assign(this, {f, id, T}); lab.show(); }},
  coins: {pick: null, p: 0, choose(set) { this.pick = set; }},
  canyon: {now: 0, go(j) { this.now = Math.min(24, Math.max(0, j)); }}
};
if (A.start()) A.prepare();
else {
  A.request = () => { const c = plain.cell; for (const q of c.queue.splice(0)) c.show(q.f, q.id, q.T); for (const [kind, s] of Object.entries(plain)) panels[kind].show(s); };
  for (const [kind, s] of Object.entries(plain)) panels[kind].made(s); A.request();
}
