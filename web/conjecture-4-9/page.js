// Prime Atlas · Evans and Van Veen’s Conjecture 4.9. The workbench and the sentences beside each picture.
// Scrolling, camera, labels, pausing and stepping inside live in world/acts.js, the pictures and the arithmetic in scenes.js.
import {Acts, $$, write, html, press} from '../world/acts.js';
import {Four, Bench, Ring, Board, Tiles, Field, S33, setup, hypotheses, judge, norms, evaluate, chain, nearest, bowl, square, factor, jacobi, mod, Q_MAX, LAB, elt} from './scenes.js';
import * as M from '../world/math.js';
import * as facts from '../world/facts.js';

const PA = window.PA, {fmt} = M, id = s => document.getElementById(s);
const minus = v => String(v).replace(/-/g, '−'), num = v => minus(fmt(v)), par = v => v < 0 ? `(${num(v)})` : num(v), sgn = J => J > 0 ? '+1' : '−1';
const sym = (a, n) => `(${num(a)}/${num(n)})`, I = s => `<i>${s}</i>`;
const formula = f => `${f.r === 1 ? '' : f.r}${I('x')}² + ${f.c}${I('y')}²`;
const term = (k, v) => `${k === 1 ? '' : k + ' · '}${par(v)}²`;
const many = (n, one, more = one + 's') => `${fmt(n)} ${n === 1 ? one : more}`;

// ==== Reasons a visitor can check
// The symbol (k/|A|): a square root when there is one, otherwise the fact that there is none. Products of primes split into their symbols.
const root = (r, p) => { for (let t = 1; 2 * t <= p; t++) if ((t * t) % p === r) return t; return null; };
function predict(k, A) {
  const n = Math.abs(A), J = jacobi(k, n), head = `<b>${sym(k, n)} = ${sgn(J)}</b>`;
  if (n === 1) return `${head}, as every symbol over 1 is.`;
  const P = factor(n);
  if (P.length === 1) { const r = mod(k, n), t = root(r, n); return `${head}: ${r === k ? num(k) : `${num(k)} ≡ ${r}`} ${t === null ? `is not a square modulo ${n}.` : `≡ ${t}² (mod ${n}).`}`; }
  return `${head} = ${P.map(p => sym(k, p)).join('')} = ${P.map(p => jacobi(k, p) > 0 ? '1' : '(−1)').join(' · ')}.`;
}
function excluded(j, S) {
  const u = num(j.u);
  switch (j.why) {
    case 'origin': return 'The point (0, 0) represents 0, which is not an input.';
    case 'common': return `${I('x')} = ${num(j.x)} and ${I('y')} = ${num(j.y)} share the factor ${j.g}, so the representation is not primitive.`;
    case 'even': return `${u} is even, and the definition needs an odd ${I('u')}.`;
    case 'one': return `${I('u')} = 1, and the definition needs ${I('u')} &gt; 1.`;
    case 'shares': return `${u} shares the factor ${j.h} with ${I('q')} = ${num(S.q)}.`;
    case 'norm': return `${u} has the prime factor ${num(j.p)}, which is ${j.p % 8} modulo 8, so it has no representation ${I('E')}² + 2${I('F')}² with ${I('E')} and ${I('F')} coprime.`;
  }
}
function refuse(q) {
  const h = hypotheses(q);
  if (q < 2) return `${I('q')} has to be greater than 1.`;
  if (h.why === 'eight') return `${num(q)} is ${q % 8} modulo 8. The theorem needs ${I('q')} ≡ 1 (mod 8).`;
  if (h.why === 'square') return `${num(q)} is divisible by ${h.p}², so it is not squarefree.`;
  if (h.why === 'prime') return `${num(q)} has the prime factor ${num(h.p)}, which is ${h.p % 8} modulo 8. Every prime factor has to be 1 or 3 modulo 8.`;
  return '';
}
const whole = (text, lo, hi) => { const t = String(text).trim().replace(/[\s,_]/g, '').replace(/[−–]/g, '-'); if (!/^-?\d{1,7}$/.test(t)) return null; const v = +t; return v >= lo && v <= hi ? v : null; };

// ==== The workbench
const lab = {
  s: null, S: S33, k: 1, x: 5, y: 1, rep: 0, j: null, e: null, tests: 0, agree: 0, forms: new Set(), sweep: null, summary: '', note: '',
  get f() { return this.S.forms[this.k]; },
  get d() { return bowl(this.S, this.k); },
  start() {
    id('q-form').addEventListener('submit', e => { e.preventDefault(); this.useText(id('q-in').value); });
    for (const b of $$('[data-q]')) b.onclick = () => { id('q-in').value = b.dataset.q; this.useQ(+b.dataset.q); };
    id('form').addEventListener('change', e => this.useForm(+e.target.value));
    id('xy-form').addEventListener('submit', e => { e.preventDefault(); this.typed(); });
    for (const b of $$('[data-d]')) b.onclick = () => { const [v, d] = [b.dataset.d[0], +b.dataset.d.slice(1)]; this.move(v === 'x' ? d : 0, v === 'y' ? d : 0); };
    id('rep').onclick = () => { if (!this.e) return; this.rep = (this.rep + 1) % this.list.length; this.run(); };
    id('all').onclick = () => this.all();
    id('mine').onclick = () => this.mine();
    this.useQ(33, true);
  },
  bad(text) { html(id('lab-bad'), text); },
  useText(text) {
    const t = String(text).trim().replace(/[\s,_]/g, ''); if (!/^\d{1,7}$/.test(t)) { this.bad(`Enter a whole number ${I('q')}, for example 33.`); id('q-in').select(); return; }
    const q = +t; if (q > Q_MAX) { this.bad(`Choose ${I('q')} up to 9,999.`); id('q-in').select(); return; }
    const no = refuse(q); if (no) { this.bad(no); id('q-in').select(); return; }
    id('q-in').blur(); this.useQ(q);
  },
  useQ(q, first) {
    this.stop(); this.S = q === 33 ? S33 : setup(q); this.k = 1; this.bad('');
    id('q-in').value = fmt(q); id('form').replaceChildren(...this.S.forms.map((f, i) => { const o = new Option(`${f.r === 1 ? '' : f.r}x² + ${f.c}y²`, i); return o; })); id('form').value = 1;
    html(id('q-note'), `${num(q)} = ${par(this.S.A)}² + 2 · ${this.S.B}²`);
    this.useForm(1, first);
  },
  useForm(k, first) {
    this.stop(); this.k = k; id('form').value = k; this.s?.use(this.S, k);
    const d = this.d, good = d.pts.findIndex((p, i) => d.adm[i] && p.x > 0 && p.y > 0), i = q33(this.S) && k === 1 ? d.at.get('5,1') : good >= 0 ? good : d.adm.indexOf(1), p = d.pts[i];
    this.point(p.x, p.y, true);
  },
  move(dx, dy) { this.point(this.x + dx, this.y + dy); },
  typed() {
    const x = whole(id('x-in').value, -99999, 99999), y = whole(id('y-in').value, -99999, 99999);
    if (x === null || y === null) { this.bad(`Enter whole numbers ${I('x')} and ${I('y')} from −99,999 to 99,999.`); return; }
    const u = this.f.r * x * x + this.f.c * y * y; if (u > 1e9) { this.bad(`Here ${I('u')} = ${num(u)}. Choose a point with ${I('u')} at most 1,000,000,000.`); return; }
    this.point(x, y);
  },
  point(x, y, quiet) {
    const u = this.f.r * x * x + this.f.c * y * y; if (u > 1e9) { this.bad(`That point has ${I('u')} above 1,000,000,000.`); return; }
    this.x = x; this.y = y; this.rep = 0; this.bad(''); this.summary = ''; this.note = '';
    this.j = judge(this.S, this.f, x, y); this.list = this.j.ok ? norms(this.j.u).flatMap(([E, F]) => [[E, F], [E, -F]]) : [];
    this.s?.select(this.j); this.run(quiet);
  },
  // One test: the definition at the selected point with the chosen representation.
  run(quiet) {
    this.e = null;
    if (this.j.ok) {
      const [E, F] = this.list[this.rep]; this.e = evaluate(this.S, this.j.u, E, F); this.e.chain = chain(this.e.t, this.j.u);
      if (!quiet) { this.tests++; if (this.e.J === this.f.predict) this.agree++; this.forms.add(this.d.key); }
      const i = this.d.at.get(this.x + ',' + this.y); if (i !== undefined) { this.d.sgn[i] = this.e.J; this.s?.record(i, this.e.J); }
    }
    this.render(); A.request();
  },
  // Every admissible light of the bowl that is still untested, from the bottom up.
  all() { const d = this.d, todo = []; for (let i = 0; i < LAB; i++) if (d.adm[i] && !d.sgn[i]) todo.push(i); if (!todo.length) return; this.sweep = {todo, done: 0, t: 0, d}; this.summary = ''; this.render(); A.request(); },
  stop() { if (this.sweep) { this.sweep = null; this.render(); } },
  tick(dt) {
    const w = this.sweep; if (!w) return false; w.t += dt; const end = Math.min(w.todo.length, Math.ceil(w.todo.length * Math.min(1, w.t / 1.7)));
    for (; w.done < end; w.done++) { const i = w.todo[w.done], p = w.d.pts[i], [E, F] = norms(p.u)[0], J = evaluate(this.S, p.u, E, F).J; w.d.sgn[i] = J; this.tests++; if (J === this.f.predict) this.agree++; this.s?.record(i, J); }
    this.forms.add(w.d.key);
    if (w.done >= w.todo.length) { this.sweep = null; let all = 0, same = 0; for (let i = 0; i < LAB; i++) if (w.d.adm[i]) { all++; if (w.d.sgn[i] === this.f.predict) same++; } this.summary = same === all ? `All ${fmt(all)} admissible lights of this bowl: ${sgn(this.f.predict)}, as both coefficients predict.` : `${fmt(same)} of ${fmt(all)} admissible lights agree with the coefficients.`; }
    this.render(); return !!this.sweep;
  },
  mine() {
    const n = PA.number, a = nearest(this.S, n); if (!a) { this.bad(`No admissible value lies within 4,000 of ${num(n)} for this ${I('q')}.`); return; }
    if (a.f.i !== this.k) { this.k = a.f.i; id('form').value = a.f.i; this.s?.use(this.S, a.f.i); }
    this.point(a.x, a.y); this.note = a.u === n ? `${num(n)} is admissible here.` : `The admissible value nearest to ${num(n)} is ${num(a.u)}.`; this.render();
  },
  render() {
    const {S, f, j, e} = this, d = this.d;
    if (document.activeElement !== id('x-in')) id('x-in').value = minus(this.x); if (document.activeElement !== id('y-in')) id('y-in').value = minus(this.y);
    html(id('predict'), `<li>${predict(f.r, S.A)}</li><li>${predict(f.c, S.A)}</li>`);
    const lines = [`${I('u')} = ${term(f.r, j.x)} + ${term(f.c, j.y)} = ${num(j.u)}`];
    if (!j.ok) lines.push(excluded(j, S));
    else {
      const k = this.rep, n = this.list.length, [E, F] = this.list[k], top = S.A + S.B * e.z;
      lines.push(`${num(j.u)} = ${par(E)}² + 2 · ${par(F)}², so ${I('E')} = ${num(E)} and ${I('F')} = ${num(F)}` + (n > 1 ? ` <small>(${k + 1} of ${n})</small>` : ''));
      lines.push(`${I('z')} ≡ ${I('E')}/${I('F')} ≡ ${num(e.z)} (mod ${num(j.u)})`);
      lines.push(`${I('A')} + ${I('Bz')} = ${num(S.A)} + ${par(S.B)} · ${num(e.z)} = ${num(top)}` + (top !== e.t ? ` ≡ ${num(e.t)} (mod ${num(j.u)})` : ''));
      lines.push(e.chain.terms.map(([s, a, b]) => (s < 0 ? '−' : '') + sym(a, b)).join(' = ') + ` = <b>${sgn(e.J)}</b>`);
    }
    html(id('test'), lines.map(l => `<li>${l}</li>`).join(''));
    const v = id('verdict'), verdict = !j.ok ? 'Not admissible, so this point has no sign.' : e.J === f.predict ? `${sgn(e.J)}, as both coefficients predict.` : `${sgn(e.J)}, but the coefficients predict ${sgn(f.predict)}.`; v.classList.toggle('none', !j.ok);
    html(v, this.summary || (this.note ? `${this.note} ${verdict}` : verdict));
    id('rep').disabled = !e || this.list.length < 2; id('rep').title = e ? `${this.list.length} representations of ${fmt(j.u)}` : '';
    const left = d.adm.reduce((n, a, i) => n + (a && !d.sgn[i] ? 1 : 0), 0); id('all').disabled = !left || !!this.sweep; write(id('all'), this.sweep ? 'Testing…' : left ? `Test every light` : 'Every light tested');
    html(id('tally'), !this.tests ? 'An example to start with. Your own tests are counted here.' : `${many(this.tests, 'test')} on ${many(this.forms.size, 'form')}: ${this.agree === this.tests ? (this.tests === 1 ? 'it agrees' : 'all agree') : `${fmt(this.agree)} agree`} with the coefficients.`);
  },
  // Arrow keys on the picture move the selected point.
  key(e) { const m = {ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1]}[e.key]; if (!m) return; e.preventDefault(); e.stopImmediatePropagation(); this.move(...m); }
};
const q33 = S => S === S33;

// ==== The sentences beside the other pictures
const CONV = [
  () => `(${I('A')}, ${I('B')}) = (−5, 2): ${I('A')} + ${I('B')} ≡ 1 and ${I('B')} ≡ 2 (mod 4). Every square has one color, the one its coefficients predict.`,
  s => { need(s.sign(1, 0, 1, 1) === -1 && s.sign(1, 0, 5, 2) === 1, 'the stripes at 67 and 289'); return `(${I('A')}, ${I('B')}) = (5, 2): ${I('A')} + ${I('B')} ≡ 3 (mod 4). The sign follows the parity of the variable with the even coefficient: rows on two squares, columns on the other two. On ${I('x')}² + 66${I('y')}², 67 = 1² + 66 · 1² gives −1 but 289 = 5² + 66 · 2² gives +1.`; },
  s => { need(s.sign(2, 2, 5, 1) === -1, 'the sign of 97 on 3x² + 22y² for (1, 4)'); return `(${I('A')}, ${I('B')}) = (1, 4): ${I('A')} + ${I('B')} ≡ 1, but ${I('B')} ≡ 0 (mod 4). Each square keeps one color. On 3${I('x')}² + 22${I('y')}² it is (2/3) = −1, whereas (3/1) = 1.`; }
];
const need = (ok, why) => { if (!ok) throw Error('Check failed: ' + why); };
const sumOf = a => a.reduce((x, y) => x + y, 0);

const panels = {
  bowls: {
    show(s) {
      if (!s) return; const k = Math.min(4, Math.floor(s.ribs * 4 + 1e-6)), key = 'o' + k; if (s.told === key) return; s.told = key;
      html(id('open-out'), k >= 4 ? `All ${fmt(sumOf(s.all))} admissible lights of the four bowls have the sign their coefficients predict.` : (f => `${formula(f)}: ${sym(f.r, 5)} = ${sym(f.c, 5)} = ${sgn(f.predict)}, and all ${fmt(s.all[k])} admissible lights agree.`)(S33.forms[k]));
    }
  },
  tiles: {
    made(s) { for (const b of $$('[data-ab]')) b.onclick = () => { s.scrub = false; s.use(+b.dataset.ab); A.request(); }; },
    show(s) { if (!s) return; const key = 'c' + s.state; if (s.told === key) return; s.told = key; for (const b of $$('[data-ab]')) press(b, +b.dataset.ab === s.state); html(id('conv-out'), CONV[s.state](s)); }
  },
  field: {
    show(s) {
      if (!s) return; const e = s.out, key = e > .8 ? 'all' : e < .3 ? 'one' : 'more'; if (s.told === key) return; s.told = key; const d = s.dishes[3];
      html(id('field-out'), key === 'all' ? `${s.qs.length} values of ${I('q')}, ${s.dishes.length} forms and ${fmt(s.lit)} admissible lights. Every one has the sign its coefficients predict.`
        : key === 'one' ? `${formula(d.f)} for ${I('q')} = 33, the form of the example 83: all ${fmt(d.lit)} admissible lights are ${sgn(d.f.predict)}, as ${sym(2, 5)} and ${sym(33, 5)} predict.`
        : `Around it, the forms of every ${I('q')} up to 281, each with its own ${I('A')} and ${I('B')}.`);
    }
  },
  bench: {
    made(s) { lab.s = s; s.use(lab.S, lab.k); s.select(lab.j); const d = lab.d; for (let i = 0; i < LAB; i++) if (d.sgn[i]) s.record(i, d.sgn[i]); s.pulse = -1; },
    run(dt) { return lab.tick(dt); },
    leave() { lab.stop(); }
  },
  ring: {
    show(s, act) {
      if (!s) return;
      if (act.variant === 'walk') { const w = s.front, key = 'w' + w.k; if (s.told === key) return; s.told = key; html(id('walk-out'), w.k < s.steps ? `Step ${w.k} of ${s.steps}: ${elt(w.P, w.Q)}, norm ${fmt(w.N)}.` : `Step ${s.steps} of ${s.steps}: ${elt(w.P, w.Q)}, norm 1,411 = 3 · 21² + 22 · 2².`); return; }
      const deg = Math.round(s.tau * s.theta * 180 / Math.PI * 10) / 10, key = 'f' + deg; if (s.told === key) return; s.told = key;
      html(id('factor-out'), s.tau < .01 ? 'The lights 1 and 3 + √−2 have norms 1 and 11.' : s.tau < .995 ? `Turned ${deg.toFixed(1)}° and stretched ${(3 ** (s.tau / 2)).toFixed(3)} times, on the way to 125.3° and √3 ≈ 1.732.` : '1 lands on −1 + √−2 and 3 + √−2 on −5 + 2√−2. Norms multiply: 1 × 3 = 3 and 11 × 3 = 33.');
    }
  },
  board: {
    made(s) { const ex = s.items[s.ex], o = square(S33, ex.f, ex.x, ex.y, ex.E, ex.F); s.example = o; },
    show(s) {
      if (!s) return; const done = s.fix > .97, key = (done ? 'done' : 'start') + PA.number; if (s.told === key) return; s.told = key; const o = s.example, moved = s.movers, n = s.used;
      html(id('direct-out'), done ? `All ${fmt(n)} inputs now stand on cells with symbol 1. For 67: ${I('M')} + ${I('X')} = 6, ${I('d')} = 3, ${I('v')} = 737, and ${I('m')} + ${I('X')}′ = ${num(o.sum)} ≡ −1 (mod 33).` : `${fmt(n)} inputs with ${I('u')} up to ${fmt(s.top)}. For ${fmt(moved)} of them ${I('M')} + ${I('X')} shares a factor with 33.`);
      const it = s.mine && s.items[s.you];
      html(id('direct-you'), !it ? '' : `The white light is one input for ${num(it.u)}, the admissible value nearest to ${num(PA.number)}. Its <span class="nb">${I('M')} + ${I('X')} = ${num(it.M + it.X)}</span>` + (it.d > 1 ? ` shares ${it.d} with 33. After the square, ${I('m')} + ${I('X')}′ ≡ ${it.to} (mod 33), and <span class="nb">(${it.to}/33) = 1</span>.` : ` ≡ ${it.k} (mod 33), and <span class="nb">(${it.k}/33) = 1</span>.`));
    }
  }
};

const KINDS = {bowls: Four, bench: Bench, ring: Ring, board: Board, tiles: Tiles, field: Field};
const A = new Acts({
  make: Object.fromEntries(Object.entries(KINDS).map(([kind, Kind]) => [kind, (world, slot, n) => new Kind(world, slot, n)])), panels,
  tap(i, s, act) {
    if (act.kind !== 'bench' || i < 0) return; const j = s.point(i); if (j < 0) return; const p = s.pts[j]; lab.point(p.x, p.y); A.bubble(s.tell(i)); return true;
  }
});
const words = () => { for (const e of $$('[data-fact]')) write(e, facts.either(PA.number)); const b = A.scenes.board; if (b) b.told = ''; };
document.addEventListener('pa:number', words);
lab.start(); words();
if (A.start()) { id('examples').querySelector('.view').addEventListener('keydown', e => lab.key(e), true); A.prepare(); }
