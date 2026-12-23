// Prime Atlas · Conjecture C. The workbench and the sentences beside each picture.
// Scrolling, camera, labels, pausing and stepping inside live in world/acts.js, the pictures in scenes.js.
import {Acts, $$, write, html, press, slide} from '../world/acts.js';
import {Seats} from '../world/scenes.js';
import {Arena, Plane, Bench, Tests, Spindle, Branches, Race, BITS, TESTS, UNIT, form, fate, doublings, sparse} from './scenes.js';
import * as M from '../world/math.js';
import * as facts from '../world/facts.js';

const PA = window.PA, {fmt} = M, id = s => document.getElementById(s), K = k => `k\u00a0=\u00a0${k}`, minus = v => String(v).replace('-', '−'), many = (n, one, more = one + 's') => `${fmt(n)} ${n === 1 ? one : more}`;
const share = v => v >= .99995 ? '100%' : v >= .1 ? (v * 100).toFixed(1) + '%' : v >= .001 ? (v * 100).toFixed(2) + '%' : v > 0 ? 'less than 0.1%' : '0%';
const power = n => { const bits = [...n.toString(2)].map((b, i, all) => b === '1' ? 2 ** (all.length - 1 - i) : 0).filter(Boolean); return bits.map(fmt).join(' + '); };

// ==== The workbench: k bits, up to 24 rules, and the counts that have been left so far.
const MOST = 24, CYCLE = [0, 1, -1, 2, -2], KNOWN = {2: 4, 3: 7, 4: 12, 5: 21};
// Rule sets that leave a given count in a given dimension. A free bit doubles a count, and one rule with weights 2 keeps spare bits at 0.
const BASES = [
  {c: 1, k: 0, rules: []}, ...Array.from({length: 13}, (_, i) => ({c: 2 ** (i + 1) + 1, k: i + 2, rules: Array.from({length: i + 1}, (_, j) => [1, ...Array(j).fill(0), 1])})),
  {c: 7, k: 4, rules: [[2, 1, 1, -1]]}, {c: 11, k: 5, rules: [[2, 1, 1, 1, -1]]}, {c: 13, k: 5, rules: [[-1, 0, 1, 2, 1], [0, 1, 0, 1]]}, {c: 15, k: 5, rules: [[1, 1, 1, 1, -1]]}, {c: 19, k: 6, rules: [[2, 0, 2, -2, -1, -1], [0, 1, 0, 1]]}, {c: 21, k: 6, rules: [[1, 1, 1, 1, 1, -1]]},
  ...[[35, 6, 2], [126, 8, 3], [462, 10, 4], [1716, 12, 5], [6435, 14, 6]].map(([c, k, b]) => ({c, k, rules: [Array.from({length: k}, (_, i) => i < k - b ? 1 : -1)]})),
  {c: 55, k: 7, rules: [[1, 1, -1, 1, -1, -1], [0, -1, 0, 0, 1, 0, 1]]}, {c: 71, k: 8, rules: [[1, 1, -1, 0, 0, -1], [1, -2, 1, 1, 1, 1, -1, -1]]}, {c: 77, k: 8, rules: [[-2, -1, 1, 1, 0, 1, -1, 1], [-1, 0, 0, 0, 1, 0, 1]]}, {c: 87, k: 8, rules: [[0, 1, 0, -1, -1, 1, 1, -1], [0, 1, -1, 0, 0, 1], [1, 0, 0, 0, 1]]}, {c: 91, k: 8, rules: [[-2, -1, 1, 1, 0, 1, -1, 1], [1, 0, 0, 0, 1]]}, {c: 95, k: 8, rules: [[1, 1, -1, 0, 0, -1], [-1, 0, 1, 1, 1, 0, 1, -1]]}, {c: 105, k: 8, rules: [[1, -1, 1], [-1, 0, 0, 1, -1, 1, 1, -1]]}, {c: 110, k: 8, rules: [[1, -1, 1], [0, -1, 1, -1, 1, 1, -1, 1]]}
];
const recipe = (c, k) => { let best = null; for (const b of BASES) { const f = Math.log2(c / b.c); if (!Number.isInteger(f) || f < 0 || b.k + f > k) continue; const rules = b.rules.map(w => [...w]); if (b.k + f < k) rules.push(Array.from({length: k}, (_, i) => i < b.k + f ? 0 : 2)); if (!best || rules.length < best.length) best = rules; } return best; };
// An order on s points gives s bits, and one rule x_i − x_j whenever point i lies directly below point j. The corners that stay are its open sets.
// So the examples of the page about the first gap give rules for every count up to 6,910, and two orders side by side multiply their counts.
let orders = null; const load = () => orders ??= fetch('../first-gap/orders.json').then(r => { if (!r.ok) throw Error('orders.json'); return r.json(); }).then(d => d.orders).catch(e => { orders = null; throw e; });
const points = c => c > 6910 ? 99 : M.orderSize(c), split = (c, k) => { let best = null; for (let a = 1; a * a <= c; a++) if (c % a === 0) { const s = points(a) + points(c / a); if (s <= k && (!best || s < best.s)) best = {s, parts: a > 1 ? [a, c / a] : [c]}; } return best; };
const least = (c, from) => { for (let k = Math.max(1, from, M.dimension(c)); k <= BITS; k++) if (!barred(c, k) && (recipe(c, k) || split(c, k))) return k; return null; };
const byOrder = async ({s, parts}, k) => {
  const all = await load(), rules = []; let at = 0;
  for (const c of parts) { const down = all[c - 1]; down.forEach((d, j) => { const under = d ^ 1 << j; let top = under; for (let i = 0; i < j; i++) if (under >> i & 1) top &= ~(down[i] ^ 1 << i); for (let i = 0; i < j; i++) if (top >> i & 1) { const w = Array(k).fill(0); w[at + i] = 1; w[at + j] = -1; rules.push(w); } }); at += down.length; }
  if (s < k) rules.push(Array.from({length: k}, (_, i) => i < s ? 0 : 2)); return rules;
};
const barred = (c, k) => c > 2 ** (k - 1) && !M.attainable(c);                      // Groenland and Johnston, Theorem 1
const lab = {
  s: null, active: 0, seen: '', used: false, cells: [],
  take() { this.used = this.s.held = true; this.s.scrub = false; this.bad(''); },
  bad(text) { write(id('lab-bad'), text); }, say(text, go = null) { write(id('lab-said'), text); const b = id('lab-go'); b.hidden = !go; if (go) { write(b, `Show it with ${K(go[1])}`); b.onclick = () => this.leave(...go); } },
  use(k, rules, active = rules.length - 1) { this.turn = null; this.take(); this.s.use(k, rules); this.active = Math.max(0, active); this.say(''); A.request(); },
  copy() { return this.s.rules.map(w => [...w]); },
  empty(w) { return w.every(v => !v); },
  set(i, v) { const r = this.copy(); if (!r.length) r.push([]); const w = Array.from({length: BITS}, (_, j) => r[this.active][j] ?? 0); w[i] = v; r[this.active] = w; this.use(this.s.k, r, this.active); },
  add(w = []) { const r = this.copy(), last = r.length - 1; if (last >= 0 && this.empty(r[last])) r[last] = w; else if (r.length < MOST) r.push(w); else { this.take(); this.bad(`The workbench holds ${MOST} rules.`); return; } this.use(this.s.k, r); },
  random() { const k = this.s.k, n = Math.min(k, 2 + Math.floor(Math.random() * 3)), w = Array(k).fill(0), pool = Array.from({length: k}, (_, i) => i); for (let j = 0; j < n; j++) w[pool.splice(Math.floor(Math.random() * pool.length), 1)[0]] = [1, 1, 1, -1, -1, 2][Math.floor(Math.random() * 6)]; this.add(w); },
  drop() { const r = this.copy(); r.splice(this.active, 1); this.use(this.s.k, r, Math.min(this.active, r.length - 1)); },
  // Leave exactly c corners, or say why nobody can. Your own number goes on to the first dimension with an example.
  async leave(c, k = this.s.k, mine = false) {
    this.take(); id('want').value = fmt(c); const all = 2 ** k, turn = this.turn = {}, no = barred(c, k), ready = no ? null : recipe(c, k), order = no || ready ? null : split(c, k), to = no || !ready && !order ? least(c, k + 1) : null; if (k !== this.s.k) this.s.use(k, []);
    if (!ready && !order) {
      const why = !no ? `This page has no example for ${fmt(c)} with ${K(k)}. That alone does not rule it out.` : c > all * 3 / 4 ? `${fmt(c)} is impossible for ${K(k)}. A rule that removes any corner removes at least a quarter of them, so at most ${fmt(all * 3 / 4)} can stay.` : `${fmt(c)} is impossible for ${K(k)}. Groenland and Johnston proved it for the upper half.`;
      if (mine && to) { await this.leave(c, to); if (this.s.k === to && this.s.left === c) this.say(`${fmt(c)} is impossible for ${K(k)}. ${id('lab-said').textContent}`); return; }
      this.say(why + (to ? ` For ${K(to)} it is possible.` : c <= 6910 ? ` For ${K(points(c))} it is possible, but the workbench ends at ${K(BITS)}.` : ''), to && [c, to]); this.seen = ''; A.request(); return;
    }
    let r = ready; if (order) { this.say('Looking up an example …'); A.request(); try { r = await byOrder(order, k); } catch { if (this.turn === turn) { this.say(''); this.bad('The example could not be loaded. Try again in a moment.'); } return; } if (this.turn !== turn) return; }
    this.use(k, r); const from = !order ? '' : order.parts.length > 1 ? ` They come from two orders side by side, with ${fmt(order.parts[0])} and ${fmt(order.parts[1])} open sets.` : ` They come from an order on ${order.s} points with ${fmt(c)} open sets.`;
    this.say(r.length ? `For ${K(k)}, ${many(c, 'corner')} ${c === 1 ? 'stays' : 'stay'} with ${r.length === 1 ? 'this rule' : `these ${r.length} rules`}.${from}` : 'Without a rule every corner stays.');
  },
  show() {
    const s = this.s, k = s.k; if (s.key === this.seen && this.on === this.active) return; if (!this.used) this.active = Math.max(0, s.rules.length - 1); this.seen = s.key; this.on = this.active;
    write(id('dim'), String(k)); id('dim-less').disabled = k < 3; id('dim-more').disabled = k >= BITS; html(id('left-out'), `${fmt(s.left)} <small>of ${fmt(2 ** k)} corners stay</small>`);
    const list = s.rules.length ? s.rules : [[]]; this.active = Math.min(this.active, list.length - 1);
    id('rules').replaceChildren(...list.map((w, i) => { const b = document.createElement('button'); b.type = 'button'; b.innerHTML = this.empty(w) ? 'New rule' : form(w, true); b.setAttribute('aria-label', `Rule ${i + 1}: ${this.empty(w) ? 'no weights yet' : form(w)}`); press(b, i === this.active); b.onclick = () => { this.take(); this.active = i; A.request(); id('rules').children[i]?.focus(); }; return b; }));
    const field = id('rules'), chip = field.children[this.active].getBoundingClientRect(), around = field.getBoundingClientRect(); field.scrollTop += chip.bottom > around.bottom ? chip.bottom - around.bottom : Math.min(0, chip.top - around.top);      // the selected rule is in view
    const box = id('weights'); if (this.cells.length !== k) { this.cells = Array.from({length: k}, (_, i) => this.cell(i)); box.replaceChildren(...this.cells); box.style.setProperty('--k', k); }
    this.cells.forEach((b, i) => { const v = list[this.active][i] ?? 0; b.value = v; b.lastChild.textContent = minus(v); b.classList.toggle('on', !!v); b.setAttribute('aria-label', `Weight of x${i + 1} in rule ${this.active + 1}: ${minus(v)}`); });
    id('rule-drop').disabled = !s.rules.length; id('rule-clear').disabled = !s.rules.length; this.strip();
  },
  cell(i) {
    const b = document.createElement('button'); b.type = 'button'; b.innerHTML = `<small>x<sub>${i + 1}</sub></small><b>0</b>`; b.onclick = () => this.set(i, CYCLE[(CYCLE.indexOf(+b.value) + 1) % CYCLE.length]);
    b.onkeydown = e => { const v = +b.value, to = e.key === 'ArrowUp' ? Math.min(2, v + 1) : e.key === 'ArrowDown' ? Math.max(-2, v - 1) : /^[012]$/.test(e.key) ? +e.key : e.key === '-' && v ? -v : null; const go = {ArrowLeft: -1, ArrowRight: 1}[e.key]; if (go) { this.cells[i + go]?.focus(); e.preventDefault(); } else if (to !== null) { this.set(i, to); e.preventDefault(); } }; return b;
  },
  // All counts from 1 to 2^k in one line. Gold has been made, a gap is impossible.
  strip() {
    const s = this.s, k = s.k, c = id('strip'), w = c.clientWidth, h = c.clientHeight, all = 2 ** k, got = s.found.get(k); if (!w) return; const d = Math.min(2, devicePixelRatio || 1); c.width = Math.round(w * d); c.height = Math.round(h * d); const g = c.getContext('2d'), step = w / all; g.setTransform(d, 0, 0, d, 0, 0); g.font = `500 ${step > 30 ? 15 : 12.5}px "DM Sans", sans-serif`; g.textAlign = 'center'; g.textBaseline = 'middle';
    if (step >= 9) for (let n = 1; n <= all; n++) { const x = (n - 1) * step + 1, on = got.has(n), no = barred(n, k), v = step - 2; if (on) { g.fillStyle = '#ffbf77'; g.fillRect(x, 1, v, h - 2); } else if (!no) { g.fillStyle = '#ffffff14'; g.fillRect(x, 1, v, h - 2); } if (step > 17) { g.fillStyle = on ? '#140c02' : no ? '#5f6c72' : '#c8d0d3'; g.fillText(n, x + v / 2, h / 2 + 1); } }
    else { g.fillStyle = '#ffffff1f'; g.fillRect(0, h * .32, w / 2, h * .36); for (let n = all / 2 + 1; n <= all; n++) if (!barred(n, k)) { g.fillStyle = '#ffffff70'; g.fillRect(Math.min(w - 1.5, (n - 1) * step), h * .32, Math.max(1.5, step - 1), h * .36); } g.fillStyle = '#ffbf77'; for (const n of got) g.fillRect(Math.min(w - 2.5, (n - 1) * step), 0, Math.max(2.5, step - 1), h); }
    const list = [...got].sort((a, b) => a - b).map(fmt).join(', '); c.setAttribute('aria-label', `Counts from 1 to ${fmt(all)}. Made so far: ${list}.${k < 6 ? ` Impossible: ${Array.from({length: all}, (_, i) => i + 1).filter(n => barred(n, k)).join(', ') || 'none'}.` : ''}`);
    write(id('found-out'), KNOWN[k] ? `You have made ${got.size} of the ${KNOWN[k]} possible counts. ${KNOWN[k] < all ? 'A count without a box is impossible.' : `No count from 1 to ${all} is impossible.`}` : `You have made ${many(got.size, 'different count')}. In the upper half of the line, the gaps are impossible.`);
  },
  whole(text) { const t = text.trim().replace(/[\s,_]/g, ''), top = 2 ** this.s.k; if (!/^\d{1,6}$/.test(t)) return null; const v = +t; return v >= 1 && v <= top ? v : null; }
};

const side = (v, name) => { const c = Math.abs(v); return c === UNIT ? name : `${+(c / UNIT).toFixed(2)}${name}`; };
const equation = (P, Q) => { const a = P ? (P < 0 ? '−' : '') + side(P, 'x') : '', b = Q ? (a ? Q < 0 ? ' − ' : ' + ' : Q < 0 ? '−' : '') + side(Q, 'y') : ''; return 'z = ' + (a + b || '0'); };
const corner = n => `${fmt(n)} is ${n.toString(2).padStart(BITS, '0')} in binary.`;
const inBranch = (n, sizes) => { const b = n % M.COUNT >> 10, now = sizes[b]; return `${corner(n)} It lies in branch ${b.toString(2).padStart(4, '0')}, which ${now ? `holds ${fmt(now)} corners now` : 'is empty now'}.`; };
const tiers = new Map(), tier = k => { if (!tiers.has(k)) tiers.set(k, Seats.in(k)); return tiers.get(k); };

const panels = {
  seats: {
    made(s) {
      id('disc').oninput = e => { s.shrink(+e.target.value); A.request(); }; for (const b of $$('[data-powers]')) b.onclick = () => { s.sums(+b.dataset.powers); A.request(); };
    },
    show(s, act) {
      if (!s) return;
      if (act.variant !== 'limit') {
        const k = Math.round(s.walk), t = tier(k), far = s.lit < .5; write(id('open-out'), far ? '115 of 16,384 seats are gold' : `${fmt(t.can)} of ${many(t.of, 'count')} ${t.of === 1 ? 'is' : 'are'} possible`);
        html(id('open-of'), far ? 'for all dimensions up to 14' : k ? `${k > 1 ? `from ${fmt(2 ** (k - 1) + 1)} to ${fmt(2 ** k)}` : 'only 2'}, the upper half for <span class="nb"><i>k</i> = ${k}</span>` : 'for <i>k</i> = 0'); return;
      }
      const d = s.whole, u = s.powers, key = `${d}/${u}`; if (key === this.key) return; this.key = key; const at = id('disc'); at.value = d; slide(at, d, 0, 8); at.setAttribute('aria-valuetext', `The lowest 1/${2 ** d} of all counts`);
      write(id('disc-label'), d ? `Give away the lowest 1/${fmt(2 ** d)} of all counts` : 'Give away all counts'); for (const b of $$('[data-powers]')) press(b, +b.dataset.powers === u);
      for (const k of [14, 20, 40]) write(id('share-' + k), share(2 ** -d + sparse(k, d, u) / 2 ** k));
    }
  },
  plane: {
    made(s) {
      for (const b of $$('[data-plane]')) b.onclick = () => { s.set(...b.dataset.plane.split(',').map(Number)); A.request(); };
      for (const q of ['px', 'qy']) id(q).oninput = () => { s.set(+id('px').value, +id('qy').value); A.request(); };
    },
    show(s) {
      if (!s) return; const key = `${s.P},${s.Q}`; if (key === this.key) return; this.key = key; const hit = s.hits; write(id('plane-out'), equation(s.P, s.Q)); write(id('hits'), many(hit.length, 'vertex', 'vertices')); write(id('coords'), hit.map(v => `(${v.join(', ')})`).join(' · '));
      for (const b of $$('[data-plane]')) press(b, b.dataset.plane === key); for (const [q, v] of [['px', s.P], ['qy', s.Q]]) { const e = id(q); if (+e.value !== v) e.value = v; slide(e, v, -20, 40); e.setAttribute('aria-valuetext', minus(+(v / UNIT).toFixed(2))); }
    }
  },
  bench: {
    made(s) {
      lab.s = s; id('dim-less').onclick = () => lab.use(s.k - 1, lab.copy(), lab.active); id('dim-more').onclick = () => lab.use(s.k + 1, lab.copy(), lab.active);
      id('rule-add').onclick = () => lab.add(); id('rule-random').onclick = () => lab.random(); id('rule-drop').onclick = () => lab.drop(); id('rule-clear').onclick = () => lab.use(s.k, []);
      const box = id('want'); id('want-form').addEventListener('submit', e => { e.preventDefault(); const c = lab.whole(box.value); if (!c) { lab.take(); lab.say(''); lab.bad(`Enter a whole number from 1 to ${fmt(2 ** s.k)}.`); box.select(); return; } lab.leave(c); });
      for (const b of $$('[data-leave]')) b.onclick = () => { const [c, k, mine] = b.dataset.leave === 'mine' ? [PA.number, Math.max(2, M.dimension(PA.number)), true] : b.dataset.leave.split('/').map(Number); lab.leave(c, k, mine); };
      id('strip').onclick = e => { const b = e.currentTarget.getBoundingClientRect(); lab.leave(Math.min(2 ** s.k, Math.max(1, Math.ceil((e.clientX - b.left) / b.width * 2 ** s.k)))); };
      new ResizeObserver(() => lab.strip()).observe(id('strip')); document.fonts.ready.then(() => lab.strip());
    },
    show(s) { if (s) lab.show(); }
  },
  tests: {
    show(s) {
      if (!s) return; const {i, u} = s.turn, key = `${i}/${u > .66}`; if (key === this.key) return; this.key = key; html(id('tests-left'), `${fmt(s.left)} <small>of 16,384 corners left</small>`); html(id('tests-out'), `Test ${i + 1}: <span class="nb">${form(TESTS[i], true)}</span> must be 0 or 1.`);
    }
  },
  spindle: {
    made(s) {
      id('bars').append(...Array.from({length: 12}, (_, j) => { const r = j + 2, b = document.createElement('button'), v = s.gold(r + 1); b.type = 'button'; b.innerHTML = `<i></i>${r}`; b.onclick = () => { s.long(r); A.request(); }; return b; }));
      id('climb').onclick = () => { s.climb(); A.request(); }; id('uneven').onclick = () => { s.choose(!s.uneven); A.request(); };
    },
    show(s) {
      if (!s) return; const N = s.N, key = `${N}/${s.uneven}/${s.turns}`; if (key === this.key) return; this.key = key; const f = s.facts;
      [...id('bars').children].forEach((b, j) => { const g = s.gold(j + 3), v = g.pass / g.inputs; b.style.setProperty('--v', v); press(b, j + 2 === f.r); b.setAttribute('aria-label', `${j + 2} bits: ${share(v)} pass`); });
      write(id('pass-out'), `${share(f.pass / f.inputs)} pass`); write(id('pass-of'), `${fmt(f.pass)} of ${fmt(f.inputs)} assignments pass this test with ${f.r} bits. No test with ${f.r} bits lets more than ${fmt(f.best)} pass.`);
      write(id('climb-out'), f.met > 1 ? `This climb meets gold ${f.met} times.` : f.met ? 'This climb meets gold once.' : 'This climb never meets gold.'); press(id('uneven'), s.uneven);
    }
  },
  branches: {
    show(s) {
      if (!s) return; const n = s.now, key = n.join() + s.n; if (key === this.key) return; this.key = key; const live = n.filter(Boolean).sort((a, b) => b - a), all = live.reduce((a, b) => a + b, 0), times = [...new Set(live)].map(v => { const n = live.filter(w => w === v).length; return `${n > 1 ? `${n} × ` : ''}${fmt(v)}`; });
      write(id('sum-out'), `${(live.length > 7 ? times : live.map(fmt)).join(' + ')} = ${fmt(all)}`); write(id('sum-of'), `${live.length} of 16 branches still hold corners.`);
      write(id('branch-you'), inBranch(s.n, n));
    }
  },
  race: {
    made(s) { for (const b of $$('[data-slots]')) b.onclick = () => { s.use(+b.dataset.slots); A.request(); }; },
    show(s) {
      if (!s) return; const k = s.k, u = s.slots, key = `${k}/${u}`; if (key === this.key) return; this.key = key; for (const b of $$('[data-slots]')) press(b, +b.dataset.slots === u); const v = doublings(k, u);
      const gap = k - v, rare = gap < 3.4 ? `${share(2 ** -gap)} of the numbers are` : `1 number in ${gap < 20 ? fmt(Math.floor(2 ** gap)) : `2<sup>${Math.floor(gap)}</sup>`} is`;
      html(id('race-out'), `<span class="nb"><i>k</i> = ${k}: at most 2<sup>${v.toFixed(1)}</sup> sums,</span> <span class="nb">2<sup>${k}</sup> numbers</span>`); html(id('race-of'), k < s.cross ? `The bound says nothing yet. It falls below 2<sup><i>k</i></sup> at <span class="nb"><i>k</i> = ${s.cross}.</span>` : `Below 2<sup><i>k</i></sup> since <span class="nb"><i>k</i> = ${s.cross}.</span> At most ${rare} such a sum.`.replace('are such a sum', 'are such sums'));
    }
  }
};

const KINDS = {seats: Arena, plane: Plane, bench: Bench, tests: Tests, spindle: Spindle, branches: Branches, race: Race};
let grip = null;                                                                   // the edge at which the plane is pulled, false while a drag turns the cube
const A = new Acts({
  make: Object.fromEntries(Object.entries(KINDS).map(([kind, Kind]) => [kind, (world, slot, n) => new Kind(world, slot, n)])), panels,
  tap(i, s, act) { if (act.kind === 'plane' && grip) return true; },
  // Pull the plane at an upright edge. Over (1, 1) both slopes change. Anywhere else a drag turns the cube.
  drag(dx, dy, act) {
    const s = A.scenes.plane; if (act.kind !== 'plane' || !s) return false; const {world, pointer} = A.stage;
    if (grip === false) return false; if (!grip) { const hit = s.grips().map((g, i) => { const p = world.project(...g); return {i, d: p ? Math.hypot(p.x - pointer.x + dx, p.y - pointer.y + dy) : 1e9}; }).sort((a, b) => a.d - b.d)[0]; if (hit.d > 54 || pointer.kind === 'touch') return grip = false; const {i} = hit; grip = {i, v: [s.P, s.Q, s.P + s.Q][i], P: s.P, Q: s.Q, from: s.P + s.Q}; }
    const g = s.grips()[grip.i], a = world.project(...g), b = world.project(g[0], g[1] + .1, g[2]), per = Math.max(20, (a.y - b.y) * 10); const lim = (v, a = -20, b = 40) => Math.max(a, Math.min(b, v)); grip.v = lim(grip.v - dy / per * UNIT, ...grip.i > 1 ? [-40, 80] : []); let v = Math.round(grip.v); if (Math.abs(v - Math.round(v / UNIT) * UNIT) < 2) v = Math.round(v / UNIT) * UNIT;
    if (grip.i > 1) { const P = lim(Math.round(grip.P + (v - grip.from) / 2)); s.set(P, lim(v - P)); } else s.set(grip.i ? s.P : v, grip.i ? v : s.Q); return true;
  },
  release() { setTimeout(() => { grip = null; }); }
});
// The sentences about the visitor's number.
const words = () => {
  const n = PA.number, {test, value} = fate(n % M.COUNT), ones = M.pop[n]; for (const e of $$('[data-fact]')) write(e, facts.almostNone(n));
  write(id('tests-you'), `${corner(n)} ${value === null ? 'It passes all six tests.' : `Test ${test + 1} gives it the value ${minus(value)} and removes it.`}`);
  if (!A.scenes.branches) write(id('branch-you'), inBranch(n, Array(16).fill(1024)));
  write(id('limit-you'), `${fmt(n)}${ones > 1 ? ` = ${power(n)}` : ''} is ${ones === 1 ? 'a power of two' : `a sum of ${ones} powers of two`}.`);
};
document.addEventListener('pa:number', words); words();
if (A.start()) A.prepare();
