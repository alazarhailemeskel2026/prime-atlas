// Prime Atlas · the 14-bit covering problem. The wall, the pattern builder, the certificate check and the sentences beside each picture.
// Scrolling, camera, labels, pausing and stepping inside live in world/acts.js, the pictures in scenes.js, the counting in code.js.
// Every control also works without WebGL. Then only the pictures are missing.
import {Acts, $$, write, press, slide, script, clamp, motion} from '../world/acts.js';
import {bits} from '../world/scenes.js';
import {BEST17, Night, Rings, Wall, Sheets, Floors, Views, Net, Shaft} from './scenes.js';
import * as K from './code.js';
import * as M from '../world/math.js';
import * as facts from '../world/facts.js';

const PA = window.PA, {fmt, COUNT, SITES, guesses, pop} = M, id = s => document.getElementById(s), COVER = M.cover28, many = (n, one, more = one + 's') => `${fmt(n)} ${n === 1 ? one : more}`;
const redraw = () => A.request();

// ==== The wall
const lab = {
  list: [], t: K.tally([]), used: false, steps: [], width: 0,
  gain(x) { this.g ??= K.gains(this.t.times); return this.g[x]; },
  set(list, origin, said = '', now) {
    this.list = list; this.t = K.tally(list); this.g = null; const s = A.scenes.wall; if (s) { s.gain = x => this.gain(x); s.paintAll(list, this.t, origin, now); redraw(); }
    write(id('lab-said'), said); write(id('lab-bad'), ''); this.show();
  },
  // The visitor takes over. From then on scrolling leaves the list alone.
  mine(list, origin, said) { this.used = true; const s = A.scenes.wall; if (s) s.scrub = false; this.set(list, origin, said); },
  add(x) {
    if (this.list.includes(x)) { this.bad(`${bits(x)} is already guess ${this.list.indexOf(x) + 1}.`); return; } if (this.list.length >= 64) { this.bad('That is enough guesses. Take one back first.'); return; }
    const more = this.gain(x), k = this.list.length + 1; this.mine([...this.list, x], x, `Guess ${k} is ${bits(x)}. It lights ${more ? many(more, 'more window') : 'no new window'}.`);
  },
  remove(x) { const k = this.list.indexOf(x) + 1, before = this.t.dark; this.mine(this.list.filter(g => g !== x), x); write(id('lab-said'), `Guess ${k} is gone. ${this.t.dark === before ? 'No window goes dark.' : `${many(this.t.dark - before, 'window goes', 'windows go')} dark again.`}`); },
  bad(text) { write(id('lab-bad'), text); },
  // Always taking the best next guess, from an empty wall. Kept, because every step builds on the one before.
  greedy(k) { while (this.steps.length < k) { const {times} = K.tally(this.steps), b = K.best(times); if (!b.gain) break; this.steps.push(b.word); } return this.steps.slice(0, k); },
  auto(k) { if (this.used || k === this.list.length && this.list.every((g, i) => g === this.steps[i])) return; const l = this.greedy(k), old = k ? K.tally(l.slice(0, -1)).dark : 0; this.set(l, k ? l.at(-1) : null, k ? `Best guess ${k} lights ${fmt(old - K.tally(l).dark)} more windows.` : ''); },
  read(text) { const t = text.trim(), b = t.replace(/[\s_]/g, ''), n = t.replace(/^(\d{1,2})[,. ](\d{3})$/, '$1$2'); return /^[01]{14}$/.test(b) ? parseInt(b, 2) : /^(0|[1-9]\d{0,4})$/.test(n) && +n < COUNT ? +n : null; },
  show() {
    const {list, t} = this, n = list.length; write(id('n-guesses'), fmt(n)); write(id('n-guesses-of'), n === 1 ? 'guess' : 'guesses'); write(id('n-dark'), fmt(t.dark)); write(id('n-dark-of'), t.dark === 1 ? 'window dark' : 'windows dark'); write(id('n-repeats'), fmt(t.repeats)); write(id('n-repeats-of'), t.repeats === 1 ? 'repeat' : 'repeats');
    id('undo').disabled = id('clear').disabled = !n; id('best-next').disabled = !t.dark; this.curve();
  },
  // Dark windows after each guess on a square-root scale, and the part that no list can reach. In a very flat chart 688 has no room.
  curve() {
    const box = id('curve'), W = this.width || box.clientWidth, H = box.clientHeight; if (!W || !H) return; const {list} = this, last = Math.max(28, list.length), x = k => 6 + k * (W - 34) / last, y = d => 16 + (H - 38) * (1 - Math.sqrt(d / COUNT)), far = [COUNT];
    const seen = new Uint8Array(COUNT); let dark = COUNT; for (const g of list) { for (let m = 0; m < COUNT; m++) if (!seen[m] && pop[m ^ g] < 5) { seen[m] = 1; dark--; } far.push(dark); }
    const step = (x(1) - x(0)) / 2, edge = Array.from({length: 18}, (_, k) => `${k ? 'L' : 'M'}${(x(k) - (k ? step : 0)).toFixed(1)} ${y(K.least(k)).toFixed(1)}L${(x(k) + step).toFixed(1)} ${y(K.least(k)).toFixed(1)}`).join(''), n = list.length, way = far.map((d, k) => `${k ? 'L' : 'M'}${(x(k) - (k ? step : 0)).toFixed(1)} ${y(d).toFixed(1)}L${(x(k) + (k < n ? step : 0)).toFixed(1)} ${y(d).toFixed(1)}`).join('');
    const label = (k, d, text, cls, dx = 0, dy = -7, anchor = 'middle') => `<text x="${(x(k) + dx).toFixed(1)}" y="${(y(d) + dy).toFixed(1)}" text-anchor="${anchor}" class="${cls}">${text}</text>`;
    box.innerHTML = `<svg viewBox="0 0 ${W} ${H}" aria-hidden="true"><path class="no" d="${edge}L${(x(17) + step).toFixed(1)} ${y(0)}L${x(0)} ${y(0)}Z"/><path class="edge" d="${edge}L${(x(17) + step).toFixed(1)} ${y(0)}"/><path class="base" d="M${x(0)} ${y(0)}H${x(last)}"/><path class="way" d="${way}"/>${far.map((d, k) => `<circle class="${k === n ? 'now' : 'dot'}" cx="${x(k).toFixed(1)}" cy="${y(d).toFixed(1)}" r="${k === n ? 4.4 : 2}"/>`).join('')}<circle class="known" cx="${x(28).toFixed(1)}" cy="${y(0)}" r="4"/>`
      + label(16, 0, '16', '', 0, 17) + label(17, 0, '17', '', 2, 17, 'start') + label(28, 0, '28', 'known', 0, 17) + label(0, 0, '0', '', 0, 17) + label(8, 0, '8', '', 0, 17) + (y(0) - y(K.FEWEST) > 17 ? label(16, K.FEWEST, 'at least 688', 'lim', step - 5, 17, 'end') : '') + label(17, K.LEAST, 'at least 128', 'lim', step + 5, 4, 'start') + '</svg>';
    box.setAttribute('aria-label', `Dark windows after each guess: ${far.map(fmt).join(', ')}. Lists of 16 leave at least 688 and lists of 17 at least 128.`);
  }
};
id('guess-form').addEventListener('submit', e => { e.preventDefault(); const box = id('guess'), x = lab.read(box.value); if (x === null) { lab.bad('Enter 14 binary digits, or a whole number from 0 to 16,383.'); box.select(); return; } lab.add(x); });
id('best-next').onclick = () => { const b = K.best(lab.t.times); if (b.gain) lab.add(b.word); };
id('any-next').onclick = () => { if (lab.list.length >= 64) { lab.add(-1); return; } let x; do x = Math.floor(Math.random() * COUNT); while (lab.list.includes(x)); lab.add(x); };
id('undo').onclick = () => { if (lab.list.length) lab.remove(lab.list.at(-1)); };
id('clear').onclick = () => lab.mine([], null, '');
for (const b of $$('[data-list]')) b.onclick = () => b.dataset.list === 'best' ? lab.mine([...guesses], null, 'The best 16 leave 688 windows dark, the fewest possible.') : lab.mine([...COVER], null, 'The known 28 light every window.');
new ResizeObserver(e => { const w = Math.round(e[0].contentRect.width); if (w !== lab.width) { lab.width = w; lab.curve(); } }).observe(id('curve'));

// ==== The certificate. It is loaded once and evaluated in small slices.
let json = null, certificate = null, asked = null;
const pause = () => new Promise(r => setTimeout(r));
async function evaluate(data) { const c = new K.Certificate(data); let t = performance.now(); for (const _ of c.views()) if (performance.now() - t > 7) { await pause(); t = performance.now(); } return c; }
const ready = () => asked ??= (async () => { json = await (await fetch('covering-lab/cert128.json')).json(); const c = await evaluate(json); await pause(); for (const p of c.profiles) p.margin = c.margin(p); certificate = c; redraw(); return c; })().catch(e => { asked = null; throw e; });
const proof = {
  run: null, said: '',
  async start() {
    if (this.run) return; const go = id('check-run'); go.disabled = true; write(id('check-out'), 'Counting the views.');
    try { await ready(); const t = performance.now(), c = await evaluate(json), s = A.scenes.margins, order = s?.rows ?? certificate.profiles, twin = new Map(c.profiles.map(p => [p.n.join(), p])); this.run = {c, order, twin, done: 0, over: 0, low: Infinity, at: null, spent: performance.now() - t}; if (s) { s.lift(0); redraw(); } if (!A.stage || A.here.kind !== 'margins') while (this.run) { this.some(400); await pause(); } }
    catch (e) { console.error(e); write(id('check-out'), 'The certificate did not load. Please try again.'); go.disabled = false; }
  },
  some(n) {
    const r = this.run, end = Math.min(r.order.length, r.done + n); for (; r.done < end; r.done++) { const p = r.twin.get(r.order[r.done].n.join()), m = r.c.margin(p); if (m > 0) r.over++; if (m < r.low) { r.low = m; r.at = p; } } A.scenes.margins?.lift(r.done);
    if (r.done < r.order.length) { write(id('check-out'), `${fmt(r.c.all)} views, ${fmt(r.c.passed)} pass both tests. Checked ${fmt(r.done)} of ${fmt(r.order.length)}.`); return; }
    this.run = null; this.said = `Checked on this device: ${fmt(r.c.all)} views, ${fmt(r.c.passed)} pass both tests, ${fmt(r.over)} of ${fmt(r.order.length)} over the line. The closest asks for ${r.c.excess(r.low).toFixed(2)} repeats more than 8,750, a margin of ${fmt(r.low)} in the whole numbers of the certificate.`; write(id('check-out'), this.said); const go = id('check-run'); go.disabled = false; write(go, 'Run it again');
  }
};
id('check-run').onclick = () => proof.start();

// ==== The pattern builder. Offsets, example primes and the closest of the 16 guesses.
const prime = {
  word: null, near: K.tally(guesses).near, anchors: null, cells: [],
  load() { return this.asked ??= script('census.js').then(() => { this.anchors = window.PRIME_DATA.anchors; this.show(); redraw(); }, () => { this.asked = null; }); },
  build() { this.cells = SITES.map((s, j) => { const e = document.createElement('div'); e.className = 'bit'; e.innerHTML = `<small>+${s}</small><button type="button"></button><span></span>`; e.children[1].onclick = () => this.go(this.word ^ 1 << j); id('bits').append(e); return e; }); },
  // The visitor's number is a pattern too. It stays until another pattern is chosen.
  go(m) { this.word = m; const s = A.scenes.net; if (s && s.word !== m) { s.go(m); redraw(); } this.show(); },
  show() {
    const m = this.word, d = this.near[m], close = guesses.filter(g => pop[g ^ m] === d), g = close[0], p = this.anchors && BigInt(this.anchors[m]), name = v => v.toLocaleString('en-US'); write(id('anchor'), p ? name(p) : 'loading'); write(id('which'), `Pattern ${fmt(m)}, example prime`);
    this.cells.forEach((e, j) => {
      const a = m >> j & 1, b = g >> j & 1, [, button, low] = e.children; e.classList.toggle('bad', a !== b); write(button, String(a)); press(button, !!a); write(low, String(b));
      button.setAttribute('aria-label', `Offset +${SITES[j]}, ${p ? name(p + BigInt(SITES[j])) + ' is ' : ''}${a ? 'prime' : 'composite'}. Flip bit`); low.setAttribute('role', 'img'); low.setAttribute('aria-label', `Nearest guess at +${SITES[j]}, ${b}, ${a === b ? 'correct' : 'incorrect'}`);
    });
    const say = document.createElement('b'); say.textContent = `${d > 4 ? 'Miss' : 'Covered'} · ${many(d, 'error')}.`; id('feedback').replaceChildren(say, close.length > 1 ? ` The lower row shows one of ${close.length} equally close guesses.` : ' The lower row shows the closest guess.'); id('feedback').classList.toggle('missed', d > 4);
    id('branch').href = `cube/index.html#w=${m}`; id('jump').href = `Prime%20Atlas%20-%20Coordinates.html#patterns/first/four/space/simplex/${m}`; id('mine').disabled = m === PA.number;
    // The 89 integers from p to p + 88. Tall and gold is prime. Everything else is composite.
    const at = k => 4 + k * 10; id('stretch').innerHTML = `<svg viewBox="0 0 888 56" preserveAspectRatio="none">${Array.from({length: 89}, (_, k) => { const j = SITES.indexOf(k), on = k === 0 || j >= 0 && m >> j & 1; return `<rect x="${at(k) - (on ? 2.6 : 1)}" y="${on ? 2 : j >= 0 ? 32 : 46}" width="${on ? 5.2 : 2}" height="${on ? 52 : j >= 0 ? 22 : 8}" rx="1" fill="${on ? k ? '#ffbf77' : '#fff3e0' : j >= 0 ? '#8f9ca1' : '#4a565c'}"/>`; }).join('')}</svg>`;
  }
};
id('miss').onclick = () => { let i = prime.word; do i = (i + 1) % COUNT; while (prime.near[i] < 5); prime.go(i); };
id('new').onclick = () => prime.go((prime.word + 1 + Math.floor(Math.random() * (COUNT - 1))) % COUNT);
id('mine').onclick = () => prime.go(PA.number);

// ==== The eleven values that are still possible
const open = {
  k: 0, dark: Array.from({length: 11}, (_, i) => K.tally(COVER.slice(0, 18 + i)).dark),
  build() { id('values').append(...Array.from({length: 11}, (_, i) => { const b = document.createElement('button'); b.type = 'button'; b.textContent = String(18 + i); if (i === 10) b.className = 'sure'; b.setAttribute('aria-label', `The first ${18 + i} guesses of the known list`); b.onclick = () => { const s = A.scenes.shaft; if (s) { s.scrub = false; s.set(18 + i); redraw(); } this.show(18 + i); }; return b; })); },
  show(k) { if (k === this.k) return; this.k = k; [...id('values').children].forEach((b, i) => press(b, 18 + i === k)); const d = this.dark[k - 18]; write(id('open-out'), k === 28 ? 'All 28 guesses, and no window is dark' : `The first ${k} guesses leave ${fmt(d)} dark`); }
};

// ==== What each picture says
const panels = {
  night: { show(s) { if (!s) return; const w = s.extra; write(id('night-out'), w === null ? '16 guesses leave 688 windows dark, the fewest possible' : guesses.includes(w) ? 'Your number is one of the 16, so 688 stay dark' : `${w === s.n ? 'Your number as the' : w === BEST17 && s.scrub !== false ? 'The best' : 'This'} 17th guess ${w === BEST17 && w !== s.n ? 'for these 16 ' : ''}leaves ${fmt(s.dark)} dark`); } },
  rings: {
    made(s) { const bar = id('apart-by'); bar.oninput = () => { s.far(+bar.value); redraw(); }; },
    show(s) {
      if (!s) return; const bar = id('apart-by'), d = s.goal ?? s.apart, two = s.second > .5; if (document.activeElement !== bar && +bar.value !== d) bar.value = d; slide(bar, d, 1, 14); bar.setAttribute('aria-valuetext', many(d, 'position')); write(id('apart-name'), two ? 'Positions between the two guesses' : 'Add a second guess, 1 to 14 positions away');
      const lit = K.RINGS.slice(0, Math.min(5, Math.max(1, Math.round(s.reach)))).reduce((a, b) => a + b), both = K.shared(d); write(id('reach-out'), !two ? `${many(lit, 'window')} lit` : `${many(d, 'position')} apart, ${both ? `${both} windows shared` : 'nothing shared'}`);
      const e = pop[s.first ^ s.n]; write(id('reach-you'), e ? `Your number ${fmt(s.n)} is ${many(e, 'position')} away from the first guess, so that guess ${e > 4 ? 'does not light it' : 'lights it'}.` : `The first guess here is your number, ${fmt(s.n)}.`);
    }
  },
  wall: { made(s) { s.fill = k => lab.auto(k); s.gain = x => lab.gain(x); s.paintAll(lab.list, lab.t, null, true); } },
  sheets: { show(s) { if (!s) return; const k = s.landed; write(id('waste-out'), k > 15 && s.k > 15.99 ? '23,536 places, 7,840 of them repeats' : k ? `Guess ${k} lights ${fmt(s.fresh[k - 1])} new windows and ${fmt(K.BALL - s.fresh[k - 1])} again` : 'Every window is dark'); } },
  floors: {
    made(s) { id('floor-reset').onclick = () => { s.reset(); redraw(); }; },
    leave(s) { if (s.pick_) s.reset(); },
    show(s) { if (!s) return; const j = s.floor_, t = s.ones(j), all = !s.pick_ && s.r > 13.6; write(id('floor-out'), all ? '896 differences, but 1,080 are needed' : `Position ${j + 1}: ${many(t, 'one')} and ${many(16 - t, 'zero')}, ${s.pairs(j)} pairs differ`); id('floor-row').hidden = !s.pick_; }
  },
  margins: {
    run() { if (!proof.run) return false; proof.some(motion.reduced ? 1e4 : 11); return true; },
    leave() { if (proof.run) proof.some(1e4); },
    show(s) { if (!s || proof.run || proof.said || id('check-run').disabled) return; const n = clamp(Math.round(s.draw * s.rows.length), 0, s.rows.length); write(id('check-out'), n ? `${fmt(n)} of 2,426 mixes stand over the line. The closest asks for 0.63 repeats more than 8,750.` : 'Each light is one mix. An orange mix already leaves at least 128 windows dark on its own.'); }
  },
  net: { made(s) { if (prime.word !== null) { s.go(prime.word); s.step(0, true); } } },
  shaft: { show(s) { if (s) open.show(s.k); } }
};

const KINDS = {night: Night, rings: Rings, wall: Wall, sheets: Sheets, floors: Floors, margins: Views, net: Net, shaft: Shaft};
const A = new Acts({
  make: Object.fromEntries(Object.entries(KINDS).map(([kind, Kind]) => [kind, (world, slot, n) => { if (kind === 'margins' && !certificate) { ready().catch(() => {}); return null; } return new Kind(world, slot, n, {certificate}); }])), panels,
  tap(i, s, act) {
    if (i < 0) return;
    if (act.kind === 'night') { s.scrub = false; s.add(guesses.includes(i) ? null : i); }
    else if (act.kind === 'rings') { s.choose(i); A.bubble(''); return true; }
    else if (act.kind === 'wall') { lab.list.includes(i) ? lab.remove(i) : lab.add(i); A.bubble(''); return true; }
    else if (act.kind === 'floors') { const n = s.spot(i); if (n) { s.flip(n.g, n.j); A.bubble(''); return true; } }
    else if (act.kind === 'net' && i < COUNT) prime.go(i);
  }
});
const words = () => { for (const e of $$('[data-fact]')) write(e, facts.atLeast(PA.number)); if (prime.word === null || prime.word === prime.own) prime.go(PA.number); prime.own = PA.number; id('mine').disabled = prime.word === PA.number; };
prime.build(); open.build(); words(); document.addEventListener('pa:number', words); lab.show();
new IntersectionObserver((e, o) => { if (e.some(x => x.isIntersecting)) { prime.load(); o.disconnect(); } }, {rootMargin: '160% 0px'}).observe(id('experiment'));
if (A.start()) A.prepare(); else { lab.auto(16); open.show(28); write(id('night-out'), 'The best 17th guess for these 16 leaves 612 dark'); write(id('check-out'), '2,426 of 2,426 mixes stand over the line. The closest asks for 0.63 repeats more than 8,750.'); write(id('waste-out'), '23,536 places, 7,840 of them repeats'); write(id('floor-out'), '896 differences, but 1,080 are needed'); write(id('reach-out'), '1,471 windows lit'); }

// ==== Old addresses can name something inside a picture, for example #bits. Then the whole act comes into view.
const land = () => { const act = document.getElementById(location.hash.slice(1))?.closest('.say')?.closest('.act'); if (act && !matchMedia('(max-aspect-ratio: 1/1)').matches) scrollTo({top: act.getBoundingClientRect().top + scrollY, behavior: 'instant'}); };
addEventListener('hashchange', () => requestAnimationFrame(land));
if (performance.getEntriesByType('navigation')[0]?.type === 'navigate') { if (document.readyState === 'complete') requestAnimationFrame(land); else addEventListener('load', () => requestAnimationFrame(land)); }

// ==== The replay commands
id('copy').onclick = async () => {
  const s = id('commands'), b = id('copy'); try { await navigator.clipboard.writeText(s.textContent); write(b, 'Copied'); } catch { const r = document.createRange(); r.selectNodeContents(s); const q = getSelection(); q.removeAllRanges(); q.addRange(r); write(b, 'Selected'); }
  setTimeout(() => write(b, 'Copy'), 2200);
};
