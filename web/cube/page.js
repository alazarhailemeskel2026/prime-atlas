// Prime Atlas · the prime cube. The switches, the comparison and the sentences beside each picture.
// Scrolling, camera, labels, pausing and stepping inside live in world/acts.js, the pictures in scenes.js.
import {Acts, $, $$, write, press, slide, clamp, lerp} from '../world/acts.js';
import {Bowl, Cube, D, Strands, cellOf, patternAt, places, read} from './scenes.js';
import * as M from '../world/math.js';

const PA = window.PA, {COUNT, SITES, fmt} = M, id = s => document.getElementById(s), VIEWS = ['history', 'cube', 'split'];
const list = a => a.length < 2 ? a.join('') : a.slice(0, -1).join(', ') + ' and ' + a.at(-1), plus = m => list(places(m).map(d => '+' + d));

// ==== A small factor, when there is one. Exact for numbers of any size.
const small = []; for (let n = 2; small.length < 9600; n++) { let ok = true; for (const p of small) { if (p * p > n) break; if (n % p === 0) { ok = false; break; } } if (ok) small.push(n); }
function split(n) { for (const p of small) { const b = BigInt(p); if (b * b > n) break; if (n % b === 0n) return `${fmt(p)} × ${fmt(n / b)}`; } return ''; }

// ==== The switches
const lab = {
  s: null, m: PA.number % COUNT, view: 2, one: false, used: false, wrong: 0,
  say(text) { write(id('said'), text); }, bad(text) { write(id('bad'), text); if (text) this.say(''); },
  // One pattern everywhere: picture, switches, outcomes, address.
  choose(m, quiet) {
    this.m = m; this.bad(''); if (!quiet) { this.used = true; this.say(''); } const s = this.s; if (s) { s.follow = !this.used; s.choose(m); } this.pair(); this.paint(); if (!quiet) this.link(); A.request();
  },
  // The comparison of the two windows follows the chosen pattern.
  pair() { const s = A.scenes.strands, own = PA.number % COUNT; if (s && s.m !== this.m) s.set(this.m); write(id('whose'), this.m === own ? 'your pattern' : `pattern #${fmt(this.m)}`); },
  paint() {
    const {m} = this, bits = M.word(m); if (document.activeElement !== id('pattern')) id('pattern').value = fmt(m);
    [...id('bits').children].forEach((b, j) => { const on = bits[j] === '1', d = SITES[j]; write(b.firstChild, bits[j]); press(b, on); b.setAttribute('aria-label', `Offset +${d} is ${on ? 'prime' : 'composite'} for both starts. Switch it.`); b.title = `${fmt(D.starts[m + COUNT] + BigInt(d))} and ${fmt(D.starts[m] + BigInt(d))} are both ${on ? 'prime' : 'composite'}.`; });
    for (const end of [0, 1]) { const p = D.starts[m + end * COUNT], q = p + 90n, f = end ? '' : split(q); write(id('p' + end), fmt(p)); write(id('n' + end), fmt(q)); id('old' + end).hidden = p > D.starts[m + (1 - end) * COUNT]; if (!end) write(id('f0'), f ? '= ' + f : ''); }
    const [x, y, z] = cellOf(m); id('origin').href = `../Prime%20Atlas%20-%20Coordinates.html#patterns/first/cube/c14/${m ^ 256}/${m}/2/0/bit8/1`;
    write(id('location'), `Pattern #${fmt(m)} sits at (${x}, ${y}, ${z}) in the original map. Its prime ending is at (${x}, ${y}, ${M.childZ(z, 1)}) and its composite ending at (${x}, ${y}, ${M.childZ(z, 0)}) in the 15-bit cube.`);
    id('layer').value = z; slide(id('layer'), z, 0, 15); write(id('layer-name'), `Layer ${z} of the 14-bit cube, 1,024 patterns`);
  },
  arrange(name) { this.view = VIEWS.indexOf(name); this.used = true; $$('[data-view]').forEach(b => press(b, b.dataset.view === name)); if (this.s) this.s.view = this.view; this.act(); this.link(); },
  isolate(on) { this.one = on; press(id('isolate'), on); id('layer-row').hidden = !on; if (this.s) this.s.layer = on; this.act(); this.link(); },
  act() { const s = this.s; if (!s) return; s.was = -1; A.request(); },
  link(now) { PA.address('#w=' + this.m + (this.view === 2 ? '' : '&view=' + VIEWS[this.view]) + (this.one ? '&layer=1' : ''), now); },
  // X, Y and Z walk to the next cell. One step changes one place.
  walk(axis, by) { const c = cellOf(this.m); c[axis] += by; if (c[axis] < 0 || c[axis] >= (axis === 2 ? 16 : 32)) { this.say('That is the edge of the cube.'); return; } const m = patternAt(...c), d = SITES[31 - Math.clz32(m ^ this.m)]; this.choose(m); this.say(`One step changed one place: +${d} is now ${M.word(m)[SITES.indexOf(d)] === '1' ? 'prime' : 'composite'}.`); },
  enter() { const t = id('pattern').value.trim().replace(/[\s,_#]/g, ''); if (!/^\d{1,5}$/.test(t) || +t >= COUNT) { this.bad('Enter a pattern number from 0 to 16,383.'); id('pattern').select(); return; } id('pattern').blur(); this.choose(+t); this.paint(); }
};

// ==== The comparison of the two windows, one offset at a time
const compare = {
  show(s) {
    const d = s.offset, key = d + '/' + s.m; if (key === this.seen) return; this.seen = key; id('offset').value = d; slide(id('offset'), d, 0, 90);
    write(id('offset-label'), (d ? 'Offset +' + d : 'Start') + (d === 90 ? '. Different' : '. Match'));
    for (const end of [1, 0]) { const p = s.ends()[end] + BigInt(d), yes = s.prime(d, end), f = yes ? '' : split(p); const e = id('value' + end); e.className = 'c' + (yes ? ' teal' : d === 90 ? ' gold' : ' none'); write(e, `${fmt(p)} is prime`); if (!yes) write(e, f ? `${fmt(p)} = ${f}` : `${fmt(p)} is composite`); }
  }
};

const panels = {
  cube: {
    made(s) { lab.s = s; s.view = lab.view; s.layer = lab.one; if (lab.used) { s.follow = false; s.choose(lab.m); } },
    show(s, act) {
      if (!s) return;
      if (act.variant === 'every') { const i = s.level, bits = M.word(s.n % COUNT), left = 2 ** (14 - i), key = i + '/' + s.n; if (key === this.seen) return; this.seen = key; [...id('typed').children].forEach((e, j) => { write(e.firstChild, j < i ? bits[j] : '·'); e.className = j < i ? bits[j] === '1' ? 'on' : 'off' : ''; }); write(id('left'), left === 1 ? `One pattern is left, #${fmt(s.n % COUNT)}` : `${fmt(left)} patterns left`); }
      else if (act.variant === 'split') { const f = s.goal, t = f < .04 ? '16,384 patterns' : f < 1 ? 'Each pattern divides into two starts' : f < 1.5 ? '32,768 starts in one cube' : '16,384 prime endings, 16,384 composite endings'; write(id('split-out'), t); }
    }
  },
  strands: { made(s) { s.set(lab.m); }, show(s) { if (s) compare.show(s); }, leave(s) { compare.seen = ''; } },
  bowl: { show(s) { if (!s) return; const k = clamp(Math.round(s.front), -1, 14); if (k === this.k) return; this.k = k; const ways = k < 0 ? 0 : [1, 14, 91, 364, 1001, 2002, 3003, 3432, 3003, 2002, 1001, 364, 91, 14, 1][k]; write(id('bowl-out'), k < 0 ? '' : `${k} of the 14 places prime: ${fmt(ways)} ${ways === 1 ? 'pattern' : 'patterns'}, ${fmt(2 * ways)} starts`); } }
};

const A = new Acts({
  make: {cube: (w, slot, n) => new Cube(w, slot, n), strands: (w, slot, n) => new Strands(w, slot, n), bowl: (w, slot, n) => new Bowl(w, slot, n)}, panels,
  // The pattern chosen at the switches stays there. Everywhere else the cube shows yours.
  arrive(act) { const s = A.scenes.cube; if (s && act.variant === 'lab') { s.follow = !lab.used; s.choose(lab.used ? lab.m : s.n % COUNT); } else if (s) s.follow = true; },
  tap(i, s, act) { if (i >= 0 && act.variant === 'lab') { lab.choose(i % COUNT); A.bubble(s.tell(i)); return true; } }
});

// ==== Wiring
id('bits').append(...SITES.map((d, j) => { const b = document.createElement('button'), s = document.createElement('small'); b.type = 'button'; s.textContent = '+' + d; b.append(document.createElement('span'), s); b.onclick = () => lab.choose(lab.m ^ 1 << j); return b; }));
id('typed').append(...SITES.map(d => { const e = document.createElement('li'), s = document.createElement('small'); s.textContent = '+' + d; e.append(document.createElement('span'), s); return e; }));
const jump = act => { const a = A.list.find(a => a.id === act); if (A.stage) scrollTo({top: lerp(a.enter, a.leave, .4), behavior: 'instant'}); else a.el.scrollIntoView({behavior: 'instant'}); };
function wire() {
  id('choose').addEventListener('submit', e => { e.preventDefault(); lab.enter(); });
  id('prev').onclick = () => lab.choose((lab.m + COUNT - 1) % COUNT); id('next').onclick = () => lab.choose((lab.m + 1) % COUNT); id('random').onclick = () => lab.choose((lab.m + 1 + Math.floor(Math.random() * (COUNT - 1))) % COUNT); id('mine').onclick = () => lab.choose(PA.number % COUNT); for (const b of $$('[data-set]')) b.onclick = () => lab.choose(+b.dataset.set);
  for (const b of $$('[data-view]')) b.onclick = () => lab.arrange(b.dataset.view); id('isolate').onclick = () => lab.isolate(!lab.one);
  id('layer').oninput = () => { const [x, y] = cellOf(lab.m); lab.choose(patternAt(x, y, +id('layer').value)); };
  id('share').onclick = async () => { lab.link(true); try { await navigator.clipboard.writeText(location.href); lab.say(`Link copied for pattern #${fmt(lab.m)}`); const b = id('share'); write(b, 'Link copied'); clearTimeout(lab.copied); lab.copied = setTimeout(() => write(b, 'Copy link'), 2500); } catch { lab.say(location.href); } };
  id('offset').oninput = () => { const s = A.scenes.strands; if (!s) return; s.go(+id('offset').value); A.request(); };
  for (const b of $$('[data-example]')) b.onclick = () => { lab.isolate(false); lab.arrange('split'); lab.choose(+b.dataset.example); jump('lab'); };
  $('#lab .view').addEventListener('keydown', e => { const axis = 'xyz'.indexOf(e.key.toLowerCase()); if (axis < 0 || e.key.length > 1 || e.ctrlKey || e.metaKey || e.altKey) return; e.preventDefault(); lab.walk(axis, e.shiftKey ? -1 : 1); });
}
// Old addresses: #w=148&view=cube&layer=1
function address(first) {
  const q = new URLSearchParams(location.hash.slice(1)), w = q.get('w'); if (w === null) return; const ok = /^\d{1,5}$/.test(w) && +w < COUNT;
  lab.used = true; lab.view = Math.max(0, VIEWS.includes(q.get('view')) ? VIEWS.indexOf(q.get('view')) : 2); lab.one = q.get('layer') === '1'; $$('[data-view]').forEach((b, i) => press(b, i === lab.view)); press(id('isolate'), lab.one); id('layer-row').hidden = !lab.one;
  if (lab.s) { lab.s.view = lab.view; lab.s.layer = lab.one; } lab.choose(ok ? +w : 148, true); lab.used = true; if (lab.s) lab.s.follow = false; lab.act(); jump('lab'); if (first) requestAnimationFrame(() => jump('lab'));
}
const words = () => {
  const m = PA.number % COUNT, k = M.pop[m]; for (const e of $$('[data-fact]')) write(e, `Your number is pattern #${fmt(m)}. ` + (k ? `Of its 14 places, ${k === 1 ? 'one is prime' : k === 14 ? 'all are prime' : k + ' are prime'}: ${plus(m)}.` : 'None of its 14 places is prime.'));
  for (const e of $$('[data-starts]')) e.innerHTML = [1, 0].map(end => `<span class="nb ${end ? 'teal' : 'gold'}">${fmt(D.starts[m + end * COUNT])} <small>${end ? 'prime' : 'composite'} at +90</small></span>`).join(' '); if (!lab.used) lab.choose(m, true);
};

try {
  const answer = await fetch('switches-15.json'); if (!answer.ok) throw Error(answer.status); read(await answer.json());
  wire(); words(); document.addEventListener('pa:number', words); if (A.start()) A.prepare(); address(true); addEventListener('hashchange', () => address());
} catch (e) { console.error(e); document.documentElement.classList.add('world-off', 'no-data'); }
