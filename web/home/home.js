// Prime Atlas · homepage. What is particular to this page: the drum that chooses your number, and the controls of each chapter.
// Scrolling, camera, labels, pausing and stepping inside live in world/acts.js.
import {Acts, $, $$, write, press, slide, script, clamp, lerp, motion} from '../world/acts.js';
import {SCENES, Seats, DIALS, formula, product} from '../world/scenes.js';
import {STEP} from '../world/forms.js';
import * as M from '../world/math.js';
import * as facts from '../world/facts.js';

const PA = window.PA, fmt = M.fmt; let number = PA.number;

// ==== What the page says about your number. Works without WebGL.
const shown = kind => A.scenes[kind];
const say = {...facts.ALL, always: facts.yourSet, itself: n => n === 1 ? 'It is neither prime nor composite.' : M.prime[n] ? 'It is prime.' : `It is ${product(n)}.`, every: n => facts.every(n, shown('graph')?.options.target), 'at-least': n => facts.atLeast(n, shown('tower')?.list), 'the-first': facts.theString, 'not-every': n => facts.notEvery(n, shown('forms')?.coins),
  'exactly-when': n => facts.exactlyWhen(n, shown('dial')?.now.g), 'prime-map': facts.primeMap, 'prime-cube': n => { const {on, word} = facts.pattern(n), s = cubeStarts; return s ? `Pattern ${fmt(n)} starts at ${BigInt(s[n]).toLocaleString('en-US')}, composite at +90, and again at ${BigInt(s[n + M.COUNT]).toLocaleString('en-US')}, prime at +90.` : `Pattern ${fmt(n)} is ${word}. ${on.length} of its 14 offsets are prime.`; }};
let cubeStarts = null, jobs = 0;
function words() {
  const job = ++jobs, list = $$('[data-fact]'), rows = $('#sentences'); number = PA.number;
  $('.numeral').classList.toggle('five', number > 9999);
  $('[data-cube]').href = `cube/index.html#w=${number}`;
  const steps = list.map(el => () => write(el, say[el.dataset.fact](number)));
  if (!rows.children.length) rows.append(...Object.keys(facts.CARD).map(k => { const d = document.createElement('div'), t = document.createElement('dt'), v = document.createElement('dd'); t.textContent = k.replace('-', ' '); d.append(t, v); return d; }));
  steps.push(...Object.keys(facts.CARD).map((k, i) => () => write(rows.children[i].lastChild, facts.CARD[k](number))));
  const next = () => { if (job !== jobs) return; const f = steps.shift(); if (!f) return; f(); (window.requestIdleCallback ?? setTimeout)(next); };
  next();
}

// ==== The world
const opening = () => A.scenes.drum?.u < 1, got = {}, asked = new Set(), assets = {
  lantern: async () => ({rules: await import('../world/rules.js')}),
  census: () => script('census.js'),
  views: async () => { const [data, image] = await Promise.all([fetch('views/views.json').then(r => r.json()), fetch('views/sheet.webp').then(r => r.blob()).then(b => createImageBitmap(b))]); return {data, image}; }
};
const make = Object.fromEntries(Object.keys(SCENES).map(kind => [kind, (world, slot, n) => {
  if (assets[kind] && !(kind in got)) { if (!asked.has(kind)) { asked.add(kind); assets[kind]().then(o => { got[kind] = o ?? {}; A.request(); if (kind !== 'views') A.prepare([kind], opening); }, () => setTimeout(() => asked.delete(kind), 4000)); } return null; }
  return new SCENES[kind](world, slot, n, got[kind] ?? {});
}]));

// The line from the big numeral to its light.
const path = $('#leader path'), big = $('.numeral');
function leader({A: s, a, t, p}) {
  let d = ''; const {stage} = A;
  if (a === 0 && t < .05 && p < .7 && s.spot && !A.list[0].view.tall && !A.depth) {
    stage.world.camera(stage.shot);
    const q = stage.world.project(...s.spot()), r = big.getBoundingClientRect(), y = r.top + r.height * .5, x = r.left + big.scrollWidth + 22;
    if (q && q.x > x + 40) { const k = Math.min(q.x - 14 - x, Math.abs(q.y - y)), up = Math.sign(q.y - y), l = Math.hypot(1, 1); d = `M${x} ${y}H${Math.max(x, q.x - 14 - k)}L${q.x - 12 / l} ${q.y - up * 12 / l}`; }
    path.style.opacity = .55 * (1 - p / .7) * (1 - t / .05);
  }
  if (path.getAttribute('d') !== d) path.setAttribute('d', d);
}

// ==== Turning the drum chooses your number
const roll = {on: false, n: number, v: 0, held: false};
function turn(dt) {
  if (!roll.on) return false;
  if (!roll.held) {
    if (Math.abs(roll.v) > 1.2) { roll.n += roll.v * dt; roll.v *= Math.exp(-dt * 2.1); }
    else { const to = Math.round(roll.n), d = to - roll.n; roll.v = 0; if (Math.abs(d) < .004) { roll.n = to; roll.on = false; settle(); } else roll.n += d * (1 - Math.exp(-dt * 14)); }
  }
  if (roll.n < 1 || roll.n > PA.MAX) { roll.n = clamp(roll.n, 1, PA.MAX); roll.v = 0; }
  const n = Math.round(roll.n); if (n !== number) { number = n; roll.dirty = true; PA.setNumber(n); }
  A.scenes.drum.near = roll.n; return true;
}
const itself = () => write($('[data-fact=itself]'), say.itself(number));
function settle(now) { if (roll.dirty) { roll.dirty = false; roll.on = now ? false : roll.on; adopt(); } }
function adopt() { number = PA.number; roll.n = number; words(); if (A.scenes.drum) A.scenes.drum.near = number; A.adopt(); }
document.addEventListener('pa:number', () => { if (roll.dirty) { number = PA.number; itself(); A.scenes.drum.number(number); big.classList.toggle('five', number > 9999); } else adopt(); });

// ==== The controls of each chapter
const out = id => $('#' + id), button = (act, name) => $(`#${act} [data-do=${name}]`);
const share = (a, b) => { const p = a / b * 100; return (p >= 10 ? p.toFixed(0) : p >= 1 ? p.toFixed(1) : p.toFixed(2)) + '%'; };
let sound = null;
const you = id => { const e = $(`#${id} [data-fact]`); write(e, say[id](number)); };
const panels = {
  lantern: {
    made(s) { const {R} = s, rule = {one: R.WAY[0], alternating: R.word('amamamamamamama'), least: R.WAY.at(-1)}; for (const k in rule) button('always', k).onclick = () => { s.scrub = false; s.show(rule[k]); A.request(); }; },
    show(s) { if (s) write(out('always-out'), `Largest closed family: ${fmt(s.best)} sets` + (s.best === s.R.LEAST ? '. No coloring can do better' : '')); }
  },
  graph: {
    made(s) {
      const bar = out('every-set'), play = button('every', 'play'), million = button('every', 'million');
      bar.oninput = () => { s.scrub = false; s.playing = false; press(play, false); s.pick(+bar.value); A.request(); };
      play.onclick = () => { s.playing = !s.playing; press(play, s.playing); if (s.playing) { s.scrub = false; s.count_ = s.set >= s.size.sets ? 1 : s.set; } A.request(); };
      million.onclick = () => { const on = million.getAttribute('aria-pressed') !== 'true'; press(million, on); write(million, on ? `Back to ${fmt(number)}` : 'Try 1,000,003'); s.scrub = false; s.playing = false; press(play, false); s.aim(on ? 1000003 : null); s.pick(on ? 500002 : number); A.request(); };
    },
    run(dt) { const s = A.scenes.graph; if (!s?.playing || A.here.kind !== 'graph') return false; s.count_ = Math.min(s.size.sets, s.count_ + dt * Math.max(8, s.size.sets / 11)); s.pick(Math.floor(s.count_)); if (s.count_ >= s.size.sets) { s.playing = false; press(button('every', 'play'), false); } return true; },
    leave(s) { s.playing = false; press(button('every', 'play'), false); if (s.options.target) { press(button('every', 'million'), false); write(button('every', 'million'), 'Try 1,000,003'); s.aim(null); } },
    show(s) { if (!s) return; const bar = out('every-set'); write(out('every-out'), `Set ${fmt(s.set)} of ${fmt(s.size.sets)}` + (s.options.target ? `, on ${s.size.vertices} vertices` : '')); if (+bar.max !== s.size.sets) bar.max = s.size.sets; if (+bar.value !== s.set && document.activeElement !== bar) bar.value = s.set; slide(bar, s.set, 1, s.size.sets); you('every'); }
  },
  seats: {
    made(s) { const bar = out('none-k'); bar.oninput = () => { s.scrub = false; s.tier(+bar.value > 5 ? +bar.value : 0); A.request(); }; },
    show(s) { if (!s) return; const bar = out('none-k'), v = s.k || 5; if (s.k) { const {can, of} = Seats.in(s.k); write(out('none-out'), `Dimension ${s.k}: ${can} of ${fmt(of)} seats are lit, ${share(can, of)}`); } else write(out('none-out'), `${s.s.lit} of 16,384 seats are lit`); if (+bar.value !== v) bar.value = v; bar.setAttribute('aria-valuetext', s.k ? `Dimension ${s.k}` : 'All dimensions'); slide(bar, v, 5, 14); }
  },
  tower: {
    made(s) {
      const best = [199, 217, 234, 244], go = f => () => { s.scrub = false; f(); A.request(); };
      button('at-least', 'seventeen').onclick = go(() => { if (s.list.length < 16 || s.list.length > 17) s.show(M.guesses, 0); s.show([...M.guesses, best[(best.indexOf(s.list[16]) + 1) % best.length]]); });
      button('at-least', 'known').onclick = go(() => s.show(M.cover28, 700));
      button('at-least', 'over').onclick = go(() => s.show(M.guesses));
    },
    show(s) { if (!s) return; const g = s.list.length, these = M.guesses.every((v, i) => v === s.list[i]), best = g === 17 && these && s.dark === 612; write(button('at-least', 'seventeen'), best ? 'Another best 17th guess' : 'Add the best 17th guess'); write(out('least-out'), !g ? 'No guesses yet, every window is dark' : best ? `Guess 17 is ${fmt(s.list[16])}. 612 windows stay dark, the fewest with these 16` : `${s.dark ? fmt(s.dark) : 'No'} ${s.dark === 1 ? 'window' : 'windows'} dark with ${g} ${g === 1 ? 'guess' : 'guesses'}` + (g === 16 && s.dark === 688 ? ', the fewest possible' : g === 28 && !s.dark ? '. A list of 28 has been known since 1993' : '')); you('at-least'); }
  },
  bowls: {
    show(s) { if (!s) return; if (!s.lit) { write(out('either-out'), 'Watch each bowl take one color'); return; } const b = s.b.bowls[s.lit - 1], v = b.sign > 0 ? '+1' : '−1'; out('either-out').className = b.sign > 0 ? 'teal' : ''; write(out('either-out'), `${formula(b.r, b.c)}: (${b.r}/5) = (${b.c}/5) = ${v}, and all ${fmt(b.lit)} admissible points shown agree`); }
  },
  dial: {
    made(s) { for (const b of $$('#exactly-when [data-do=dial]')) b.onclick = () => { s.use(+b.dataset.i); for (const o of $$('#exactly-when [data-do=dial]')) press(o, o === b); you('exactly-when'); A.request(); }; },
    show(s) { if (!s) return; const d = DIALS[s.which]; write(out('when-s'), String(d.s)); write(out('when-key'), d.inside ? 'Gold paths end at zero.' : 'Teal paths end at 9, not at zero.'); write(out('when-out'), d.inside ? `Some paths reach zero, so the real cube root of ${d.name} lies in the ring class field with index 2.` : `No path reaches zero, so the real cube root of ${d.name} is not in the ring class field with index 2. It first appears at index 3.`); }
  },
  harp: {
    made(s) {
      const add = button('the-first', 'point'), hear = button('the-first', 'sound');
      s.changed = () => { if (s.extra) sound?.pluck(17, 1.4); };
      add.onclick = () => { const on = add.getAttribute('aria-pressed') !== 'true'; press(add, on); if (on) s.ahead(); else { s.want = false; s.add(false); } A.request(); };
      hear.onclick = async () => { const on = hear.getAttribute('aria-pressed') !== 'true'; press(hear, on); if (on) { sound ??= new (await import('./sound.js')).Strings(); await sound.on(); sound.pluck(M.orderSize(Math.min(6910, number)) || 13); } else sound?.off(); };
    },
    run() { const s = A.scenes.harp; if (!s || !sound || A.here.kind !== 'harp') return false; const n = s.passing; if (n !== s.heard) { s.heard = n; sound.pluck(n === 6911 && !s.extra ? 0 : M.orderSize(n) || 0, .7); } return false; },
    leave(s) { s.stay(); s.add(false); press(button('the-first', 'point'), false); },
    show(s) { if (!s) return; const n = s.passing; write(out('first-out'), n === 6911 ? s.extra ? '6,911 open sets, on 17 points' : '6,911 is missing' : n > 6911 ? 'Beyond the first gap' : `Passing ${fmt(n)} open ${n === 1 ? 'set' : 'sets'}`); }
  },
  forms: {
    made(s) { button('not-every', 'eighth').onclick = () => { s.take(!s.coins); A.request(); }; },
    show(s) { if (!s) return; const b = button('not-every', 'eighth'); press(b, s.coins); write(b, s.coins ? 'Back to the forms' : 'Take one eighth'); write(out('sun-out'), s.s > .74 ? 'One eighth of four is ½' : s.s > .3 ? 'Four classes, four coins' : '16,384 forms, four classes'); you('not-every'); }
  },
  census: {
    made(s) {
      const step = d => { s.pick(s.k + d); A.request(); };
      button('prime-map', 'less').onclick = () => step(-1); button('prime-map', 'more').onclick = () => step(1);
      $('#prime-map .view').addEventListener('keydown', e => { const d = {Enter: 1, ']': 1, '[': -1}[e.key]; if (!d || e.ctrlKey || e.metaKey || e.altKey) return; e.preventDefault(); step(d); });
      for (const b of $$('#prime-map [data-do=shape]')) b.onclick = () => { s.form(b.dataset.shape, motion.reduced ? 0 : 1100); for (const o of $$('#prime-map [data-do=shape]')) press(o, o === b); A.request(); };
    },
    show(s) { if (s && s.k !== s.told) { s.told = s.k; write(out('map-out'), s.tell(s.k * 4)); } }
  },
  cube: {
    made(s) {
      for (const b of $$('#prime-cube [data-do=split]')) b.onclick = () => { s.scrub = false; s.want = +b.dataset.s; A.request(); };
      if (!cubeStarts) fetch('cube/switches-15.json').then(r => r.json()).then(d => { cubeStarts = s.starts = d.small; write($('#prime-cube [data-fact]'), say['prime-cube'](number)); }).catch(() => {}); else s.starts = cubeStarts;
    },
    run(dt) { const s = A.scenes.cube; if (!s || s.want == null) return false; const d = s.want - s.split; if (Math.abs(d) < .004 || motion.reduced) { s.open(s.want); s.want = null; return false; } s.open(s.split + d * (1 - Math.exp(-dt * 5))); return true; },
    leave(s) { s.want = null; },
    show(s) { if (!s) return; const v = Math.round(s.want ?? s.split); for (const b of $$('#prime-cube [data-do=split]')) press(b, +b.dataset.s === v); }
  },
  views: {
    made(s) {
      const box = out('find-views'), key = s.V.map(v => PA.fold(v[1] + ' ' + v[2] + ' ' + v[3])), run = () => {
        const words = PA.fold(box.value).split(' ').filter(Boolean), set = words.length ? new Set(key.flatMap((t, i) => words.every(w => /^#\d+$/.test(w) ? +w.slice(1) === s.V[i][0] : t.includes(w)) ? [i] : [])) : null;
        s.only(set); s.hits = set; write(out('views-out'), set ? `${fmt(set.size)} ${set.size === 1 ? 'view matches' : 'views match'}` : ''); if (set?.size) s.aim(set.values().next().value); else s.aim(null); A.request();
      };
      box.oninput = run; if (box.value) run();
      button('prime-patterns', 'surprise').onclick = () => { const list = s.hits?.size ? [...s.hits] : s.V.map((_, i) => i); open(s.V[list[Math.floor(Math.random() * list.length)]][0]); };
    }
  }
};
const open = id => { location.href = `views/index.html#at=${id}`; };
$('.find').addEventListener('submit', e => { e.preventDefault(); const q = out('find-views').value.trim(); location.href = 'views/index.html' + (q ? '#q=' + encodeURIComponent(q) : ''); });
for (const b of $$('[data-do=number]')) b.addEventListener('click', () => PA.openNumber());
$('[data-do=link]').addEventListener('click', async e => { const url = new URL('#n=' + number, PA.base).href; try { await navigator.clipboard.writeText(url); write(e.target, 'Link copied'); } catch { prompt('Link to your number', url); } setTimeout(() => write(e.target, 'Copy link'), 2200); });
$('[data-do=save]').addEventListener('click', async () => (await import('./card.js')).save(number));

// ==== Start
const homeHash = () => {
  const h = location.hash;
  if (h.startsWith('#prime-patterns?')) { location.replace('views/index.html#' + h.slice(16)); return; }                                  // the atlas returns here
  if (/^#(result|experiment|verify|bits|anchor|commands|feedback|branch|jump|miss|new|copy)$/.test(h)) { location.replace('covering.html' + h); return; }   // old bookmarks
  if (h === '#conjectures' || h === '#papers') $('#research').scrollIntoView();
};
addEventListener('hashchange', homeHash); homeHash();

const A = new Acts({
  make, panels, low: .145, follow: false, before: turn, after: leader, still: () => A.scenes.drum?.finish(),
  arrive: (act, old) => { if (old.i === 0 && roll.dirty) settle(true); },
  tap(i, s, act) {
    if (act.i === 0 && s.u < 1) { s.finish(); return true; }
    if (i < 0) return;
    if (act.kind === 'drum') { if (i > 0) { roll.n = i; roll.on = false; PA.setNumber(i); } A.stage.hover(-1); return true; }                      // it turns to that number, which now stands in the title
    if (act.kind === 'lantern') s.flip(M.pop[i]);
    else if (act.kind === 'tower') { s.scrub = false; if (s.list.length >= 28) s.show(M.guesses, 0); s.guess(i); }
    else if (act.kind === 'census') s.pick(i >> 2);
    else if (act.kind === 'harp') sound?.pluck(M.orderSize(i) || 0, 1.2);
    else if (s.V) { open(s.V[i][0]); return true; }
  },
  drag(dx, dy, act) {
    if (act.i !== 0) return false; const s = A.scenes.drum, {world, view} = A.stage; if (s.u < 1) s.finish();
    const px = world.height * .5 * world.k / Math.max(.3, view.dist - 1) * STEP; if (!roll.on) { roll.n = number; roll.on = true; } roll.held = true;
    const now = performance.now(), d = -dx / px; roll.n += d; roll.v = lerp(roll.v, d / Math.max(.004, (now - (roll.t || now - 16)) / 1000), .35); roll.t = now; return true;
  },
  release() { if (!roll.on) return; roll.held = false; if (performance.now() - roll.t > 90) roll.v = 0; roll.v = clamp(roll.v, -900, 900); A.request(); }
});
if (A.start()) {
  $('#start .view').addEventListener('keydown', e => { const d = {ArrowLeft: -1, ArrowRight: 1, ArrowUp: -210, ArrowDown: 210, PageUp: -2100, PageDown: 2100}[e.key]; if (!d) return; e.preventDefault(); e.stopImmediatePropagation(); A.scenes.drum.finish(); PA.setNumber(clamp(number + d, 1, PA.MAX)); }, true);
  const {drum} = A.scenes; let seen = false; try { seen = sessionStorage.getItem('pa-seen') === '1'; sessionStorage.setItem('pa-seen', '1'); } catch {}
  if (!seen && !motion.paused && scrollY < 40 && !location.hash) drum.intro();
  addEventListener('scroll', () => { if (scrollY > innerHeight * .3) drum.finish(); }, {passive: true});
  A.prepare(A.kinds.filter(k => k !== 'views'), opening);
  PA.home = {stage: A.stage, scenes: A.scenes, acts: A.list, roll};
}
words();
