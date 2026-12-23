// Prime Atlas · the 939 views as one spiral of pictures.
// The page scrolls normally. Scrolling walks along the spiral, dragging moves the pictures with your hand,
// a click flies to one picture. The same views are in the page as an ordinary list of links.
import {clamp, lerp, smooth, smoother, supported} from '../world/engine.js';
import {Stage, motion} from '../world/stage.js';

const root = document.documentElement, PA = window.PA, $ = s => document.querySelector(s), $$ = s => [...document.querySelectorAll(s)], fmt = PA.fmt;
root.classList.add('world-on');                                                    // this script has arrived, see ui/first.js
const TAU = Math.PI * 2, wrap = d => ((d + Math.PI) % TAU + TAU) % TAU - Math.PI, write = (el, t) => { if (el.textContent !== t) el.textContent = t; };
const W = .315, H = .21, CELL = .715, ROW = .6, FOV = .62;                         // half size of a picture, and one place on the wall
const cards = $$('#list a[data-view]'), sections = $$('#list section'), query = $('#q'), topic = $('#topic'), panel = $('#card'), road = $('#road');
const tall = matchMedia('(max-aspect-ratio: 1/1)');

// ==== Views, in the order of the page: by subject.
const V = cards.map((a, i) => { const s = a.closest('section'); return {i, a, id: +a.dataset.view, subject: s.dataset.subject, title: a.querySelector('b').textContent, text: a.querySelector('span').textContent}; });
for (const v of V) { v.name = PA.fold(v.subject + ' ' + v.title); v.key = PA.fold(v.subject + ' ' + v.title + ' ' + v.text); }
const byId = new Map(V.map(v => [v.id, v])), subjects = sections.map(s => ({el: s, name: s.dataset.subject, views: V.filter(v => v.subject === s.dataset.subject)}));
const state = {q: '', within: '', at: null, list: !supported()};                    // within: a subject that narrows the search
let found = V, blocks = [], columns = 0;

function match(text, within) {
  const words = PA.fold(text).split(' ').filter(Boolean); if (!words.length) return V;
  const hit = V.filter(v => (!within || v.subject === within) && words.every(w => /^#\d+$/.test(w) ? +w.slice(1) === v.id : v.key.includes(w)));
  return hit.map(v => [words.every(w => v.name.includes(w)) ? 0 : 1, v]).sort((a, b) => a[0] - b[0] || a[1].i - b[1].i).map(x => x[1]);
}
const params = v => { const p = new URLSearchParams(); if (!state.q || state.within) p.set('topic', v.subject); if (state.q) p.set('q', state.q); return p.toString(); };
const model = (v, mode = 'view') => `../atlas/index.html#${mode}=${v.id}&from=patterns&${params(v)}`;
// The atlas shows these words at once, before its own data has arrived.
const carry = v => { try { sessionStorage['pa-view'] = JSON.stringify([v.id, v.subject, v.title, v.text]); } catch {} }, open = v => { carry(v); location.href = model(v); };
for (const v of V) v.a.addEventListener('click', () => carry(v)); $('#card-open').addEventListener('click', () => state.at && carry(state.at));
// Opening a picture from the wall is a step of its own, so the browser's Back button leads to the same place on the wall.
let skip = false;
function remember(step) {
  const p = new URLSearchParams(); if (state.list && supported()) p.set('list', 1); if (state.within) p.set('topic', state.within); if (state.q) p.set('q', state.q); else if (state.at && !state.list) p.set('topic', state.at.subject); if (state.at) p.set('at', state.at.id);
  const h = p.toString(), to = h ? '#' + h : location.pathname + location.search; try { if (step) history.pushState({wall: true}, '', to); else history.replaceState(state.at ? history.state : null, '', to); } catch {}
}

// ==== The search answers in both forms
function search(text, keep) {
  state.q = text.trim(); if (!state.q) state.within = ''; found = match(state.q, state.within); const on = new Set(found), n = found.length;
  for (const v of V) { v.a.hidden = !on.has(v); v.a.href = model(v); } for (const s of subjects) s.el.hidden = !s.views.some(v => on.has(v));
  write($('#count'), n === V.length ? '939 views' : n ? `${fmt(n)} ${n === 1 ? 'view matches' : 'views match'}` : 'Nothing matches');
  $('#none').hidden = n > 0; $('#surprise').disabled = $('#play').disabled = !n; root.classList.toggle('finding', !!state.q); if (!n) write($('#none b'), `Nothing matches “${state.q}”${state.within ? ` in ${state.within}` : ''}.`);
  if (state.q || state.list) current(null); world?.arrange(); if (!keep) { if (state.at && !on.has(state.at)) close(true); remember(); }
}
let due = 0; query.addEventListener('input', () => { clearTimeout(due); due = setTimeout(() => { search(query.value); world?.enter(); }, 90); });
$('#bar').addEventListener('submit', e => { e.preventDefault(); clearTimeout(due); if (query.value.trim() !== state.q) search(query.value); if (!found.length) return; if (state.list || !world) open(found[0]); else show(found[0]); });
for (const b of $$('[data-try]')) b.addEventListener('click', () => { query.value = b.dataset.try; state.within = ''; search(query.value); world?.enter(); query.focus({preventScroll: true}); });
$('#surprise').addEventListener('click', () => { const v = found[Math.floor(Math.random() * found.length)]; if (!v) return; if (state.list || !world) open(v); else show(v); });

// ==== Subjects: the menu in the bar and the list on the left lead to the same places
const rail = $$('#rail a');
// During a search a subject narrows it, as long as something is left. Otherwise the subject opens.
const goSubject = name => {
  if (state.q && (!name || match(state.q, name).length)) { state.within = name; close(true); search(query.value); if (state.list || !world) scrollTo({top: 0, behavior: 'instant'}); else world.enter(); return; }
  const s = subjects.find(s => s.name === name); if (!s) return; if (state.q) { query.value = ''; search(''); } if (state.list || !world) land(s.el); else { const was = state.at; close(true); if (was) remember(); world.visit(s.name); }
};
// The list is laid out only where you look, so its height changes on the way. Three frames settle that.
const land = (el, block = 'start') => { let n = 0; const go = () => { el.scrollIntoView({block, behavior: 'instant'}); if (++n < 4) requestAnimationFrame(go); }; go(); };
topic.addEventListener('change', () => goSubject(topic.value));
for (const a of rail) a.addEventListener('click', e => { if (e.ctrlKey || e.metaKey || e.shiftKey) return; e.preventDefault(); goSubject(a.dataset.subject); });
function current(name) { const on = name ?? state.within; if (current.was === on) return; current.was = on; for (const a of rail) if (a.dataset.subject === on) a.setAttribute('aria-current', 'true'); else a.removeAttribute('aria-current'); topic.value = on; }

// ==== One picture up close
let backTo = null, tour = null;
function show(v, from) {
  if (!v || !world) return; const quiet = from === 'keys' || from === 'address', fresh = !state.at && !quiet; if (!state.at) backTo = quiet ? document.activeElement : from ?? document.activeElement; state.at = v; const list = world.order, k = list.indexOf(v), s = subjects.find(s => s.name === v.subject);
  write($('#card-subject'), v.subject); write($('#card-title'), v.title); write($('#card-text'), v.text);
  write($('#card-place'), state.q ? `${fmt(k + 1)} of ${fmt(list.length)} matching “${state.q}”` : `${s.views.indexOf(v) + 1} of ${s.views.length}`);
  $('#card-open').href = model(v); panel.hidden = false; root.classList.add('close-up'); world.focus(v); remember(fresh);
  if (!tour && !quiet) $('#card-title').focus({preventScroll: true});
}
function step(d) { const list = world.order, k = list.indexOf(state.at); show(list[(k + d + list.length) % list.length], 'keys'); }
function close(quiet) { if (!state.at) return; stopTour(); state.at = null; panel.hidden = true; root.classList.remove('close-up'); world.focus(null); if (!quiet) { if (history.state?.wall) { skip = true; history.back(); } else remember(); } if (backTo?.isConnected && backTo !== document.body) backTo.focus({preventScroll: true}); backTo = null; }
function stopTour() { if (!tour) return; clearInterval(tour); tour = null; label(); }
function label() { for (const b of [$('#play'), $('#card-play')]) { b.setAttribute('aria-pressed', !!tour); write(b.querySelector('span'), tour ? 'Pause' : 'Play'); b.classList.toggle('on', !!tour); } }
function play() { if (tour) { stopTour(); return; } if (!world) return; if (!state.at) show(world.order[world.nearest()], $('#play')); tour = setInterval(() => step(1), 5200); label(); }
$('#play').addEventListener('click', play); $('#card-play').addEventListener('click', play);
$('#card-next').addEventListener('click', () => { stopTour(); step(1); }); $('#card-back').addEventListener('click', () => { stopTour(); step(-1); }); $('#card-close').addEventListener('click', () => close());
$('#card-subject').addEventListener('click', () => { const s = state.at.subject; backTo = null; goSubject(s); });
$('#card-link').addEventListener('click', async e => { const url = new URL(`views/index.html#at=${state.at.id}`, PA.base).href, b = e.currentTarget; try { await navigator.clipboard.writeText(url); write(b, 'Link copied'); } catch { prompt('Link to this view', url); } setTimeout(() => write(b, 'Copy link'), 2200); });
document.addEventListener('keydown', e => {
  if (e.target.closest?.('input,select,textarea,dialog') || e.ctrlKey || e.metaKey || e.altKey) return;
  if (e.key === 'Escape' && state.at) { e.preventDefault(); close(); }
  else if (state.at && (e.key === 'ArrowRight' || e.key === 'ArrowLeft')) { e.preventDefault(); stopTour(); step(e.key === 'ArrowRight' ? 1 : -1); }
});

// ==== Spiral or list
const mode = $('#mode');
function form(list) {
  state.list = list; if (list) close(true); root.classList.toggle('as-list', list); root.classList.toggle('as-spiral', !list); mode.setAttribute('aria-pressed', list); write(mode.querySelector('span'), list ? 'Spiral' : 'List'); $('#play').hidden = list;
  if (!list) { if (world) { world.stage.world.resize(); world.arrange(); } else start(); } world?.stage.request();
}
mode.hidden = !supported();
mode.addEventListener('click', () => { const name = current.was; form(!state.list); scrollTo({top: 0, behavior: 'instant'}); if (name && !state.q) state.list ? land(subjects.find(s => s.name === name).el) : world?.visit(name, true); remember(); });
// The footer covers the search bar and the list of subjects. When the Tab key goes back to them, the page moves up until they are free.
$('#main').addEventListener('focusin', e => { if (state.list || !world) return; const foot = $('.pa-foot').getBoundingClientRect().top; if (e.target.getBoundingClientRect().bottom > foot - 8) scrollBy({top: foot - innerHeight, behavior: 'instant'}); });

// ==== The world
let world = null;
class Spiral {
  constructor(data, image) {
    const n = V.length; this.data = data; const tile = new Map(data.views.map((v, k) => [v[0], k])); this.lift = V.map(v => .8 * (data.lift[tile.get(v.id)] / 10) ** .55);
    this.now = new Float32Array(n * 5); this.want = new Float32Array(n * 5); this.rate = Float32Array.from({length: n}, (_, i) => 4.2 + 3.4 * ((i * .61803398875) % 1)); this.D = new Float32Array(n * 8); this.settled = false;
    this.cam = null; this.off = 0; this.pick = null; this.hot = -1; this.v = 0; this.shownAt = 0; this.pool = new Map(); this.heads = new Map();
    for (let i = 0; i < n; i++) this.D[i * 8 + 6] = tile.get(V[i].id);
    this.stage = new Stage($('#world'), {layers: 1, count: 1, surface: document.body, frame: (t, dt) => this.frame(dt), pick: (x, y) => this.hit(x, y),
      onhover: i => { this.hot = i; this.aim(); }, ontap: i => { if (i < 0) { if (state.at) close(); return; } state.at === V[i] ? open(V[i]) : show(V[i], $('#wall')); },
      ondrag: (dx, dy) => this.drag(dx, dy), onrelease: () => this.release(), onrestored: () => { this.near = new Map(); }});
    const g = this.stage.world; g.setCards(this.D, this.sheet(image)); this.fine = null;
    this.places = matchMedia('(pointer: coarse)').matches ? 48 : 120; g.sharpSheet(8, this.places / 8, 360, 240); this.near = new Map(); this.sharp = new Float32Array(n * 2); g.setSharp(this.sharp); this.loading = 0;
    this.arrange(); this.now.set(this.want);
    if (!motion.reduced) for (let i = 0; i < n; i++) { const o = i * 5; this.now[o] -= 1.4 + 1.6 * this.rate[i] / 7; this.now[o + 1] -= 9 + this.rate[i]; this.now[o + 2] *= .35; this.now[o + 3] = 0; }          // they rise into place
    addEventListener('scroll', () => this.stage.request(), {passive: true}); addEventListener('resize', () => this.arrange(!state.list)); this.stage.keys($('#wall'));
    $('#wall').addEventListener('keydown', e => { const d = {ArrowLeft: -1, ArrowRight: 1, ArrowUp: -this.P, ArrowDown: this.P, PageUp: -this.see, PageDown: this.see}[e.key]; if (d && !state.at) { e.preventDefault(); e.stopImmediatePropagation(); scrollBy({top: Math.sign(d) * Math.min(Math.abs(d), this.P) * this.px, behavior: 'smooth'}); } else if (e.key === 'Enter' && !state.at) show(this.order[this.nearest()], $('#wall')); }, true);
  }
  sheet(image) { const {columns, size, tile} = this.data; return {image, columns, rows: size[1] / tile[1], width: image.width, height: image.height}; }
  // The full sheet has arrived. It takes the place of the small one as soon as the picture rests.
  finer(image) { this.fine = {image, t: performance.now()}; this.stage.request(); }
  // Rows, columns and distances for this screen
  size(rows) {
    const w = this.stage.world.width, h = this.stage.world.height, top = $('#bar').getBoundingClientRect().bottom, free = h - top - 18, t = Math.tan(FOV / 2);
    this.w = w; this.h = h; this.tall = tall.matches; this.top = top; this.asp = w / h;
    const left = this.left = getComputedStyle($('#rail')).display === 'none' ? 0 : $('#rail').offsetWidth + 22, Q = rows ? rows : this.tall ? clamp(Math.round(free / 165), 3, 6) : clamp(Math.round(free / 196), 2, 5); let dist, px, P = 28;
    for (let k = 0; k < 3; k++) { dist = ((Q + .06) * ROW + .5 * Q * ROW / P * (this.see ?? 0)) / (2 * t * free / h); px = h / (2 * t * dist); this.see = (w - left) / (px * CELL); P = Math.max(26, Math.round(Math.max(this.see * 4.4, TAU * dist / 1.42 / CELL))); }                     // the rows slope a little, so they need some more height
    Object.assign(this, {Q, P, R: P * CELL / TAU, step: TAU / P, drop: Q * ROW / P, dist, unit: px, px: this.tall ? 118 : 74, sx: left / w, sy: -(top + 4) / h});
  }
  arrange(keep) {
    if (state.list) return;                                                         // out of sight it has no size. form() arranges it when it comes back
    const pos = this.R ? this.at() : 0, was = this.R && scrollY > this.open * .98; this.size(); const {Q, P} = this; blocks = []; this.order = []; let col = 0;
    const put = (v, c, r) => { v.col = c; v.row = r; this.order.push(v); };
    const add = (name, list) => { let r = 0, start = col; if (name) r = 1; for (const v of list) { if (r === Q) { r = 0; col++; } put(v, col, r++); } blocks.push({name, n: list.length, start, end: col, first: list[0]}); col++; };
    for (const v of V) v.col = -1; const on = new Set(found);
    if (state.q) { let few = false; for (let q = Math.min(found.length < 4 ? 1 : 2, Q); q <= Q && !few; q++) { this.size(q); few = found.length <= Math.floor(this.see - .3) * q; } if (few) this.drop = 0; else this.size(); found.forEach((v, k) => put(v, Math.floor(k / this.Q), k % this.Q)); if (few) this.small(found, this.Q); columns = Math.max(0, ...found.map(v => v.col)) + 1; blocks = [{name: null, n: found.length, start: 0, end: columns - 1, first: found[0]}]; }
    else { for (const s of subjects) add(s.name, s.views.filter(v => on.has(v))); columns = col; }
    const half = this.see / 2; this.lo = Math.min((columns - 1) / 2, half - .84); this.hi = Math.max((columns - 1) / 2, columns - .4 - half); this.open = state.q ? 0 : Math.round(innerHeight * .85);
    road.style.height = Math.round(this.open + (this.hi - this.lo) * this.px + innerHeight) + 'px'; this.aim();
    if (keep && was) scrollTo({top: this.open + (clamp(pos, this.lo, this.hi) - this.lo) * this.px, behavior: 'instant'}); this.stage.request();
  }
  // A few matches fill the middle of the screen as one block.
  small(list, Q) { const most = Math.max(1, Math.floor(this.see - .3)), rows = Math.min(Q, Math.max(Math.ceil(list.length / most), Math.round(Math.sqrt(list.length / 2.2)) || 1)), c = Math.ceil(list.length / rows); list.forEach((v, k) => { v.col = k % c; v.row = Math.floor(k / c) + (Q - rows) / 2; }); }
  y(col, row = (this.Q - 1) / 2) { return -col * this.drop - (row - (this.Q - 1) / 2) * ROW; }
  // Where every picture wants to be: angle, height, radius, brightness, size
  aim() {
    const {want, step, R} = this, f = state.at, hot = this.hot, above = !f && this.inside() < .3;
    for (const v of V) {
      const o = v.i * 5; if (v.col < 0) { want[o + 2] = R * 2.4; want[o + 3] = 0; want[o + 4] = .3; continue; }
      want[o] = v.col * step; want[o + 1] = this.y(v.col, v.row); want[o + 2] = R; want[o + 3] = this.lift[v.i] * (f ? v === f ? 1.15 : .07 : 1); want[o + 4] = 1;
      if (v.i === hot && v !== f) { if (above) want[o + 4] = 1.35; else want[o + 2] = R - .32; want[o + 3] *= f ? 2.4 : 1.25; }        // seen from above it grows in its place, otherwise it would slip away from the pointer
    }
    this.settled = false; this.stage?.request();
  }
  move(dt) {
    if (this.settled) return false; const {now, want, rate, D} = this; let busy = false;
    for (let i = 0; i < V.length; i++) {
      const o = i * 5, d = i * 8, k = motion.reduced ? 1 : 1 - Math.exp(-dt * rate[i]);
      for (let c = 0; c < 5; c++) { let e = want[o + c] - now[o + c]; if (!c) e = wrap(e); if (Math.abs(e) < 6e-4) now[o + c] = want[o + c]; else { now[o + c] += e * k; busy = true; } }
      const a = now[o], r = now[o + 2], b = now[o + 3], s = b < .01 ? 0 : now[o + 4]; D[d] = r * Math.sin(a); D[d + 1] = now[o + 1]; D[d + 2] = -r * Math.cos(a); D[d + 3] = b; D[d + 4] = W * s; D[d + 5] = H * s; D[d + 7] = a;
    }
    this.stage.world.setCards(D); this.settled = !busy; return busy;
  }
  at() { return this.lo + clamp((scrollY - this.open) / this.px, 0, this.hi - this.lo); }                             // the column in the middle of the screen
  inside() { return this.open ? clamp(scrollY / this.open, 0, 1) : 1; }
  enter() { if (scrollY < this.open || state.q) scrollTo({top: this.open, behavior: 'instant'}); this.fly(1.1); }
  visit(name, now) { const b = blocks.find(b => b.name === name); if (!b) return; const wide = b.end - b.start + 1, c = wide < this.see ? (b.start + b.end) / 2 : b.start + this.see / 2 - .82; this.glide(clamp(c, this.lo, this.hi), now); }
  glide(col, now) { this.fly(now ? 0 : clamp(.8 + Math.abs(col - this.at()) / 60, .8, 1.9)); this.off = 0; this.v = 0; scrollTo({top: this.open + (col - this.lo) * this.px, behavior: 'instant'}); this.stage.request(); }
  fly(s) { this.from = this.cam && s && !motion.reduced ? {...this.cam, t: 0, s} : null; if (!s) this.cam = null; }
  nearest() { const c = this.at(); let best = 1e9, k = 0; this.order.forEach((v, i) => { const d = Math.abs(v.col - c) * 1.2 + Math.abs(v.row - (this.Q - 1) / 2); if (d < best) { best = d; k = i; } }); return k; }
  focus(v) { this.fly(v ? clamp(.75 + (this.last && this.last !== v ? .1 : .25), .7, 1.4) : 1); if (v) { const c = clamp(v.col, this.lo, this.hi); if (Math.abs(c - this.at()) > this.see * .3) scrollTo({top: this.open + (c - this.lo) * this.px, behavior: 'instant'}); } this.last = v; this.off = 0; this.v = 0; this.aim(); }

  // Pictures follow the hand. Sideways moves along the spiral, up and down to the turn above or below.
  drag(dx, dy) {
    if (state.list) return true; if (state.at) { this.swipe = (this.swipe ?? 0) + dx; return true; } if (this.inside() < 1) return false;
    const x = -dx / (this.unit * CELL), now = performance.now(), s = Math.max(.004, (now - (this.t || now - 16)) / 1000); this.t = now; this.off -= this.stage.pointer.kind === 'touch' ? 0 : -dy / this.unit; this.v = lerp(this.v, x / s, .35); this.slide(x); return true;
  }
  slide(x) { const turn = this.Q * ROW, max = this.hi - this.lo; let c = this.at() + x; while (this.off < -turn / 2 && c + this.P <= this.hi) { this.off += turn; c += this.P; } while (this.off > turn / 2 && c - this.P >= this.lo) { this.off -= turn; c -= this.P; } this.off = clamp(this.off, -turn * .7, turn * .7); this.held = true; scrollTo({top: this.open + clamp(c - this.lo, 0, max) * this.px, behavior: 'instant'}); }
  release() { this.held = false; if (state.at && Math.abs(this.swipe ?? 0) > 50) { stopTour(); step(this.swipe < 0 ? 1 : -1); } this.swipe = 0; if (performance.now() - (this.t ?? 0) > 90) this.v = 0; this.v = clamp(this.v, -60, 60); this.stage.request(); }

  frame(dt) {
    if (state.list) return null; let moving = this.move(dt); const g = this.stage.world;
    if (!this.held && Math.abs(this.v) > .15 && !motion.reduced) { this.slide(this.v * dt); this.held = false; this.v *= Math.exp(-dt * 3); moving = true; } else if (!this.held) this.v = 0;
    if (!this.held && Math.abs(this.off) > .002) { this.off *= motion.reduced ? 0 : Math.exp(-dt * 5); moving = true; }
    // Above the spiral your hand turns all of it. That turn is taken back on the way in, otherwise you would look past the pictures.
    const T = this.stage.turn, back = state.at ? 1 : smooth(this.inside() / .3); if (back) { const q = motion.reduced ? 0 : Math.exp(-dt * 7 * back); T.vy = T.vp = 0; T.yaw = wrap(T.yaw) * q; T.pitch *= q; if (Math.abs(T.yaw) + Math.abs(T.pitch) > 1e-3) moving = true; else T.yaw = T.pitch = 0; }
    const to = this.pose(), k = motion.reduced || this.held ? 1 : 1 - Math.exp(-dt * 9); this.cam ??= {...to};
    if (this.from) { const f = this.from; f.t += dt / f.s; const e = smoother(f.t); for (const q in to) this.cam[q] = q === 'a' ? f.a + wrap(to.a - f.a) * e : lerp(f[q], to[q], e); if (f.t >= 1) this.from = null; moving = true; }
    else for (const q in to) { const d = q === 'a' ? wrap(to.a - this.cam.a) : to[q] - this.cam[q]; if (Math.abs(d) > 2e-4) { this.cam[q] += d * k; moving = true; } else this.cam[q] = to[q]; }
    if (!motion.reduced && this.stage.pointer.kind === 'mouse' && !this.held) { const mx = (this.stage.pointer.x / this.w - .5) * .05, my = (this.stage.pointer.y / this.h - .5) * .035; this.lx = (this.lx ?? 0) + (mx - (this.lx ?? 0)) * (1 - Math.exp(-dt * 4)); this.ly = (this.ly ?? 0) + (my - (this.ly ?? 0)) * (1 - Math.exp(-dt * 4)); if (Math.abs(mx - this.lx) + Math.abs(my - this.ly) > 3e-4) moving = true; }
    const c = this.cam, view = {yaw: -c.a + (this.lx ?? 0), pitch: c.pitch + (this.ly ?? 0), roll: 0, dist: c.dist, fov: c.fov, tx: 0, ty: c.y, tz: 0, sx: c.sx, sy: c.sy}; Object.assign(this.stage.view, view); Object.assign(this.stage.goal, view);
    const e = this.inside(); root.classList.toggle('walked-in', e > .55); $('#open').style.opacity = clamp(1 - e * 2.6, 0, 1); $('#open').classList.toggle('gone', e > .4);
    if (!state.q && e > .5) { const at = this.at(), b = state.at ? blocks.find(b => b.name === state.at.subject) : blocks.find(b => at <= Math.max(b.end, b.start + 1) + .5) ?? blocks.at(-1); current(b?.name); } else current(null);
    if (this.fine && (!moving || performance.now() - this.fine.t > 4000)) { g.setCards(this.D, this.sheet(this.fine.image)); this.fine = null; }
    this.load(); if (this.fade(dt)) moving = true; this.stage.after = () => this.names(e);
    return {a: 0, count: 1, gain: 0, cards: lerp(1.75, 1, e), grow: 1, fog: lerp(.075, .02, e), focus: this.dist, blur: 0, glow: .05, mark: -1, live: moving, shade: this.tall ? [0, 0, 0, 0] : [-1, 0, .97 * Math.max(1 - e, state.at ? .8 : 0), .12]};
  }
  // Where you stand: above the spiral, inside it, or in front of one picture
  pose() {
    if (state.at) { const v = state.at, t = Math.tan(FOV / 2), T = this.tall, d = Math.max(W / (t * this.asp * (T ? .9 : .5)), H / (t * (T ? .32 : .56))); return {a: v.col * this.step, y: this.y(v.col, v.row), pitch: 0, dist: d - this.R, fov: FOV, sx: T ? 0 : .33, sy: T ? .27 : -.04}; }
    const e = smooth(this.inside()), c = this.at(), a = c * this.step, y = this.y(c) + this.off;
    return {a: a - (1 - e) * .5, y: lerp(this.y(this.P * .55), y, e), pitch: lerp(1.16, 0, e), dist: lerp(this.R * (this.tall ? 1.5 : 1.12), this.dist - this.R, e), fov: lerp(1.05, FOV, e), sx: lerp(this.tall ? 0 : .4, this.sx, e), sy: lerp(this.tall ? .3 : -.02, this.sy, e)};
  }
  hit(x, y) { return this.inside() < .3 && !state.at ? this.stage.world.pickCard(x, y) : this.stage.world.pickCard(x, y, 1.04); }

  // Sharp pictures for what is on screen. A place in the texture is reused for the picture farthest away.
  load() {
    const c = this.cam, far = state.at ? this.see * .8 : this.see / 2 + 2.2, on = []; if (this.inside() < .35) return;
    for (const v of V) { if (v.col < 0) continue; const o = v.i * 5, da = Math.abs(wrap(this.want[o] - c.a)) / this.step, dy = Math.abs(this.want[o + 1] - c.y) / ROW; if (da < far && dy < this.Q / 2 + 1) on.push([da + dy * .5 - (v === state.at ? 99 : 0), v]); }
    on.sort((a, b) => a[0] - b[0]); const keep = new Set(on.slice(0, this.places).map(x => x[1].i));
    for (const [, v] of on.slice(0, this.places)) {
      if (this.near.has(v.i) || this.loading >= 8) continue; let place = this.near.size; const used = new Set([...this.near.values()].map(p => p.place)); for (place = 0; place < this.places && used.has(place); place++);
      if (place >= this.places) { const old = [...this.near.keys()].find(i => !keep.has(i)); if (old == null) break; place = this.near.get(old).place; this.near.delete(old); this.sharp[old * 2 + 1] = 0; }
      const p = {place, t: -1}; this.near.set(v.i, p); this.loading++;
      fetch(`../patterns/previews/${v.id}.webp`).then(r => r.ok ? r.blob() : Promise.reject()).then(b => createImageBitmap(b, {premultiplyAlpha: 'none'})).then(b => { if (this.near.get(v.i) === p) { this.stage.world.put(place, b); this.sharp[v.i * 2] = place; p.t = 0; } b.close(); }).catch(() => { setTimeout(() => { if (this.near.get(v.i) === p) { this.near.delete(v.i); this.stage.request(); } }, 10000); }).finally(() => { this.loading--; this.stage.request(); });
    }
  }
  fade(dt) { let busy = false; for (const [i, p] of this.near) if (p.t >= 0 && p.t < 1) { p.t = Math.min(1, p.t + dt * 4); this.sharp[i * 2 + 1] = smooth(p.t); busy = true; } if (busy) this.stage.world.setSharp(this.sharp); return busy || this.loading > 0; }

  // Titles under the pictures and the name at the start of each subject. They are HTML, so they stay sharp.
  names(e) {
    const g = this.stage.world, box = $('#names'), on = clamp((e - .62) / .3, 0, 1) * (state.at ? 0 : 1), keep = new Set(), c = this.cam;
    if (on > .02) for (const v of V) {
      if (v.col < 0) continue; const o = v.i * 5, da = wrap(this.now[o] - c.a) / this.step; if (Math.abs(da) > this.see / 2 + .4 || Math.abs(this.now[o + 1] - c.y) > (this.Q / 2 + .4) * ROW) continue;
      const D = this.D, d = v.i * 8, p = g.project(D[d], D[d + 1] - D[d + 5], D[d + 2]), q = g.project(D[d] + Math.cos(D[d + 7]) * D[d + 4], D[d + 1], D[d + 2] + Math.sin(D[d + 7]) * D[d + 4]); if (!p || !q) continue;
      const wide = (q.x - p.x) * 2; if (p.x - wide / 2 < this.left - 10 || p.x + wide / 2 > g.width + 24 || p.y > g.height - 6 || wide < 70) continue;
      let el = this.pool.get(v.i); if (!el) { el = document.createElement('div'); el.textContent = v.title; this.pool.set(v.i, el); box.append(el); }
      keep.add(v.i); el.style.cssText = `width:${wide.toFixed(0)}px;transform:translate(${(p.x - wide / 2).toFixed(1)}px,${p.y.toFixed(1)}px);opacity:${(on * clamp(this.now[o + 3] / this.lift[v.i], 0, 1) * smooth(1.25 - Math.abs(da) / (this.see / 2) * .55)).toFixed(2)}`; el.classList.toggle('hot', v.i === this.hot);
    }
    for (const [i, el] of this.pool) if (!keep.has(i)) { el.remove(); this.pool.delete(i); }
    const heads = new Set();
    if (on > .02) for (const b of blocks) {
      if (!b.name) continue; const a = b.start * this.step, y = this.y(b.start, 0), da = wrap(a - c.a) / this.step; if (Math.abs(da) > this.see / 2 + .5 || Math.abs(y - c.y) > (this.Q / 2 + .5) * ROW) continue;
      const at = (dx, dy) => g.project(this.R * Math.sin(a) + Math.cos(a) * dx, y + dy, -this.R * Math.cos(a) + Math.sin(a) * dx), p = at(-W, -H), q = at(W, -H); if (!p || !q || p.x < this.left - 4) continue;
      let el = this.heads.get(b.name); if (!el) { el = document.createElement('div'); el.className = 'head'; const s = document.createElement('b'), n = document.createElement('small'); s.textContent = b.name; n.textContent = `${b.n} ${b.n === 1 ? 'view' : 'views'}`; el.append(s, n); this.heads.set(b.name, el); box.append(el); }
      heads.add(b.name); const wide = q.x - p.x; el.style.cssText = `width:${wide.toFixed(0)}px;font-size:${(wide * .148).toFixed(1)}px;transform:translate(${p.x.toFixed(1)}px,${p.y.toFixed(1)}px);opacity:${on.toFixed(2)}`;
    }
    for (const [n, el] of this.heads) if (!heads.has(n)) { el.remove(); this.heads.delete(n); }
  }
}

// ==== Start, and addresses: #topic=…  #q=…  #at=… opens a picture  #near=… stands in front of it  #list=1
// The first picture needs only the small sheet. The full one follows, and on a fast line it is there in time to be the first.
let starting = null; const wait = ms => new Promise(r => setTimeout(r, ms)), picture = file => fetch(file).then(r => r.ok ? r.blob() : Promise.reject(Error(file))).then(b => createImageBitmap(b));
function start() {
  if (starting) return starting; const small = picture('sheet-small.webp'), full = small.catch(() => {}).then(() => picture('sheet.webp')), first = Promise.any([full, small.then(b => wait(450).then(() => b))]); full.catch(() => {});
  return starting = Promise.all([fetch('views.json').then(r => r.json()), first])
    .then(([data, image]) => { world = new Spiral(data, image); full.then(b => { if (b !== image) world.finer(b); }, () => {}); window.PA.gallery = world; document.fonts.ready.then(() => world.arrange(!state.list)); go(); setTimeout(() => root.classList.remove('deep'), 1200); })
    .catch(e => { console.error(e); starting = null; mode.hidden = true; form(true); });
}
function go() {
  const p = new URLSearchParams(location.hash.slice(1)), v = p.has('at') ? byId.get(Number(p.get('at'))) : null, near = p.has('near') ? byId.get(Number(p.get('near'))) : null, text = (p.get('q') ?? '').slice(0, query.maxLength), name = p.get('topic');
  const within = text && subjects.some(s => s.name === name) ? name : ''; if (text !== query.value || text !== state.q || within !== state.within) { query.value = text; state.within = within; search(text, true); }
  if (state.list || !world) { const to = v ?? near; if (to) { land(to.a, 'center'); to.a.setAttribute('aria-current', 'true'); } else if (name && !text) goSubject(name); return; }
  if (v && !v.a.hidden) show(v, 'address');
  else { close(true); if (text) world.enter(); else if (name && !near) world.visit(name, true); if (near && !near.a.hidden) { world.glide(clamp(near.col, world.lo, world.hi), true); world.hot = near.i; world.aim(); } }
}
addEventListener('popstate', () => { if (state.at && !new URLSearchParams(location.hash.slice(1)).has('at')) { skip = true; close(true); } });
addEventListener('hashchange', () => { if (skip) skip = false; else go(); });
search('', true); form(state.list || new URLSearchParams(location.hash.slice(1)).has('list')); if (state.list) go();
