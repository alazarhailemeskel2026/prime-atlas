// Prime Atlas · acts
// A page made of full-screen pictures. Scrolling moves one set of 16,384 numbered points from picture to picture.
// The wheel is never taken over: the page scrolls normally and the picture follows.
// The homepage and every result page use this file. Whatever belongs to one page is passed in.
import {clamp, lerp, smooth, supported} from './engine.js';
import {Stage, motion} from './stage.js';
import {FOV} from './scenes.js';

export {clamp, lerp, smooth, motion};
export const $ = (s, e = document) => e.querySelector(s), $$ = (s, e = document) => [...e.querySelectorAll(s)];
export const write = (el, text) => { if (el && el.textContent !== text) el.textContent = text; };
export const html = (el, text) => { if (el && (el.was !== text || text && !el.firstChild)) { el.was = text; el.innerHTML = text; } };       // only for sentences written by the scripts of this site
export const press = (el, on) => el?.setAttribute('aria-pressed', on);
export const slide = (el, v, lo, hi) => el.style.setProperty('--at', (hi > lo ? (v - lo) / (hi - lo) * 100 : 0) + '%');   // the lit part of a range input
export const script = src => new Promise((yes, no) => { const s = document.createElement('script'); s.src = src; s.onload = yes; s.onerror = no; document.head.append(s); });

const root = document.documentElement, tall = matchMedia('(max-aspect-ratio: 1/1)'), BAR = 64, SWAY = {after: 1200, rest: 55000, turn: 14, yaw: .0115, pitch: .0052};
const element = (tag, props, ...kids) => { const e = Object.assign(document.createElement(tag), props); e.append(...kids); return e; };

export class Acts {
  // make     {kind: (world, slot, number) => scene, or null while its files are on their way}, one layer for each kind
  // panels   {kind: {made(scene), show(scene, act), run(dt), leave(scene, act)}}, the controls that belong to a picture
  // low      how far the picture is lifted on tall screens, to leave room for a note under it
  // hooks    arrive(act, old), before(dt), still(), after(state), tap(i, scene, act), drag(dx, dy, act), release(act)
  constructor({make, panels = {}, low = 0, follow = true, ...hooks}) {
    Object.assign(this, {make, panels, low, hooks, scenes: {}, stage: null, ground: 1e9, pos: null, jump: null, last: null, turned: 0, lean: {x: 0, y: 0}, sway: {k: 0, t: 0}, used: 0, lively: 0, inside: false, depth: 0, fixed: null});
    this.list = $$('.act').map((el, i) => ({el, i, id: el.id, kind: el.dataset.scene, variant: el.dataset.variant || '', words: $$('.say,.origin', el), p: 0, enter: 0, leave: 1, view: {tall: false, asp: 1.6, aw: .5, ah: .84, sx: .4, sy: 0, low: 0, side: -1, reach: .2}}));
    this.kinds = [...new Set(this.list.map(a => a.kind))]; this.here = this.list[0]; this.menu = $$('.words a'); this.pool = new Map();
    this.host = $('#world') ?? this.#put(element('div', {id: 'world'})); this.over = $('#over') ?? this.#put(element('div', {id: 'over'}));
    for (const e of [this.host, this.over]) e.setAttribute('aria-hidden', 'true');
    this.tags = $('#tags') ?? this.over.appendChild(element('div', {id: 'tags'})); this.tip = $('#bubble') ?? this.over.appendChild(element('div', {id: 'bubble', hidden: true}));
    if (follow) document.addEventListener('pa:number', () => this.adopt());
    document.addEventListener('input', e => { for (const b of e.target.closest('.live')?.querySelectorAll('.bad') ?? []) write(b, ''); });      // a new entry answers the message
  }
  #put(e) { $('main').before(e); return e; }
  get number() { return window.PA.number; }
  get now() { return this.scenes[this.here.kind]; }                       // the picture on screen
  request() { this.stage?.request(); }

  // Starts the world, or leaves the still pictures in place when WebGL is missing.
  start() {
    if (supported()) try { this.#open(); root.classList.add('world-on'); root.classList.remove('world-off', 'page-off'); this.#reach(); return true; } catch (e) { console.error(e); }
    root.classList.add('world-off'); root.classList.remove('page-off'); this.#reach();
    $('.say').append(element('p', {className: 'hint', textContent: 'This browser has no 3D graphics (WebGL). The pictures stand still, and the controls that only move them are hidden.'}));
    for (const e of $$('.act.right .live.gl-only')) e.after(element('p', {className: 'hint', textContent: 'This workbench needs 3D graphics (WebGL).'}));
    return false;
  }
  scene(kind) {
    if (this.scenes[kind]) return this.scenes[kind];
    const s = this.make[kind](this.stage.world, this.kinds.indexOf(kind), this.number); if (!s) return null;
    this.scenes[kind] = s; this.panels[kind]?.made?.(s); return s;
  }
  // The visitor chose another number.
  adopt() { for (const s of Object.values(this.scenes)) { if (s.n !== this.number) s.number(this.number); s.was = -1; } this.request(); }

  // ==== Where everything is on the page
  measure() {
    const h = innerHeight, y = scrollY, is = tall.matches, sky = this.stage?.canvas.getBoundingClientRect(), W = sky?.width || innerWidth, H = sky?.height || h, L = this.list; this.head = $('.pa-bar')?.offsetHeight ?? 0; this.corner = null; const last = this.menu.at(-1), strip = last?.parentElement; this.foot = parseFloat(getComputedStyle($('.hold')).paddingBottom) - 1.6 * parseFloat(getComputedStyle(root).fontSize); this.line = !strip ? 0 : strip.scrollWidth > strip.clientWidth + 1 ? innerWidth : last.getBoundingClientRect().right; for (const el of this.pool.values()) el.box = null;
    for (const a of L) { a.o = 1; a.off = null; for (const e of a.words) { e.style.opacity = ''; e.classList.remove('passing'); } a.top = a.el.getBoundingClientRect().top + y; }
    const ground = $('.ground')?.getBoundingClientRect().top; this.ground = ground == null ? 1e9 : ground + y; const end = ground == null ? root.scrollHeight : this.ground;
    L.forEach((a, i) => {
      a.enter = i ? a.top - (is ? h * .5 : 0) : 0; a.leave = Math.max(a.enter + 1, (L[i + 1]?.top ?? end) - h);       // the last picture is complete when the page below comes into view
      const hold = $('.hold', a.el).getBoundingClientRect(), say = $('.say', a.el), s = say.getBoundingClientRect(), edge = [...say.children].filter(e => e.offsetWidth).map(e => { const b = e.getBoundingClientRect(); return [b.left, b.left + Math.min(e.scrollWidth, e.offsetWidth)]; });
      a.box = {left: Math.min(...edge.map(e => e[0])), right: Math.max(...edge.map(e => e[1])), top: s.top - hold.top, bottom: s.bottom - hold.top};
      a.over = is || hold.height - h < 1 ? 0 : hold.height - h;                                      // text that is taller than the window scrolls by this much and then waits
      a.moves = is || a.over > 80;                                                             // such a text is read while it passes, so nothing in it may change by itself
      // The picture is quiet behind the text, as far as the text reaches.
      const far = s.left + s.width / 2 > W * .55 ? a.box.left / W * 2 - 1 : 1 - a.box.right / W * 2;
      const base = {tall: is, asp: W / H, ah: .84, sy: 0, low: H > 600 && !is ? this.low : 0, reach: is ? .2 : clamp(far - .13, -.4, .2)};
      if (is) a.view = {...base, aw: .93, ah: (H - BAR) / H * .9, sx: 0, sy: -BAR / H * .9, side: 0};
      else if (s.left + s.width / 2 > W * .55) { const to = Math.max(W * .44, s.left - 24); a.view = {...base, aw: to / W * .95, sx: to / W - 1, side: 1}; }
      else { const from = Math.min(W * .56, s.left + s.width + 24); a.view = {...base, aw: (W - from) / W * .95, sx: from / W, side: -1}; }
    });
    this.full = {tall: false, asp: W / H, aw: .94, ah: .88, sx: 0, sy: 0, low: 0, side: 0, reach: .2}; this.request();
  }
  where() {
    const y = scrollY, L = this.list; let i = 0; while (i < L.length - 1 && y >= L[i + 1].enter) i++;
    const a = L[i], next = L[i + 1];
    return {i, t: next ? clamp((y - a.leave) / Math.max(1, next.enter - a.leave), 0, 1) : 0, p: clamp((y - a.enter) / (a.leave - a.enter), 0, 1)};
  }
  // The free part of the screen, or all of it once you have stepped inside.
  view(a) { const v = this.fixed ?? a.view, e = this.depth, f = this.full; return !e || this.fixed ? v : {...v, aw: lerp(v.aw, f.aw, e), ah: lerp(v.ah, f.ah, e), sx: lerp(v.sx, 0, e), sy: lerp(v.sy, 0, e), low: v.low * (1 - e)}; }
  pose(s, a) { const v = this.view(a); return {yaw: 0, pitch: 0, roll: 0, dist: 4, fov: FOV, tx: 0, ty: 0, tz: 0, sx: v.sx, sy: v.sy, ...s.pose(a.p, v, a.variant)}; }

  // ==== One frame
  frame(time, dt) {
    const L = this.list, w = this.where(), target = w.i + w.t, k = motion.reduced ? 1 : 1 - Math.exp(-dt * 8.5), {stage, hooks} = this;
    this.pos ??= target;
    this.spot = {i: w.i, p: w.p, below: scrollY > this.ground};
    if (this.spot.below) return null;                                // the page below covers the picture
    let moving = false; const deep = this.inside ? 1 : 0; if (this.depth !== deep) { const d = deep - this.depth; this.depth = Math.abs(d) < .002 || motion.reduced ? deep : this.depth + d * (1 - Math.exp(-dt * 5)); moving = true; }
    // Text steps back while the points travel.
    for (const a of L) { const d = target - a.i, o = (a.view.tall ? 1 : Math.abs(d) >= 1 ? 0 : d <= 0 ? smooth((d + .56) / .42) : 1 - smooth((d - .05) / .42)) * (1 - this.depth); if (a.o !== o) { a.o = o; for (const e of a.words) e.style.opacity = o === 1 ? '' : o.toFixed(3); } if (!a.view.tall) this.#pass(a, o); }
    if (this.jump) { this.jump.t += dt / (motion.reduced ? .001 : 1.2); if (this.jump.t >= 1) { this.pos = this.jump.to; this.jump = null; } }
    else if (Math.abs(target - this.pos) > 1.3) this.jump = {from: Math.round(this.pos), to: Math.round(target), t: 0};
    else this.pos = Math.abs(target - this.pos) < 4e-4 ? target : this.pos + (target - this.pos) * k;
    if (this.pos !== target || this.jump) moving = true;
    for (const a of L) { const want = a.i < w.i ? 1 : a.i > w.i ? 0 : w.p; if (Math.abs(want - a.p) < 3e-4) a.p = want; else { a.p += (want - a.p) * k; moving = true; } }

    const J = this.jump, at = this.pos; let a = J ? J.from : Math.floor(at), b = J ? J.to : Math.min(L.length - 1, a + 1), t = J ? smooth(J.t) : clamp((at - a - .1) / .8, 0, 1);
    let A = this.scene(L[a].kind), B = t > 0 && b !== a ? this.scene(L[b].kind) : null;
    if (!A && B) [A, B, a, t] = [B, null, b, 0]; if (!B) t = 0;
    if (!A) { if (!this.last) return null; A = this.last.A; a = this.last.a; }
    this.last = {A, a};
    const pa = L[a], pb = L[b], main = t > .5 ? pb : pa; if (main !== this.here) this.#arrive(main);
    if (A === B) this.#advance(A, main); else { this.#advance(A, pa); if (B) this.#advance(B, pb); }
    if (hooks.before?.(dt)) { moving = true; this.lively = performance.now(); }
    if (motion.paused) hooks.still?.();
    for (const s of A === B || !B ? [A] : [A, B]) { moving = s.step?.(dt, motion.reduced) || moving; if (!motion.paused && s.frame(time, dt)) { moving = true; this.lively = performance.now(); } s.flush?.(); }
    for (const p of Object.values(this.panels)) moving = p.run?.(dt) || moving;

    // Camera: both poses, blended.
    const e = smooth(t), P = this.pose(A, pa), Q = B ? this.pose(B, pb) : P, V = stage.view, {turn, pointer, world} = stage, lean = this.lean;
    if (A.V && this.depth) P.fov = clamp(P.fov * stage.zoom, .12, 1);                   // among the pictures you stand still and look closer
    for (const q of Object.keys(V)) V[q] = stage.goal[q] = q === 'dist' ? Math.exp(lerp(Math.log(P.dist), Math.log(Q.dist), e)) : lerp(P[q], Q[q], e);
    if (t > .02 || a !== this.turned) { const f = Math.exp(-dt * 7); turn.yaw *= f; turn.pitch *= f; if (Math.abs(turn.yaw) + Math.abs(turn.pitch) > 1e-3) moving = true; else { this.turned = a; turn.yaw = turn.pitch = 0; } }
    if (!motion.reduced && pointer.kind === 'mouse') { const mx = (pointer.x / world.width - .5) * .07, my = (pointer.y / world.height - .5) * .045, f = 1 - Math.exp(-dt * 4); lean.x += (mx - lean.x) * f; lean.y += (my - lean.y) * f; if (Math.abs(mx - lean.x) + Math.abs(my - lean.y) > 4e-4) moving = true; V.yaw = stage.goal.yaw = V.yaw + lean.x; V.pitch = stage.goal.pitch = V.pitch + lean.y; }
    const swaying = this.#sway(A, V, dt);

    // Settings: both looks, blended.
    const va = this.view(pa), vb = this.view(pb), x = A.settings(va, pa.p, pa.variant), y = B ? B.settings(vb, pb.p, pb.variant) : x, out = {a: A.slot, b: B ? B.slot : A.slot, t: A === B ? 0 : t, count: Math.max(A.count, B?.count ?? 0), live: moving, sway: swaying};
    for (const q of ['fog', 'blur', 'glow', 'gain', 'scale', 'swirl', 'wall', 'square', 'markGrow']) out[q] = lerp(x[q], y[q], e);
    out.front = [lerp(x.front[0], y.front[0], e), lerp(x.front[1], y.front[1], e)]; out.pane = x.pane ?? y.pane; out.digits = t < .03 ? x.digits : 0;
    const n = this.number, m0 = x.mark ?? n, m1 = y.mark ?? n; this.mine = out.mark = t < .5 ? m0 : m1; if (B && (m0 < 0) !== (m1 < 0)) out.markGrow = lerp(1, out.markGrow, Math.abs(t - .5) * 2);
    // Lines that both pictures share stay, the others fade out before the new ones arrive.
    const lit = new Map(); for (const l of x.lines ?? []) lit.set(l.name, {...l, alpha: l.alpha * clamp(1 - t * 2.1, 0, 1)});
    if (B) for (const l of y.lines ?? []) { const was = A === B && x.lines?.find(q => q.name === l.name); lit.set(l.name, was ? {...l, alpha: lerp(was.alpha, l.alpha, e), draw: lerp(was.draw ?? 1, l.draw ?? 1, e)} : {...l, alpha: l.alpha * clamp(t * 2.1 - .75, 0, 1)}); }
    out.lines = [...lit.values()]; out.planes = [...(x.planes ?? []).map(q => ({...q, alpha: q.alpha * (1 - e)})), ...((B && y.planes) || []).map(q => ({...q, alpha: q.alpha * e}))]; if (!B) out.planes = x.planes ?? [];
    out.cards = Math.max((x.cards ?? 0) * clamp(1 - t * 2.2, 0, 1), B ? (y.cards ?? 0) * clamp(t * 3 - 2, 0, 1) : 0); out.grow = x.cards ? x.grow : y.grow;
    if (out.cards && B) out.gain = lerp(x.cards ? 1 : x.gain, y.cards ? 1 : y.gain, e) * (1 - out.cards);
    const side = lerp(va.side, vb.side, B ? e : 0), quiet = (this.fixed ? 0 : 1 - this.depth) * Math.abs(side) * .8 * lerp(x.shadeText ?? .7, y.shadeText ?? .7, e);
    out.shade = quiet > .004 ? [Math.sign(side), 0, quiet, lerp(va.reach ?? .2, vb.reach ?? .2, B ? e : 0)] : [0, 0, 0, 0];
    this.shell = out.front[0] > .5 && out.front[1] < .5; this.#labels(t < .2 ? A : t > .8 && B ? B : null, t < .2 ? pa : pb, out);
    hooks.after?.({A, a, t, p: pa.p});
    for (const q of new Set([pa, pb])) this.panels[q.kind]?.show?.(this.scenes[q.kind], q === main ? q : main.kind === q.kind ? main : q);
    return out;
  }
  // A picture that is left alone sways: about half a degree to each side and back in 14 seconds. Any sign of the visitor ends that softly, and after a minute it rests.
  #sway(A, V, dt) {
    const {sway, stage} = this, now = performance.now(), idle = now - Math.max(this.used, this.lively), free = !motion.paused && !this.inside && !this.depth && !this.fixed && !A.V && stage.hoverId < 0 && !stage.held && stage.world.quality > .6, on = free && idle > SWAY.after && now - this.used < SWAY.rest;
    sway.k += (on - sway.k) * (1 - Math.exp(-dt * (on ? .7 : 2.4))); if (!on && sway.k < .003) sway.k = sway.t = 0;
    if (!sway.k) { clearTimeout(this.soon); if (free && idle <= SWAY.after) this.soon = setTimeout(() => this.request(), SWAY.after + 20 - idle); return false; }
    sway.t += dt; const q = 2 * Math.PI * sway.t / SWAY.turn; V.yaw = stage.goal.yaw = V.yaw + SWAY.yaw * Math.sin(q) * sway.k; V.pitch = stage.goal.pitch = V.pitch + SWAY.pitch * Math.sin(q * .61) * sway.k; return true;
  }
  // On its way in or out, and always when it is taller than the window, a text ends where the header and the line of words begin.
  #pass(a, o) {
    const y = scrollY, off = !o ? 0 : y < a.top ? a.top - y : y > a.leave ? a.leave - y - a.over : -Math.min(y - a.top, a.over), on = o > 0 && (off !== 0 || a.over > 0); if (off === a.off) return; a.off = off;
    for (const e of a.words) { e.classList.toggle('passing', on); if (on) { const at = e.getBoundingClientRect().top; e.style.setProperty('--t', (this.head - 12 - at).toFixed(1) + 'px'); e.style.setProperty('--b', (innerHeight - this.foot - at).toFixed(1) + 'px'); } }
  }
  #advance(s, a) { if (s.was !== a.p || s.act !== a) { s.was = a.p; s.act = a; s.at(a.p, a.variant, a); } }
  #mark(act) { let mark = null; for (const l of this.menu) { const a = this.list.find(a => '#' + a.id === l.hash); if (a && a.i <= act.i) mark = l; } for (const l of this.menu) if (l === mark) l.setAttribute('aria-current', 'true'); else l.removeAttribute('aria-current'); this.#centre(mark); }
  // The line of words can be longer than a small window. Then the word of this picture moves to its middle.
  #centre(word) { const line = word?.parentElement; if (!line || line.scrollWidth <= line.clientWidth + 1) return; const a = word.getBoundingClientRect(), b = line.getBoundingClientRect(); line.scrollTo({left: line.scrollLeft + a.left - b.left - (b.width - a.width) / 2, behavior: motion.reduced ? 'instant' : 'smooth'}); }
  // The readouts follow every step of the scrolling. A screen reader hears them only after the visitor has used a control of that picture.
  #voice(a, on) { for (const e of a.voice ??= $$('output,[aria-live],[role=status],[role=log]', a.el)) e.setAttribute('aria-live', on ? 'polite' : 'off'); }
  // Beside the text a picture can be reached with the Tab key and turned with the arrows. On a tall screen it stands above the text, and its place there holds only the description.
  #reach() { const off = tall.matches || root.classList.contains('world-off'); for (const v of $$('.view')) v.tabIndex = off ? -1 : 0; }
  // Arriving at a picture: the menu line follows, and the controls of the last one start over.
  #arrive(act) {
    const old = this.here, s = this.scenes[old.kind]; this.here = act; this.#mark(act);
    if (s) { s.scrub = true; this.panels[old.kind]?.leave?.(s, old); } this.#voice(old, false);
    if (!this.inside) this.stage.zoomGoal = 1; this.lens?.classList.toggle('left', act.view.side > 0);
    this.corner = null; this.hooks.arrive?.(act, old); this.bubble('');
  }

  // ==== Labels that stay with their point, and the note under the pointer
  #labels(s, act, {scale, markGrow, wall, pane}) {
    const {stage} = this, list = s ? s.tags(act.p, act.variant) : [], keep = new Set(), pool = this.pool, near = stage.aim && (stage.zoom < .6 || stage.zoom < 1 - .85 * (1 - stage.aim.near)), aim = this.inside && s && near ? stage.aim : null, fact = aim && s.tell(aim.id, act.variant);
    const size = i => { const w = (s.V ? 0 : stage.world.layers[s.slot]?.pos[i * 4 + 3] ?? 0) * (i === this.mine ? markGrow : 1); return wall > .5 && pane ? pane[1] * w * 200 : w * scale; };
    if (fact) list.push({key: 'aim', cls: aim.id === this.mine && list.some(t => /\byou\b/.test(t.cls) && /\bunder\b/.test(t.cls)) ? 'aim' : 'aim under', text: fact, at: aim.at});      // the light in front of you says what it is, on the side where your number does not stand
    for (const {key, cls = '', text, html, at} of list) {
      keep.add(key); let el = pool.get(key); if (!el) { el = element('div', {}, element('span', {})); pool.set(key, el); this.tags.append(el); }
      if (el.className !== 'tag ' + cls) { el.className = 'tag ' + cls; el.box = null; el.under = /\bunder\b/.test(cls); el.weight = /\b(you|aim)\b/.test(cls) ? 0 : /\b(tick|small|lead)\b/.test(cls) ? 2 : 1; }   // your number first, the scale last
      if (html ? el.html !== html : el.text !== text) { el.html = html; el.text = text; el.box = null; if (html) el.firstChild.innerHTML = html; else el.firstChild.textContent = text; } stage.tags.set(key, {el, at, size: key === 'aim' ? size(aim.id) : this.inside && this.mine >= 0 && /\byou\b/.test(cls) && !/\btick\b/.test(cls) ? size(this.mine) : 0});
    }
    for (const [key, el] of pool) if (!keep.has(key)) { stage.tags.delete(key); el.remove(); pool.delete(key); }
  }
  bubble(text) {
    const {tip, stage} = this; tip.hidden = !text; if (!text) return; write(tip, text); const {x, y, kind} = stage.pointer, w = tip.offsetWidth, W = stage.world.width;
    tip.style.transform = `translate(${clamp(x + 18, 8, Math.max(8, W - w - 8))}px,${Math.max(8, y + (kind === 'touch' ? -64 : 20))}px)`;
  }

  // ==== Step inside: the text goes, the picture takes the whole screen, the wheel or two fingers move you closer.
  #lens() {
    const go = element('button', {type: 'button', className: 'pa-btn go', textContent: 'Step inside'}), step = (text, name, k) => { const b = element('button', {type: 'button', className: 'pa-btn step', textContent: text}); b.setAttribute('aria-label', name); b.onclick = () => this.stage.zoomBy(k); return b; };
    this.lens = element('div', {id: 'lens'}, step('−', 'Move back', 1.3), step('+', 'Move closer', 1 / 1.3), go); this.over.after(this.lens); press(go, false);
    this.note = element('p', {className: 'how'}); this.note.setAttribute('role', 'status'); this.lens.append(this.note);
    go.onclick = e => this.enter(!this.inside, e.detail === 0); this.go = go;
    document.addEventListener('keydown', e => { if (e.key === 'Escape' && this.inside && !$('dialog[open]')) { this.enter(false); e.preventDefault(); } });
    addEventListener('scroll', () => { if (this.inside && Math.abs(scrollY - this.stood) > 60) this.enter(false); }, {passive: true});
  }
  // keys: the button was pressed with the keyboard. Then the note names the keys, and the Tab key stays with this picture and its three buttons.
  enter(on, keys = false) {
    if (on === this.inside) return; const {stage} = this; this.inside = on; this.stood = scrollY; stage.explore = on; if (!on) stage.home();
    root.classList.toggle('pa-inside', on); press(this.go, on); write(this.go, on ? 'Step back' : 'Step inside'); this.bubble('');
    for (const a of this.list) a.el.inert = on && a !== this.here;
    const cards = this.now?.V; write(this.note, !on ? '' : keys ? `Arrow keys ${cards ? 'look around' : 'turn the picture'}, + and − move you. Esc to step back.` : stage.pointer.kind === 'touch' ? `Drag to turn. ${cards ? 'Two fingers move you closer.' : 'Spread two fingers on a light to go there.'}` : `Drag to turn. ${cards ? 'Scroll to move closer.' : 'Point at a light and scroll to go there.'} Esc to step back.`);
    requestAnimationFrame(() => { stage.world.resize(); this.measure(); });
  }

  #open() {
    const {hooks} = this, body = document.body;
    const stage = this.stage = new Stage(this.host, {
      layers: this.kinds.length, surface: body, limits: {pitch: [-1.2, 1.45], zoom: [.1, 2.2]}, frame: (time, dt) => this.frame(time, dt),
      pick: (x, y, reach) => { const s = this.now; return !s ? -1 : s.V ? stage.world.pickCard(x, y) : stage.world.pick(s.slot, x, y, reach, s.count); },
      place: i => { const s = this.now, P = s && !s.V && stage.world.layers[s.slot]?.pos, o = i * 4; return P && P[o + 3] > 0 ? [P[o], P[o + 1], P[o + 2], P[o + 3]] : null; },
      own: () => { const s = this.now, i = this.mine, q = i >= 0 && stage.place(i), at = q && stage.world.project(q[0], q[1], q[2]); const out = at && (at.x < 0 || at.x > stage.world.width || at.y < 0 || at.y > stage.world.height); return at && (out || !this.shell || stage.world.pick(s.slot, at.x, at.y, 8, s.count) === i) ? i : null; },      // not from behind a wall
      onhover: i => { const s = this.now; if (s?.hot) { s.hot(i); stage.request(); } this.bubble(i < 0 ? '' : s?.tell(i, this.here.variant) ?? ''); },
      ontap: i => {
        const s = this.now; if (!s || hooks.tap?.(i, s, this.here) === true) return;
        this.bubble(i < 0 ? '' : s.tell(i, this.here.variant)); if (i >= 0 && stage.pointer.kind === 'touch') { clearTimeout(this.timer); this.timer = setTimeout(() => this.bubble(''), 3500); }
      },
      ondrag: (dx, dy) => !this.inside && hooks.drag?.(dx, dy, this.here) === true, onrelease: () => hooks.release?.(this.here),
      onlost: () => { this.gone = setTimeout(() => this.#still(true), 3000); }, onrestored: () => { clearTimeout(this.gone); this.#still(false); }
    });
    for (const v of $$('.view')) stage.keys(v); tall.addEventListener('change', () => this.#reach());
    for (const a of this.list) this.#voice(a, false); for (const t of ['focusin', 'click']) document.addEventListener(t, e => { const a = e.target.closest?.('.say :is(a,button,input,select,summary)') && this.list.find(a => a.el.contains(e.target)); if (a) this.#voice(a, true); }, {capture: true, passive: true});
    this.menu[0]?.parentElement.addEventListener('focusin', e => this.#centre(e.target.closest('a')));
    let at = 0; for (const t of ['scroll', 'wheel', 'pointerdown', 'pointermove', 'touchstart', 'keydown']) addEventListener(t, e => { if (t === 'pointermove') { if (at === e.clientX + e.clientY * 1e5) return; at = e.clientX + e.clientY * 1e5; } this.used = performance.now(); }, {capture: true, passive: true});      // a sign of the visitor
    this.#keys();
    document.fonts.load('500 84px "DM Sans"').catch(() => {}).then(() => { stage.world.numerals(); stage.request(); });
    // Labels keep clear of the text, the header, the line of words and the button in the corner.
    stage.blocked = ([l, t, r, b]) => {
      if (this.depth) return false; const {view, box: s} = this.here; if (!this.corner?.width) this.corner = this.lens.getBoundingClientRect(); const c = this.corner;
      if (t < this.head || !view.tall && b > innerHeight - (l < this.line + 16 ? 46 : 6) || b > c.top - 4 && t < c.bottom + 4 && r > c.left - 8 && l < c.right + 8) return true;
      const up = clamp(scrollY - this.here.top, 0, this.here.over); return !view.tall && s && (view.side > 0 ? r > s.left - 12 : l < s.right + 12) && b > s.top - up - 6 && t < s.bottom - up + 6;
    };
    // An address inside the text of a picture opens the whole picture. On a tall screen the text moves until that place stands below the picture.
    const inside = e => e && this.list.find(a => a.el !== e && a.el.contains(e));
    const place = (e, a) => {
      this.measure(); const at = e.getBoundingClientRect().top - $('.hold', a.el).getBoundingClientRect().top, up = clamp(at - this.head - 24, 1, Math.max(1, a.over)), third = lerp(a.enter, a.leave, .3);
      scrollTo({top: tall.matches ? Math.max(a.enter + 1, a.top + at - innerHeight / 2 - 40) : a.over < 1 ? third : up < a.over ? a.enter + up : Math.max(third, a.enter + a.over), behavior: 'instant'});
    };
    // Some pictures begin in the dark and fill up while the page moves. data-land names the part of the way where a link to them arrives.
    const land = () => {
      const e = document.getElementById(location.hash.slice(1)), a = inside(e), own = e?.dataset.land && !tall.matches && this.list.find(a => a.el === e); if (a) return place(e, a);
      if (own) { this.measure(); if (own.over < 40) return scrollTo({top: lerp(own.enter, own.leave, +e.dataset.land), behavior: 'instant'}); }
      if (e?.closest('.ground, .act')) e.scrollIntoView({behavior: 'instant'});
    };
    // The readouts fill in during the first moments and can make the page longer. Until the visitor does something, the address keeps its place.
    let settling = 0; let keep = null; for (const t of ['wheel', 'touchstart', 'pointerdown', 'keydown']) addEventListener(t, () => { settling = 0; keep = null; }, {passive: true});
    // The Tab key can reach a control that lies behind the picture, the header or the line of words, or one whose text is
    // fading because the next picture is on its way. The page then goes where that control and its own picture are complete.
    let tab = -1e4; addEventListener('keydown', e => { if (e.key === 'Tab') tab = performance.now(); }, {capture: true, passive: true});
    document.addEventListener('focusin', e => {
      const a = !this.inside && e.target.closest?.('.say') && inside(e.target); if (!a) return; const r = e.target.getBoundingClientRect(), key = performance.now() - tab < 400, half = innerHeight / 2;
      const hold = () => { place(e.target, a); if (key) keep = {e: e.target, y: e.target.getBoundingClientRect().top, until: performance.now() + 900}; };       // a readout may become a line longer
      if (tall.matches) { if (r.bottom < half + 12 || key && (r.top < half + 24 || r.bottom > innerHeight - 6)) hold(); return; } if (!key) return;
      const late = scrollY > a.leave + 2; if (!late && scrollY > a.enter - 2 && (a.over < 1 || r.top > this.head + 4 && r.bottom < innerHeight - 53)) return;       // 53: the line of words
      if (a.over < 1) scrollTo({top: late ? a.leave : a.enter, behavior: 'instant'}); else hold();
    });
    // A phone that is turned, or a window with a new size, keeps its place, although every picture and every paragraph then begins somewhere else.
    // On a phone the address bar also changes the height, and nothing may move then.
    let upright = tall.matches, wide = innerWidth, line = null, rest = 0; const touch = matchMedia('(hover: none)');
    const lead = () => { line = null; if (scrollY > this.ground) for (const y of [.16, .26, .4]) for (const x of [.5, .3, .7]) { const e = line ? null : document.elementFromPoint(innerWidth * x, innerHeight * y), b = e?.closest(':is(.ground,.pa-next,.pa-foot) *') && e.getBoundingClientRect(); if (b && b.height < innerHeight) line = {e, y: b.top}; } };
    addEventListener('scroll', () => { clearTimeout(rest); rest = setTimeout(lead, 150); }, {passive: true});
    const stay = () => { if (!keep || performance.now() > keep.until) return; scrollTo({top: keep.e ? scrollY + keep.e.getBoundingClientRect().top - keep.y : lerp(keep.a.enter, keep.a.leave, keep.p), behavior: 'instant'}); };
    const resized = () => {
      const w = this.spot, real = tall.matches !== upright || innerWidth !== wide || !touch.matches, until = performance.now() + 900, was = line; upright = tall.matches; wide = innerWidth; this.measure(); if (!w || !real) return;
      if (keep && performance.now() < keep.until) keep.until = until; else keep = !w.below ? {a: this.list[w.i], p: w.p, until} : was && {...was, until};
      stay();
    };
    addEventListener('hashchange', () => requestAnimationFrame(land)); document.addEventListener('click', e => { if (e.target.closest?.('a[href^="#"]')) requestAnimationFrame(land); });      // also when the address names this place already
    const first = () => { settling = performance.now() + 3000; requestAnimationFrame(land); }; if (performance.getEntriesByType('navigation')[0]?.type === 'navigate') { if (document.readyState === 'complete') first(); else addEventListener('load', first); }
    this.#lens(); this.#mark(this.here); this.measure(); new ResizeObserver(() => { this.measure(); if (performance.now() < settling) land(); stay(); }).observe($('main'));
    const grown = new ResizeObserver(all => { for (const {target: e} of all) { const a = this.list.find(a => a.el.contains(e)), at = e.getBoundingClientRect(), top = $('.hold', a.el).getBoundingClientRect().top; if (a.box) Object.assign(a.box, {top: at.top - top, bottom: at.bottom - top}); } this.request(); }); for (const a of this.list) grown.observe($('.say', a.el));      // a sentence became a line longer
    const heights = new ResizeObserver(all => { for (const {target: e} of all) e.parentElement.style.setProperty('--h', e.offsetHeight + 'px'); }); for (const e of $$('.hold')) heights.observe(e); addEventListener('resize', resized); document.fonts.ready.then(() => this.measure());
    const bar = $('.pa-bar'), clear = bar?.classList.contains('pa-clear'), over = () => { const below = scrollY > this.ground - 70; if (clear) bar.classList.toggle('pa-clear', !below); this.lens.hidden = scrollY > this.ground - innerHeight * .8; };
    addEventListener('scroll', () => { over(); stage.asked = -1e4; if (stage.hoverId >= 0) stage.hover(-1); else if (!this.tip.hidden) this.bubble(''); stage.request(); }, {passive: true}); over();
    body.addEventListener('pointermove', () => { if (!this.tip.hidden) this.bubble(this.tip.textContent); });
    this.scene(this.list[0].kind); window.PA.acts = this;
  }
  // The graphics card gave up and did not come back: the still pictures take over.
  #still(on) { if (root.classList.contains('world-off') === on) return; const {el} = this.here; root.classList.toggle('world-off', on); root.classList.toggle('world-on', !on); this.#reach(); requestAnimationFrame(() => { this.measure(); el.scrollIntoView({behavior: 'instant'}); }); }
  // ==== Keys. A click on the picture must not take the keys that move the page. Stepped inside, all of them go to the picture, wherever the focus is.
  #keys() {
    let click = -1e4; addEventListener('pointerdown', () => { click = performance.now(); }, {capture: true, passive: true});
    for (const v of $$('.view')) { v.addEventListener('focus', () => v.classList.toggle('by-hand', performance.now() - click < 600)); v.addEventListener('blur', () => v.classList.remove('by-hand')); }
    addEventListener('keydown', e => {
      if (e.ctrlKey || e.altKey || e.metaKey || $('dialog[open]')) return; const v = e.target.closest?.('.view');
      if (!this.inside) { if (v?.classList.contains('by-hand') && /^(ArrowUp|ArrowDown|PageUp|PageDown|Home|End| )$/.test(e.key)) { e.stopImmediatePropagation(); this.#page(e); } return; }
      if (v || !/^(Arrow(Up|Down|Left|Right)|Home|[-+=xyz[\]])$/i.test(e.key)) return;
      const same = new KeyboardEvent('keydown', {key: e.key, shiftKey: e.shiftKey, cancelable: true}); $('.view', this.here.el).dispatchEvent(same); if (same.defaultPrevented) e.preventDefault();
    }, {capture: true});
    addEventListener('keydown', e => this.#page(e)); for (const t of ['wheel', 'touchstart', 'pointerdown']) addEventListener(t, () => { this.going = null; }, {passive: true});
  }
  // The space bar and the page keys go to the next place where a picture and its text are complete, and never stop between two pictures.
  #page(e) {
    const d = e.key === ' ' ? e.shiftKey ? -1 : 1 : {PageDown: 1, PageUp: -1}[e.key], h = innerHeight;
    if (!d || e.defaultPrevented || e.ctrlKey || e.altKey || e.metaKey || this.inside || $('dialog[open]') || e.target.closest?.('input,textarea,select,button,summary,[contenteditable]')) return;
    const y = this.going && performance.now() < this.going.until ? this.going.to : scrollY; let to = null;
    if (tall.matches) { if (y < this.ground - h * .6) to = Math.max(0, y + d * (h * .5 - 56)); }                                                  // only the lower half shows text
    else { const all = this.list.flatMap(a => { const n = Math.max(1, Math.ceil((a.leave - a.enter) / h - .02)); return Array.from({length: n + 1}, (_, i) => lerp(a.enter + 1, a.leave, i / n)); }); to = d > 0 ? all.find(s => s > y + 8) : all.reverse().find(s => s < y - 8) ?? 0; }
    if (to == null || Math.abs(to - y) > h * 1.3) return; e.preventDefault(); this.going = {to, until: performance.now() + 900}; scrollTo({top: to, behavior: motion.reduced ? 'instant' : 'smooth'});
  }
  // Prepare the later pictures while nothing else is happening.
  prepare(kinds = this.kinds, wait = () => false) {
    const queue = [...kinds], idle = window.requestIdleCallback ?? (f => setTimeout(f, 200));
    const next = () => { if (wait()) { setTimeout(next, 400); return; } const k = queue.shift(); if (!k) return; this.scene(k); idle(next, {timeout: 1500}); };
    setTimeout(next, 900);
  }
}
