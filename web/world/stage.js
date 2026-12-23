// Prime Atlas · stage
// Puts the point world on a page: canvas, camera, dragging, hovering, labels, pausing and picture quality.
// It draws only when something changes, never takes over the scroll wheel and works without WebGL (the page keeps its still picture).
import {World, clamp, lerp, supported} from './engine.js';

const calm = matchMedia('(prefers-reduced-motion: reduce)');
const chosen = (() => { try { return sessionStorage.getItem('pa-motion'); } catch { return null; } })();

// Movement that starts by itself follows the pause switch in the header (ui/site.js). With reduced motion it is off until the visitor turns it on.
export const motion = {
  paused: chosen ? chosen === 'off' : calm.matches, reduced: calm.matches, listeners: new Set(),
  watch(f) { this.listeners.add(f); f(this.paused); return () => this.listeners.delete(f); }
};
document.addEventListener('pa:motion', e => { motion.paused = e.detail.paused; for (const f of motion.listeners) f(motion.paused); });
calm.addEventListener?.('change', e => { motion.reduced = e.matches; });
const KEYS = ['yaw', 'pitch', 'roll', 'dist', 'fov', 'tx', 'ty', 'tz', 'sx', 'sy'];

export class Stage {
  // host: positioned element that receives the canvas. frame(time, dt, stage): returns settings for World.draw, or null to draw nothing.
  constructor(host, {layers = 4, count, frame, surface = host, limits = {}, drag = true, pick, place, own, onhover, ontap, ondrag, onrelease, onlost, onrestored} = {}) {
    if (!supported()) throw Error('WebGL2 is not available.');
    this.host = host; this.surface = surface; this.frame = frame; this.finder = pick; this.place = place; this.own = own; this.onhover = onhover; this.ontap = ontap; this.ondrag = ondrag; this.onrelease = onrelease;
    this.canvas = Object.assign(document.createElement('canvas'), {className: 'world'}); this.canvas.setAttribute('aria-hidden', 'true');
    host.prepend(this.canvas);
    this.world = new World(this.canvas, {layers, count, onLost: () => { host.classList.remove('live'); onlost?.(); }, onRestored: () => { host.classList.add('live'); onrestored?.(); this.request(); }});
    this.view = {yaw: 0, pitch: 0, roll: 0, dist: 4, fov: .62, tx: 0, ty: 0, tz: 0, sx: 0, sy: 0};
    this.goal = {...this.view}; this.rate = 5;
    this.turn = {yaw: 0, pitch: 0, vy: 0, vp: 0}; this.zoom = 1; this.zoomGoal = 1; this.explore = false; this.aim = null; this.looked = 0; this.asked = -1e4;
    this.limits = {pitch: [-1.35, 1.35], zoom: [.35, 2.2], ...limits}; this.canDrag = drag;
    this.pointer = {x: 0, y: 0, over: false, kind: ''}; this.hoverId = -1; this.hoverDue = false; this.shown = false; this.visible = true;
    this.last = 0; this.slow = 0; this.quick = 0; this.limit = 23; this.wait = 4000; this.running = false; this.tags = new Map(); this.time = 0; this.busy = false;
    this.#listen();
    this.world.resize(); this.request();
  }

  #listen() {
    const s = this.surface, P = this.pointer, live = new Map(); let gap = 0, moved = 0;
    new ResizeObserver(() => { if (this.world.resize()) { cancelAnimationFrame(this.due); this.#tick(performance.now()); } }).observe(this.canvas);      // a new size empties the canvas, so it is drawn again before anybody sees that
    new IntersectionObserver(e => { this.visible = e[0].isIntersecting; this.request(); }, {rootMargin: '120px'}).observe(this.host);
    document.addEventListener('visibilitychange', () => { this.last = 0; this.request(); });
    motion.watch(() => this.request());
    const place = e => { const b = this.canvas.getBoundingClientRect(); P.x = e.clientX - b.left; P.y = e.clientY - b.top; P.kind = e.pointerType; };
    const free = e => !e.target.closest?.('a,button,input,select,textarea,label,summary,details,dialog,.say,.pa-bar,.pa-foot,.ground,[data-solid]');
    s.addEventListener('pointerdown', e => {
      P.kind = e.pointerType;                                                                      // also when a button was pressed
      if (e.button || !free(e)) return;
      live.set(e.pointerId, [e.clientX, e.clientY]); moved = 0; place(e); this.held = live.size === 1; gap = 0;
      if (this.explore || e.pointerType === 'mouse') s.setPointerCapture?.(e.pointerId);
    });
    s.addEventListener('pointermove', e => {
      if (e.pointerType === 'mouse' && !e.buttons && live.has(e.pointerId)) up(e);                 // the release never reached the page
      const at = P.x + P.y * 1e5; place(e); P.over = free(e) || live.size > 0; if (at !== P.x + P.y * 1e5) this.asked = performance.now();   // browsers also report a pointer that rests
      const was = live.get(e.pointerId);
      if (!was) { if (e.pointerType !== 'touch' && performance.now() - this.asked < 50) { this.hoverDue = true; this.request(); } return; }
      const dx = e.clientX - was[0], dy = e.clientY - was[1]; live.set(e.pointerId, [e.clientX, e.clientY]); moved += Math.abs(dx) + Math.abs(dy);
      if (live.size === 2 && this.explore) {
        const [a, b] = [...live.values()], d = Math.hypot(a[0] - b[0], a[1] - b[1]), c = this.canvas.getBoundingClientRect(); if (gap) this.zoomBy(gap / d); else this.toward((a[0] + b[0]) / 2 - c.left, (a[1] + b[1]) / 2 - c.top); gap = d; return;
      }
      if (!this.canDrag || moved < 4) return;
      if (this.ondrag?.(dx, dy, this) === true) { this.request(); return; }
      const k = 2.6 / Math.max(420, Math.min(this.world.width, this.world.height)), T = this.turn;
      T.vy = -dx * k; T.vp = e.pointerType === 'touch' && !this.explore ? 0 : dy * k;               // a finger moving up or down scrolls the page
      T.yaw += T.vy; T.pitch += T.vp; this.dragged = true; this.hover(-1); this.request();
    });
    const up = e => {
      const tap = live.delete(e.pointerId) && e.type === 'pointerup' && moved < 6; gap = 0; this.held = live.size > 0;
      if (tap && free(e)) { place(e); const id = P.kind === 'mouse' && this.hoverId >= 0 && performance.now() - this.looked < 300 ? this.hoverId : this.hit(P.kind === 'touch' ? 26 : 14); this.asked = -1e4; this.ontap?.(id, this); }   // the light that the note names
      if (!this.held) this.onrelease?.(this);
      if (e.pointerType === 'touch') P.over = false;
      this.request();
    };
    s.addEventListener('pointerup', up); s.addEventListener('pointercancel', up);
    s.addEventListener('pointerleave', () => { P.over = false; this.hover(-1); });
    s.addEventListener('wheel', e => { if (!this.explore || e.target.closest?.('dialog')) return; e.preventDefault(); place(e); if (e.deltaY < 0) this.toward(P.x, P.y); this.asked = -1e4; this.hover(-1); this.zoomBy(Math.exp(clamp(e.deltaY, -120, 120) * .0016)); }, {passive: false});
  }
  // Arrow keys turn the picture, plus and minus move closer in explore mode, Home puts it back.
  keys(el) {
    el.addEventListener('keydown', e => {
      const s = e.shiftKey ? .3 : .1, move = {ArrowLeft: [-s, 0], ArrowRight: [s, 0], ArrowUp: [0, s], ArrowDown: [0, -s]}[e.key];
      if (move) this.spin(...move); else if (e.key === 'Home') this.home(); else if (this.explore && (e.key === '+' || e.key === '=')) this.zoomBy(.85); else if (this.explore && e.key === '-') this.zoomBy(1.18); else return;
      e.preventDefault();
    });
  }
  zoomBy(k) { if (k < 1 && !this.aim) this.toward(); this.zoomGoal = clamp(this.zoomGoal * k, this.aim?.near ?? this.limits.zoom[0], this.limits.zoom[1]); this.request(); }
  // Moving closer leads to one light and stops in front of it, so the way never ends in the dark. It is the light at the
  // pointer or between the fingers. For a button or a key it is your own, or else the one nearest to the middle.
  toward(x, y) {
    if (!this.place) return; const A = this.aim, W = this.world, by = x != null; if (by && A && Math.hypot(x - A.x, y - A.y) < 30) return;
    const id = by ? this.hit(1e4, x, y) : this.own?.() ?? this.hit(1e4, W.width / 2, W.height / 2), q = id >= 0 && this.place(id); if (!q) return;
    this.aim = {id, x, y, at: A && this.zoom < .99 ? A.at : q.slice(0, 3), near: clamp(clamp(q[3] * 26, .3, .9) / this.view.dist, .03, .8)};
  }
  // What the camera sees: the pose of the picture, the visitor's own turn and the light that is being approached.
  get shot() {
    const v = this.view, T = this.turn, A = this.aim, w = A ? clamp((1 - this.zoom) / (1 - A.near), 0, 1) : 0, s = {...v, yaw: v.yaw + T.yaw, pitch: v.pitch + T.pitch, dist: v.dist * this.zoom};
    if (w) { s.tx = lerp(v.tx, A.at[0], w); s.ty = lerp(v.ty, A.at[1], w); s.tz = lerp(v.tz, A.at[2], w); } return s;
  }
  spin(dy, dp) { this.turn.yaw += dy; this.turn.pitch += dp; this.request(); }
  home() { this.turn.yaw = this.turn.pitch = this.turn.vy = this.turn.vp = 0; this.zoomGoal = 1; this.request(); }

  // Camera poses. look() glides there, jump() arrives at once.
  look(pose, rate) { Object.assign(this.goal, pose); if (rate) this.rate = rate; this.request(); }
  jump(pose = this.goal) { Object.assign(this.goal, pose); Object.assign(this.view, this.goal); this.request(); }

  // Which point is at the pointer. The page may supply its own answer.
  hit(reach = 14, x = this.pointer.x, y = this.pointer.y) { return this.finder ? this.finder(x, y, reach, this) : this.world.pick(0, x, y, reach); }
  hover(id) { if (id === this.hoverId) return; this.hoverId = id; this.surface.classList.toggle('pointing', id >= 0); this.onhover?.(id, this); }

  // A label that stays attached to a place in the world.
  tag(name, el, at) { if (!el) { this.tags.delete(name); return; } this.tags.set(name, {el, at}); this.request(); }
  // It steps aside where it would be cut off (1), touch the text or a control (2), or lie on a label with more weight (3).
  // Its extent around its place is measured once for every text and window. A hidden label needs a little more room to come back.
  // One that has just stepped aside stays away for a quarter of a second (4), so that no label blinks. Then the picture goes on until it is back.
  // While the picture only sways, the labels go along and none of them comes or goes.
  #tags(sway, now) {
    const {width: W, height: H} = this.world, low = H < innerHeight * .7 ? H - 2 : H + 40, all = [...this.tags.values()].sort((a, b) => a.el.weight - b.el.weight), fresh = all.filter(t => !t.el.box), kept = []; let wait = false; if (fresh.length || all.some(t => t.el.why === 4)) sway = false;
    for (const {el} of fresh) el.hidden = false;
    for (const {el} of fresh) { const a = el.getBoundingClientRect(), b = el.firstElementChild.getBoundingClientRect(), air = b.height * .1; el.box = [b.left - a.left, b.top - a.top + air, b.right - a.left, b.bottom - a.top - air]; }
    const {height, k} = this.world;
    for (const {el, at, size} of all) {
      const p = at && this.world.project(...at), [l, t, r, b] = el.box; if (p && size) p.y += Math.max(0, size * height * k / 4 / p.z - 6) * (el.under ? 1 : -1);      // clear of a light that has grown large
      if (sway && el.why != null) { if (!el.why && p) el.style.transform = `translate(${p.x.toFixed(1)}px,${p.y.toFixed(1)}px)`; continue; }
      const q = p && [p.x + l, p.y + t, p.x + r, p.y + b], m = el.hidden ? 3 : -2, far = el.hidden ? 7 : 0, wide = q && [q[0] - far, q[1] - far, q[2] + far, q[3] + far];
      el.why = !q || wide[0] < 2 || wide[1] < 0 || wide[2] > W - 2 || wide[3] > low ? 1 : this.blocked?.(wide) ? 2 : kept.some(k => q[0] < k[2] + m && q[2] > k[0] - m && q[1] < k[3] + m && q[3] > k[1] - m) ? 3 : 0;
      if (!el.why && el.hidden && now - el.since < 250) { el.why = 4; wait = true; }
      if (!el.why) { kept.push(q); el.style.transform = `translate(${p.x.toFixed(1)}px,${p.y.toFixed(1)}px)`; }
      if (el.why && !el.hidden) el.since = now;
      el.hidden = el.why > 0;
    }
    return wait;
  }

  request() { if (this.running) return; this.running = true; this.due = requestAnimationFrame(t => this.#tick(t)); }
  #tick(now) {
    this.running = false;
    if (document.hidden || !this.visible) { this.last = 0; return; }
    const gap = this.last ? now - this.last : 16.7, dt = Math.min(gap, 60) / 1000; this.last = now; if (!motion.paused) this.time += dt;
    const v = this.view, g = this.goal, T = this.turn, k = motion.reduced ? 1 : 1 - Math.exp(-dt * this.rate); let moving = false;
    for (const q of KEYS) { const d = g[q] - v[q]; if (Math.abs(d) > 1e-5) { v[q] += Math.abs(d) < 2e-4 ? d : d * k; moving = true; } }
    if (!this.held && (Math.abs(T.vy) > 1e-4 || Math.abs(T.vp) > 1e-4) && !motion.reduced) { const f = Math.exp(-dt * 4.2); T.vy *= f; T.vp *= f; T.yaw += T.vy; T.pitch += T.vp; moving = true; } else if (!this.held) T.vy = T.vp = 0;
    const [lo, hi] = this.limits.pitch; T.pitch = clamp(T.pitch, lo - v.pitch, hi - v.pitch);
    const z = this.zoomGoal - this.zoom; if (Math.abs(z) > 1e-4) { this.zoom += z * (motion.reduced ? 1 : 1 - Math.exp(-dt * 9)); moving = true; }
    this.world.resize();
    const s = this.frame?.(this.time, dt, this); if (!s) { this.last = 0; return; }
    if (this.aim) moving = this.#follow(dt) || moving;
    this.world.camera(this.shot);
    const tween = this.world.step(now);
    this.world.draw({time: this.time, ...s});
    if (this.after) { const f = this.after; this.after = null; f(); }                              // the picture is still in the canvas here
    this.busy = moving || tween || s.live === true;
    // The picture goes on moving for a moment under a hand that has come to rest, and the note then names the light that is there now.
    if (!this.held && (this.hoverDue || now - this.asked < 2500 && (!this.busy || now - this.looked > 100))) { this.hoverDue = false; this.looked = now; this.hover(this.pointer.over && this.pointer.kind !== 'touch' ? this.hit() : -1); }
    const wait = this.#tags(s.sway && !this.busy, now);
    if (!this.shown) { this.shown = true; this.host.classList.add('live'); }
    if (this.busy || wait) { this.#pace(gap); this.request(); }
    else if (s.sway) { this.running = true; this.due = requestAnimationFrame(() => { this.running = false; this.request(); }); }      // for so slow a movement every second frame is enough
    else this.last = 0;
  }
  // The light that is being approached may itself be on its way, and the visitor may change to another one.
  #follow(dt) {
    const A = this.aim, q = this.place(A.id), k = motion.reduced ? 1 : 1 - Math.exp(-dt * 6); let far = 0; if (this.zoom > .998 && this.zoomGoal > .998 || !q) { this.aim = null; return true; }
    for (let i = 0; i < 3; i++) { const d = q[i] - A.at[i]; A.at[i] += d * k; far += Math.abs(d); } return far > 1e-4;
  }
  // Fewer pixels when frames stay slow for a while, and more again after some seconds with time to spare. The next frame takes on the new size.
  // A browser that draws only 30 frames a second to save power is no faster with fewer pixels, so there all of them return and stay.
  #pace(ms) {
    if (ms > 250) return; const w = this.world, q = w.quality; this.mean = (this.mean ?? ms) * .9 + ms * .1;
    this.slow = ms > this.limit ? this.slow + 1 : Math.max(0, this.slow - .5); this.quick = ms < 20 ? this.quick + ms : Math.max(0, this.quick - 1000);
    if (this.slow > 26) {
      this.slow = this.quick = 0; if (this.rose) { this.rose = false; this.wait *= 2; } if (q === 1) this.full = this.mean;
      if (q > .5) w.quality = Math.max(.5, q * .82); else if (this.mean > this.full * .9) { w.quality = 1; this.limit = this.mean * 1.3; }
    } else if (this.quick > this.wait && q < 1) { this.quick = 0; this.rose = true; w.quality = Math.min(1, q / .82); }
  }
}
