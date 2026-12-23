// Prime Atlas · how the atlas opens: one view with its title. The picture from the gallery waits in the place of the
// model. The live model takes over, comes closer, leans once to show its depth and rests. Then it is yours to turn.
// "Change this model" opens the workspace with its settings, and F does the same. "Back to the picture", F or Escape close it.
(() => {
  'use strict';
  const {PA, ATLAS} = window, root = document.documentElement, body = document.body, $ = id => document.getElementById(id);
  const put = (id, text) => { const e = $(id); if (e.textContent !== text) e.textContent = text; };
  const clamp = t => Math.min(1, Math.max(0, t)), ease = t => { t = clamp(t); return t * t * t * (t * (6 * t - 15) + 10); };
  const stage = $('stage'), poster = $('poster'), meter = $('show-meter'), calm = () => PA.paused;
  const HINT = matchMedia('(pointer: coarse)').matches ? 'Drag to turn, pinch to come closer, tap a point.' : 'Drag to turn it, scroll to come closer, select a point to read it.';
  const FIT = .532;                                 // in a preview picture, the frame of the model has this radius (in heights of the picture)
  const TURN = 15000, NEAR = 1500, LEAN = 12000;    // milliseconds: one view while playing, coming closer, one lean

  // ---- The address: #view=60, #play=60, and after a visit to the gallery also its search or subject
  const read = () => { const p = new URLSearchParams(location.hash.slice(1)), play = p.has('play'), raw = p.get(play ? 'play' : 'view') ?? ''; return /^\d{1,4}$/.test(raw) ? {id: +raw, play, q: (p.get('q') ?? '').trim().slice(0, 120), topic: p.get('topic') ?? ''} : null; };
  const elsewhere = () => /^#(index$|(tour|proof|note|number)=\d)/.test(location.hash);
  const asked = read(); let seen = null; try { seen = JSON.parse(sessionStorage.getItem('pa-view')); } catch {}      // title and text, handed over by the gallery

  let at = asked ? asked.id : elsewhere() ? null : 220, intro = !asked, q = asked?.q ?? '', within = asked?.q ? asked.topic : '', every = !!asked?.play && !asked.q && !asked.topic, playing = !!asked?.play;
  let list = [], live = null, act = null, frame = 0, last = 0, visit = 0, touched = false;

  const row = id => ATLAS.views?.get(id) ?? (seen?.[0] === id ? seen : null), gallery = p => '../views/index.html#' + new URLSearchParams(p);
  function words() {
    const v = row(at);
    if (v && !intro && !touched) {
      put('show-subject', v[1]); put('show-title', v[2]); put('show-text', v[3]); document.title = `${v[2]} · Prime Atlas`;
      if (list.length) put('show-place', `${PA.fmt(list.indexOf(at) + 1)} of ${PA.fmt(list.length)}${q ? ` matching “${q}”` : ''}`);
      $('show-subject').href = gallery({topic: v[1]}); $('show-leave').href = gallery({...(q ? within ? {topic: within, q} : {q} : {topic: v[1]}), near: v[0]}); $('show-link').hidden = false;
    } else if (touched) { put('show-subject', '3D atlas'); $('show-subject').href = 'index.html'; put('show-title', $('scene').textContent); document.title = `${$('scene').textContent} · Prime Atlas`; put('show-text', [...$('scope').children].map(e => e.textContent.trim()).filter(Boolean).join(' · ')); put('show-place', 'with your settings'); $('show-link').hidden = true; }
    body.classList.toggle('unnamed', !intro && !v && !touched);
  }
  // Previous and next stay inside the search or the subject.
  function neighbours() {
    const all = ATLAS.order.map(i => ATLAS.views.get(i)); let hit = every ? ATLAS.order : [];
    if (q) {
      const w = PA.fold(q).split(' ').filter(Boolean), has = (text, x) => PA.fold(text).includes(x);
      hit = all.filter(v => (!within || v[1] === within) && w.every(x => /^#\d+$/.test(x) ? +x.slice(1) === v[0] : has(v[1] + ' ' + v[2] + ' ' + v[3], x))).map((v, i) => [w.every(x => has(v[1] + ' ' + v[2], x)) ? 0 : 1, i, v[0]]).sort((a, b) => a[0] - b[0] || a[1] - b[1]).map(x => x[2]);
    }
    if (!hit.includes(at)) { q = within = ''; every = false; hit = all.filter(v => v[1] === row(at)?.[1]).map(v => v[0]); }
    return hit;
  }
  const picture = id => { const src = ATLAS.picture(id); if (poster.getAttribute('src') !== src) poster.src = src; poster.hidden = false; };
  const say = (text, again) => { const e = $('show-note'); e.replaceChildren(text); if (again) { const b = document.createElement('button'); b.type = 'button'; b.textContent = 'Try again'; b.addEventListener('click', again); e.append(' ', b); } };
  const line = (t, on = true) => { meter.classList.toggle('on', on); meter.firstElementChild.style.transform = `scaleX(${clamp(t)})`; };
  const label = () => { const b = $('show-play'); b.setAttribute('aria-pressed', playing); b.classList.toggle('on', playing); b.lastElementChild.textContent = playing ? 'Pause' : 'Play'; };
  function key() { const l = $('legend'); if (active()) $('show-text').after(l); else $('how').before(l); }          // the colours are explained beside the title

  // ---- One view after another
  const active = () => body.classList.contains('show');
  let late = 0;
  function wait(id) { clearTimeout(late); body.classList.add('waiting'); picture(id); if (live) late = setTimeout(() => { if (body.classList.contains('waiting')) say('Loading the live model'); }, 350); }
  function go(id) {
    if (id == null || !ATLAS.views?.has(id)) return; const mine = ++visit; halt(); at = id; intro = touched = false; if (!list.includes(id)) list = neighbours(); words(); wait(id); address();
    if (live) setTimeout(() => { if (mine === visit) live.open(id); }, calm() ? 0 : 160);
    const next = list[(list.indexOf(id) + 1) % list.length]; new Image().src = ATLAS.picture(next); if (playing) for (const p of ATLAS.missing(next)) if (p !== 'stars') ATLAS.need(p).catch(() => {});
  }
  const step = d => { if (list.length) go(list[(list.indexOf(at) + d + list.length) % list.length]); };
  function address() { if (at == null || intro || !ATLAS.views?.has(at)) return; const v = row(at), p = q ? `&from=patterns&${new URLSearchParams(within ? {topic: within, q} : {q})}` : ''; try { history.replaceState(history.state, '', `#view=${at}${p}`); } catch {} document.title = `${v[2]} · Prime Atlas`; }
  // The program has opened a view: from here, from its index, from a tour or by a key.
  function opened(id, tour) {
    if (tour) { at = id; intro = touched = false; if (active()) leave(); document.title = `${$('tourCaption').textContent} · Prime Atlas`; return; }
    if (id !== at) { at = id; intro = false; if (ATLAS.views.has(id) && !list.includes(id)) list = neighbours(); }
    touched = !ATLAS.views.has(id); if (!intro) address(); if (!active()) return;
    words(); if (!touched) picture(id); body.classList.add('waiting'); const mine = ++visit; let n = 0;
    const look = () => { if (mine !== visit) return; if (n++ < 2 || !live?.settled()) { requestAnimationFrame(look); return; } reveal(); }; requestAnimationFrame(look);
  }
  function reveal() { clearTimeout(late); if (touched) words(); body.classList.remove('waiting', 'near'); say(live.flat() ? HINT.replace('Drag to turn it', 'Drag to move it') : HINT); line(0, playing); perform(!touched); }

  // ---- Movement
  function perform(arrive) {
    const c = live.cam, own = {...c}, box = stage.getBoundingClientRect(), pic = poster.getBoundingClientRect(), flat = live.flat(), R = Math.max(38, Math.min((box.width - 32) / 2, (box.height - 24) / 2)), k = FIT * pic.height / R;
    const from = {zoom: own.zoom * k, x: own.x * k + pic.left + pic.width / 2 - box.left - box.width / 2, y: own.y * k + pic.top + pic.height / 2 - box.top - box.height / 2};
    act = {t: arrive ? 0 : NEAR * .6, n: 0, slow: 0, near: arrive && !calm() && !flat && k > .2 && k < 1.6, lean: !calm() && !flat && !live.quiet.has(at), step(t) {
      let on = false;
      if (this.near) { const e = ease(t / NEAR); for (const i in from) c[i] = from[i] + (own[i] - from[i]) * e; on = true; if (t >= NEAR) this.near = false; }
      if (this.lean) { const s = clamp((t - NEAR * .6) / (playing ? TURN - NEAR : LEAN)); c.yaw = own.yaw + (playing ? .61 * (1 - Math.cos(Math.PI * s)) : .4 * Math.sin(Math.PI * s) ** 2); on = true; if (s >= 1) this.lean = false; }
      if (on) live.redraw(true); if (playing) { line(t / TURN); if (t >= TURN) step(1); } return on || playing;
    }, settle() { if (this.near) { Object.assign(c, {zoom: own.zoom, x: own.x, y: own.y}); live.redraw(); } this.near = false; }};
    last = 0; act.step(act.t); if (!frame) frame = requestAnimationFrame(tick);
  }
  function tick(now) {
    frame = 0; if (!act) return; const dt = last ? now - last : 0; last = now; const mine = act;
    if (!document.hidden && live.settled()) { act.t += Math.min(dt, 120); if (act.n++ > 4 && dt > 140 && ++act.slow > 3) { act.settle(); act.lean = false; } if (!act.step(act.t) && act === mine) act = null; }      // too heavy to move: stand still
    if (act && !frame) frame = requestAnimationFrame(tick);
  }
  function halt() { act?.settle(); act = null; }
  function play(on = !playing) { playing = on; label(); line(0, on); if (on && act == null && live && !body.classList.contains('waiting')) perform(false); else if (!on && act) act.lean = false; }
  // A hand on the model stops what moves by itself.
  stage.addEventListener('pointerdown', () => { if (!active()) return; if (playing) play(false); if (act) act.lean = false; }, true);
  stage.addEventListener('wheel', () => { if (!active() || !live) return; if (playing) play(false); if (act) { act.near = act.lean = false; } near(); }, {capture: true, passive: true});
  const near = () => requestAnimationFrame(() => { if (live) body.classList.toggle('near', active() && (live.cam.zoom > 1.3 || Math.hypot(live.cam.x, live.cam.y) > 80)); });      // the drawing is larger than its place: soften the edges
  for (const type of ['pointerup', 'dblclick', 'keyup']) addEventListener(type, near); stage.addEventListener('pointermove', e => { if (e.pointerType === 'touch') near(); }, true);
  document.addEventListener('pa:motion', e => { if (e.detail.paused && act) { act.settle(); act.lean = false; } });
  document.addEventListener('visibilitychange', () => { last = 0; });

  // ---- Title or controls
  const swap = f => { if (document.startViewTransition && !calm() && live) document.startViewTransition(f).finished.catch(() => {}); else f(); };
  function leave() { if (!active()) return; if (playing) play(false); halt(); visit++; clearTimeout(late); line(0, false); body.classList.remove('show', 'clean', 'waiting', 'near', 'unnamed'); root.dataset.keys = 'own'; key(); live?.resize(); ATLAS.fill(); }
  function enter() { if (active()) return; body.classList.add('show', 'clean'); delete root.dataset.keys; live.leaveTour(); key(); if (touched || row(at)) words(); say(HINT); live.resize(); }
  // A large window shows the settings beside the model. A small one opens them with it, and has a button for them later.
  const more = $('mobilePanel'), panel = $('panel'); let wide = false; more.setAttribute('aria-controls', 'panel'); more.setAttribute('aria-expanded', 'false');
  const controls = () => swap(() => { leave(); const small = more.offsetWidth > 0; if (small) more.click(); live.resize(); (small ? panel : $('overlay')).focus({preventScroll: true}); });
  new MutationObserver(() => { const on = body.classList.contains('panelOpen'); if (on === wide) return; wide = on; more.setAttribute('aria-expanded', on); if (on) panel.scrollTop = 0; else if (!active() && (document.activeElement === body || panel.contains(document.activeElement))) more.focus({preventScroll: true}); }).observe(body, {attributes: true, attributeFilter: ['class']});
  const back = () => { if (!active() && live) swap(() => { live.tidy(); enter(); $('show-controls').focus({preventScroll: true}); }); };
  for (const e of [$('panel'), $('action'), $('modal'), document.querySelector('#app nav')]) for (const type of ['click', 'input']) e.addEventListener(type, x => { if (!active() && x.target.closest('button:not([data-act=closePanel]),input,select')) touched = true; }, true);

  function press(e, k) {                                    // keys while the title is shown. True means: done.
    if (e.defaultPrevented) return true; const on = e.target.closest?.('button,a,summary');
    if (k === 'arrowleft' || k === 'arrowright') { e.preventDefault(); step(k === 'arrowleft' ? -1 : 1); return true; }
    if (k === ' ') { if (!on) { e.preventDefault(); play(); } return true; }
    if (k === 'enter' || k === 'tab' || k === 'shift') return true;
    if (k === 'escape') { if (!$('inspect').hidden) { e.preventDefault(); live.clearSelection(); live.redraw(); } else if (playing) { e.preventDefault(); play(false); } return true; }
    if (k === 'f') { e.preventDefault(); controls(); return true; }
    if (k === 'x') { e.preventDefault(); const a = list.length > 1 ? list.filter(i => i !== at) : ATLAS.order; go(a[Math.floor(Math.random() * a.length)]); return true; }
    return false;
  }
  $('show-controls').addEventListener('click', controls); $('show-return').addEventListener('click', back);
  $('show-back').addEventListener('click', () => step(-1)); $('show-next').addEventListener('click', () => step(1)); $('show-play').addEventListener('click', () => play());
  $('show-link').addEventListener('click', async e => { const url = new URL(`#view=${at}`, location.href.replace(/#.*$/, '')).href, b = e.currentTarget; try { await navigator.clipboard.writeText(url); b.textContent = 'Link copied'; } catch { prompt('Link to this view', url); } setTimeout(() => { b.textContent = 'Copy link'; }, 2200); });
  let sx = null; $('show').addEventListener('touchstart', e => { sx = e.touches.length === 1 ? [e.touches[0].clientX, e.touches[0].clientY] : null; }, {passive: true});
  $('show').addEventListener('touchend', e => { if (!sx || !live) return; const t = e.changedTouches[0], dx = t.clientX - sx[0]; if (Math.abs(dx) > 60 && Math.abs(dx) > 2 * Math.abs(t.clientY - sx[1])) step(dx < 0 ? 1 : -1); sx = null; }, {passive: true});
  addEventListener('hashchange', () => {
    const a = read(); if (!a || ATLAS.views && !ATLAS.views.has(a.id)) return; q = a.q; within = q ? a.topic : ''; every = a.play && !a.q && !a.topic; list = [];
    if (!live) { at = a.id; intro = touched = false; playing = a.play; if (ATLAS.views) list = neighbours(); words(); picture(at); return; }      // the program is still on its way and opens this view when it arrives
    if (active() || a.play || location.hash.includes('from=patterns')) { enter(); playing = a.play; label(); go(a.id); } else live.open(a.id);
  });
  // On a phone the model stands above the words.
  new ResizeObserver(() => root.style.setProperty('--words', `${$('show').offsetHeight}px`)).observe($('show'));

  ATLAS.onprogress = p => { if (body.classList.contains('waiting') || body.classList.contains('fetching')) line(p); };
  ATLAS.onwait = (on, id) => { body.classList.toggle('fetching', on && !active()); if (on && active()) { if (id !== at && ATLAS.views.has(id)) { at = id; intro = touched = false; if (!list.includes(id)) list = neighbours(); words(); } wait(id); } else if (on) picture(id); line(0, on); };
  ATLAS.onfail = (e, again) => { console.error(e); line(0, false); say('The live model did not arrive.', () => { say('Loading the live model'); again(); }); if (!active()) { body.classList.remove('fetching'); } };
  ATLAS.show = {
    get first() { return at; }, active, opened, leave, key: press,
    back, toggle() { active() ? leave() : back(); },
    play(ids) { list = ids; q = within = ''; every = false; playing = true; label(); enter(); go(ids[0]); },
    // The program is running. Open what the address asks for.
    begin() { live = ATLAS.live; for (const b of ['controls', 'back', 'next', 'play']) $(`show-${b}`).disabled = false; label(); key(); if (at == null) leave(); else live.open(at); }
  };

  // ---- First the words and the picture, then the program and its data
  if (at != null) picture(at); words();
  function load() {
    ATLAS.index.then(d => {
      if (at != null && !ATLAS.views.has(at)) { at = 220; intro = true; playing = false; picture(at); }
      if (at != null) { list = neighbours(); words(); } return ATLAS.load(at);
    }).catch(e => { console.error(e); line(0, false); say('The atlas did not arrive completely.', () => location.reload()); });
  }
  load();
})();
