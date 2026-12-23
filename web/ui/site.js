// Prime Atlas · header, menus, your number, search and the pause switch. Runs on every page.
// Nothing leaves the browser: the number is kept in this tab's session storage only.
'use strict';
(() => {
  const root = document.documentElement, base = new URL('..', document.currentScript.src);
  root.classList.add('js', 'pa-ready');                                 // js is there since the first paint, see ui/first.js
  const session = {
    get(k) { try { return sessionStorage.getItem(k); } catch { return null; } },
    set(k, v) { try { v == null ? sessionStorage.removeItem(k) : sessionStorage.setItem(k, v); } catch {} }
  };
  // The address follows what is on screen. It is written when things rest, because Safari stops a page that changes it too often.
  let resting = 0; const address = (h, now) => { clearTimeout(resting); const put = () => { if (location.hash !== h) try { history.replaceState(history.state, '', h); } catch {} }; if (now) put(); else resting = setTimeout(put, 200); };
  addEventListener('hashchange', () => clearTimeout(resting));
  const make = (tag, props = {}, ...kids) => { const e = Object.assign(document.createElement(tag), props); e.append(...kids); return e; };
  const say = (type, detail) => document.dispatchEvent(new CustomEvent(type, {detail}));
  const fmt = n => n.toLocaleString('en-US');

  // ---- Your number: the time of arrival read as one number, 14:32 gives 1,432. Midnight counts as 24.
  const MAX = 16383, valid = n => Number.isInteger(n) && n >= 1 && n <= MAX;
  const now = () => { const d = new Date(), h = d.getHours() || 24, m = d.getMinutes(); return {n: h * 100 + m, time: `${String(h % 24).padStart(2, '0')}:${String(m).padStart(2, '0')}`}; };
  const shared = () => { const m = location.hash.match(/^#n=(\d{1,5})$/); return m && valid(+m[1]) ? +m[1] : null; };
  let number = Number(session.get('pa-number')), arrived = session.get('pa-time') || '';
  if (shared()) { number = shared(); arrived = ''; } else if (!valid(number)) { const t = now(); number = t.n; arrived = t.time; }
  const keep = () => { session.set('pa-number', number); session.set('pa-time', arrived); };
  keep();
  function setNumber(n, time = '') { if (!valid(n)) return false; const changed = n !== number; number = n; arrived = time; keep(); label(); if (shared() && shared() !== n) try { history.replaceState(history.state, '', location.pathname + location.search); } catch {} if (changed || time) say('pa:number', {number, arrived}); return true; }
  addEventListener('hashchange', () => { if (shared()) setNumber(shared()); });
  // An address that names a folded section opens it.
  const unfold = () => { let d = null; try { d = document.getElementById(decodeURIComponent(location.hash.slice(1))); } catch {} if (d?.tagName === 'DETAILS' && !d.open) { d.open = true; d.scrollIntoView(); } };
  addEventListener('hashchange', unfold); if (location.hash.length > 1) addEventListener('load', unfold);

  // ---- Movement that starts by itself can be paused everywhere with one switch. The visitor's own choice counts more than the setting of the system.
  const calm = matchMedia('(prefers-reduced-motion: reduce)'), chosen = () => session.get('pa-motion');
  let paused = chosen() ? chosen() === 'off' : calm.matches;
  function setMotion(off, own = true) { paused = off; if (own) session.set('pa-motion', off ? 'off' : 'on'); label(); say('pa:motion', {paused}); }
  calm.addEventListener?.('change', e => { if (e.matches && chosen() === 'on') session.set('pa-motion', null); setMotion(e.matches || chosen() === 'off', false); });
  // The Back button can bring a page back as it was left. The number and the pause switch may have changed since then.
  addEventListener('pageshow', e => { if (!e.persisted) return; const n = Number(session.get('pa-number')), off = chosen() ? chosen() === 'off' : calm.matches; if (valid(n) && n !== number) setNumber(n, session.get('pa-time') || ''); if (off !== paused) setMotion(off, false); });

  // A link to this same page keeps the page and only moves within it.
  const plain = u => u.href.replace(/[#?].*$/, '').replace(/\/index\.html$/, '/').replace(/\.html$/, ''), link = href => { const u = new URL(href, base); return u.hash && plain(u) === plain(new URL(location.href)) ? u.hash : u.href; };
  const fold = v => v.toLowerCase().normalize('NFKD').replace(/[\u0300-\u036f'’^]/g, '').replace(/(\d)[,\s](?=\d{3}\b)/g, '$1').replace(/\s*[−–-]\s*/g, '-').replace(/\s*\+\s*/g, '+').replace(/\s+/g, ' ').trim();

  window.PA = {base, fmt, fold, MAX, get number() { return number; }, get arrived() { return arrived; }, setNumber, now, address, get paused() { return paused; }, setMotion, openNumber, openSearch};

  // ---- Header
  const bar = document.querySelector('.pa-bar'), $ = s => bar?.querySelector(s);
  const chip = $('.pa-number'), still = $('.pa-still'), burger = $('.pa-burger'), find = $('.pa-find'), drops = [...document.querySelectorAll('.pa-drop')];
  function label() {
    root.classList.toggle('motion-off', paused);
    if (chip) { chip.hidden = false; chip.replaceChildren(make('i', {className: 'pa-dot'}), fmt(number)); chip.setAttribute('aria-label', `Your number is ${fmt(number)}. Change it.`); }
    if (still) { still.hidden = false; still.setAttribute('aria-pressed', paused); still.setAttribute('aria-label', paused ? 'Resume motion' : 'Pause motion'); still.title = paused ? 'Resume motion' : 'Pause motion'; }
    for (const e of document.querySelectorAll('[data-pa=number]')) e.textContent = fmt(number);
    for (const e of document.querySelectorAll('[data-arrive]')) e.textContent = arrived ? `You arrived at ${arrived}${arrived.startsWith('00') ? '. Midnight counts as 24' : ''}, so this is your number.` : 'This is your number.';
  }
  label();
  chip?.addEventListener('click', () => openNumber());
  still?.addEventListener('click', () => setMotion(!paused));
  if (find) { find.hidden = false; find.addEventListener('click', openSearch); }

  const wide = matchMedia('(min-width: 58.8125em)'), nav = $('.pa-nav'); let behind = [];
  // While the menu covers the page, the Tab key and a screen reader cannot reach what lies behind it.
  function menu(open) {
    if (!bar || !burger) return;
    bar.classList.toggle('open', open); burger.setAttribute('aria-expanded', open); burger.textContent = open ? 'Close' : 'Menu'; root.style.overflow = open ? 'hidden' : '';
    for (const e of behind) e.inert = false; behind = open ? [...document.body.children].filter(e => !e.contains(bar) && !e.inert && !e.matches('dialog,script,style')) : []; for (const e of behind) e.inert = true;
    if (open) for (const d of drops) d.open = d === drops[0];
  }
  // The menu stands before its button in the page, so the focus goes back to it: to the first entry after a key, to the menu as a whole after a finger.
  if (burger) { burger.hidden = false; nav.tabIndex = -1; burger.addEventListener('click', e => { const open = !bar.classList.contains('open'); menu(open); if (open) (e.detail ? nav : nav.querySelector('summary,a')).focus({preventScroll: true}); }); }
  wide.addEventListener?.('change', () => menu(false));
  for (const d of drops) d.addEventListener('toggle', () => { if (d.open && wide.matches) for (const o of drops) if (o !== d) o.open = false; });
  document.addEventListener('click', e => {
    if (wide.matches) for (const d of drops) if (d.open && (!d.contains(e.target) || e.target.closest('.pa-panel a'))) d.open = false;
    if (e.target.closest('.pa-nav a')) menu(false);
  });
  bar?.addEventListener('focusout', e => { if (wide.matches && e.relatedTarget) for (const d of drops) if (d.open && !d.contains(e.relatedTarget)) d.open = false; });
  document.addEventListener('keydown', e => {
    if (e.key === 'Escape') {
      const d = wide.matches && drops.find(d => d.open); if (d) { d.open = false; if (d.contains(document.activeElement)) d.querySelector('summary').focus(); e.preventDefault(); }
      else if (bar?.classList.contains('open')) { menu(false); burger.focus(); e.preventDefault(); }
    }
    if (root.dataset.keys === 'own') return;                                  // the open controls of the atlas use the same keys
    const typing = e.target.closest?.('input,textarea,select,[contenteditable]');
    if (((e.key === 'k' || e.key === 'K') && (e.ctrlKey || e.metaKey)) || (e.key === '/' && !typing && !e.ctrlKey && !e.metaKey && !e.altKey)) { e.preventDefault(); openSearch(); }
  });

  // ---- On a touch screen a finger that wants to scroll often begins on a slider. The slider therefore waits until the finger
  // moves sideways, rests for a moment or lifts. When the browser takes the finger for scrolling, the old value comes back.
  let press = null; const sure = () => { if (!press || press.sure) return; press.sure = true; if (press.to == null || press.to === press.v) return; press.e.value = press.to; press.e.dispatchEvent(new Event('input', {bubbles: true})); };
  addEventListener('pointerdown', e => { const r = e.pointerType !== 'mouse' && e.target.closest?.('input[type=range]'); press = r ? {e: r, v: r.value, x: e.clientX, y: e.clientY, t: performance.now(), sure: false} : null; }, {capture: true, passive: true});
  addEventListener('pointermove', e => { if (press && !press.sure && Math.abs(e.clientX - press.x) > Math.max(5, Math.abs(e.clientY - press.y))) sure(); }, {capture: true, passive: true});
  addEventListener('input', e => { if (!press || press.sure || !e.isTrusted || e.target !== press.e) return; press.to = press.e.value; if (performance.now() - press.t > 240) press.sure = true; else e.stopImmediatePropagation(); }, true);
  addEventListener('pointerup', () => { sure(); press = null; }, {capture: true, passive: true});
  addEventListener('pointercancel', () => { const p = press; press = null; if (!p || p.e.value === p.v) return; p.e.value = p.v; if (p.sure) p.e.dispatchEvent(new Event('input', {bubbles: true})); }, {capture: true, passive: true});

  // ---- A press outside closes a dialog. Its own edge does not, and neither does a selection that ends outside, nor the second half of a double click on the button that opened it.
  const outside = (d, e) => { const r = d.getBoundingClientRect(); return e.target === d && (e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom); };
  const dismiss = d => { let down = false; d.addEventListener('pointerdown', e => { down = outside(d, e); }); d.addEventListener('click', e => { if (down && e.detail < 2 && performance.now() - d.since > 400 && outside(d, e)) d.close(); }); };
  const unveil = d => { d.since = performance.now(); d.showModal(); };

  // ---- The dialog that changes your number
  let dial;
  function openNumber() {
    if (!dial) {
      const input = make('input', {type: 'text', inputMode: 'numeric', autocomplete: 'off', name: 'n', maxLength: 7}); input.setAttribute('aria-label', 'Your number, from 1 to 16,383');
      const said = make('span', {}), note = make('p', {}, said, ' Yours is the white light in the pictures. It stays in this browser tab.'); note.setAttribute('aria-live', 'polite');
      const form = make('form', {method: 'dialog'}, input, make('button', {className: 'pa-btn solid', type: 'submit', textContent: 'Use it'}));
      const clock = make('button', {className: 'pa-btn', type: 'button'}), close = make('button', {className: 'pa-btn', type: 'button', textContent: 'Close'});
      dial = make('dialog', {className: 'pa-dial'}, make('h2', {textContent: 'Your number'}), form, note, make('div', {className: 'pa-row'}, clock, close));
      dial.setAttribute('aria-label', 'Your number'); dial.input = input; dial.clock = clock;
      dial.tell = wrong => { said.textContent = `Choose ${wrong ? 'a whole' : 'any'} number from 1 to 16,383.`; said.classList.toggle('bad', wrong); if (wrong) input.setAttribute('aria-invalid', 'true'); else input.removeAttribute('aria-invalid'); };
      input.addEventListener('input', () => { if (said.classList.contains('bad')) dial.tell(false); });
      form.addEventListener('submit', e => {
        const n = Number(input.value.replace(/[,\s]/g, ''));
        if (valid(n)) { setNumber(n); return; }
        e.preventDefault(); dial.tell(true); input.focus(); input.select();
      });
      clock.addEventListener('click', () => { const t = now(); setNumber(t.n, t.time); dial.close(); });
      close.addEventListener('click', () => dial.close());
      dismiss(dial);
      document.body.append(dial);
    }
    menu(false);
    dial.tell(false);
    dial.clock.textContent = `Use the time, ${now().time}`; dial.input.value = fmt(number); unveil(dial); dial.input.select();
  }

  // ---- Search across results, pages, the 939 views and numbers
  const PAGES = [
    ['always', 'Erdős–Ulam problem 1183, Part I', 'Extremal set theory · Lean verified', 'erdos-1183/', 'monochromatic sublattice boolean lattice two colors coloring closed family union intersection subsets sets'],
    ['every', 'Dainiak’s conjecture', 'Graph theory · Lean verified', 'dainiak/', 'graph bipartite maximal independent sets minimum vertices graphs'],
    ['almost none', 'Conjecture C on the hypercube', 'Discrete geometry · Lean verified', 'conjecture-c/index.html', 'cube vertices subspace dimension groenland johnston intersection'],
    ['at least', 'The 14-bit covering problem', 'Coding theory · Lean verified', 'covering.html', 'code binary covering radius guesses k2(14,4) 688 128 strings errors hamming'],
    ['either', 'Evans and Van Veen’s Conjecture 4.9', 'Number theory · Lean verified · Preprint v1', 'conjecture-4-9/index.html', 'jacobi symbol quadratic form representation sign coefficient'],
    ['exactly when', 'Cube roots in ring class fields', 'Number theory · Preprint v1 · Congruences checked in Lean', 'cube-roots/', 'conjecture 7.4 7.7 evans modulo 27 cubic discriminant'],
    ['the first', 'The first gap on 16 points', 'Graphs and topology · Computer-assisted proof', 'first-gap/', '6911 cliques open sets topology ideals order'],
    ['not every', 'Sun’s Conjecture 8.1', 'Number theory · Lean verified', 'sun-8-1/', 'counterexample discriminant -128 class number quadratic forms'],
    ['', 'All results, papers and proofs', 'Every PDF and proof archive', 'index.html#research', 'research papers proofs lean download pdf zip conjectures'],
    ['', 'Research Engine', 'Nine searches at one dated checkpoint', 'engine/', 'engine labs cube graph minimum learning'],
    ['', 'Prime views', '939 pictures of the primes', 'views/index.html', 'gallery patterns explore atlas pictures'],
    ['', '3D atlas', 'Every view as a moving model', 'atlas/index.html#view=54', 'atlas three dimensions density play'],
    ['', 'Prime cube', '16,384 patterns, two endings each', 'cube/index.html', 'cube 14-bit pattern endings gray code'],
    ['', 'Prime map', '252,252,704,148,404 primes in 4,096 intervals', 'index.html#prime-map', 'census torus sphere trillion intervals density'],
    ['', 'One more prime', 'Of 12,957 groups of four primes, which 1,099 have a fifth?', 'new-maps/index.html', 'strands lattice tags quintuplet fifth quadruplets'],
    ['', 'Prime addresses', 'Reversible coordinates for primes', 'Prime%20Atlas%20-%20Coordinates.html#space/first/shapes/mirror', 'coordinates addresses gaps offsets'],
    ['', 'Four-bit messages', 'Compress data with a four-bit message', 'Prime%20Atlas%20-%20Four%20Bits.html', 'compression shared randomness message bits'],
    ['', 'Six-symbol patterns', 'Primes grouped by the words around them', 'patterns/word-geometry.html', 'word geometry'],
    ['', 'Predicting gaps', 'A prediction beside the observed outcome', 'patterns/predictive-word.html', 'forecast predictive word'],
    ['', 'Reading a local pattern', 'How an adaptive reader picks the next offset', 'patterns/lamp-lab.html', 'lamp lab adaptive'],
    ['', 'Sources and credits', 'Papers, software and data', 'credits.html', 'references bibliography credits author alazar hailemeskel']
  ];
  let box, views = null, missed = false;
  function openSearch() {
    if (!box) {
      const input = make('input', {type: 'search', placeholder: innerWidth < 620 ? 'A word or a number' : 'Search results, views or a number', autocomplete: 'off', spellcheck: false, maxLength: 120}); input.setAttribute('aria-label', 'Search Prime Atlas');
      const label = make('label', {}); label.innerHTML = '<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="10.5" cy="10.5" r="6.8"/><path d="m16 16 5 5"/></svg>'; label.append(input);
      const shut = make('button', {type: 'button', className: 'pa-shut'}, make('kbd', {textContent: 'Esc'}), make('span', {textContent: 'Close'})); shut.setAttribute('aria-label', 'Close search, Esc'); shut.addEventListener('click', () => box.close());
      const list = make('ul', {className: 'pa-hits'}), count = make('p', {className: 'pa-count'}); count.setAttribute('role', 'status');
      box = make('dialog', {className: 'pa-search'}, make('div', {className: 'pa-ask'}, label, shut), list, count); box.setAttribute('aria-label', 'Search'); box.input = input; box.list = list; box.count = count;
      input.addEventListener('input', show);
      box.addEventListener('keydown', e => {
        const links = [...list.querySelectorAll('a,button')], i = links.indexOf(document.activeElement);
        if (e.key === 'Escape') { e.preventDefault(); e.stopPropagation(); box.close(); }
        else if (e.key === 'ArrowDown') { e.preventDefault(); (links[i + 1] ?? links[0])?.focus(); }
        else if (e.key === 'ArrowUp') { e.preventDefault(); i > 0 ? links[i - 1].focus() : input.focus(); }
        else if (e.key === 'Enter' && e.target === input && links[0] && !e.isComposing) { e.preventDefault(); links[0].click(); }
      });
      dismiss(box); box.addEventListener('click', e => { if (e.target.closest('a')) box.close(); });
      document.body.append(box);
    }
    menu(false);
    if (!box.open) unveil(box);
    box.input.value = ''; show(); box.input.focus();
    if (!views) { missed = false; fetch(new URL('views/views.json', base)).then(r => { if (!r.ok) throw Error(r.status); return r.json(); }).then(d => { views = d.views.map(v => ({id: v[0], subject: v[1], title: v[2], text: v[3], key: fold(v[1] + ' ' + v[2] + ' ' + v[3])})); show(); }).catch(() => { missed = true; show(); }); }
  }
  function show() {
    const q = fold(box.input.value), words = q.split(' ').filter(Boolean), hits = [], out = box.list; out.replaceChildren();
    const row = (href, title, sub, extra, image) => {
      const a = make('a', {href: link(href), className: image ? '' : 'plain'}); if (image) { const im = make('img', {src: image, alt: '', loading: 'lazy', width: 74, height: 49}); a.append(im); }
      a.append(make('span', {}, make('b', {textContent: title}), sub), make('small', {textContent: extra})); hits.push(a); out.append(make('li', {}, a));
    };
    const n = Number(q.replace(/,/g, ''));
    if (q && valid(n)) {
      const b = make('button', {type: 'button'}, make('span', {}, make('b', {textContent: `Make ${fmt(n)} your number`}), 'Every result then answers for this number.'), make('small', {textContent: 'Your number'}));
      b.addEventListener('click', () => { setNumber(n); box.close(); }); out.append(make('li', {}, b)); hits.push(b);
    }
    const score = p => { const t = fold(p[0] + ' ' + p[1]), all = t + ' ' + fold(p[2] + ' ' + p[4]); return !words.every(w => all.includes(w)) ? -1 : words.every(w => t.includes(w)) ? 2 : 1; };
    PAGES.map(p => [score(p), p]).filter(([s]) => s > 0).sort((a, b) => b[0] - a[0]).forEach(([, p]) => row(p[3], p[1], p[2], p[0]));
    let more = 0;
    if (words.length && views) { const v = views.filter(v => words.every(w => /^#\d+$/.test(w) ? +w.slice(1) === v.id : v.key.includes(w))); more = v.length; for (const x of v.slice(0, 40)) row(`atlas/index.html#view=${x.id}`, x.title, x.text, x.subject, new URL(`patterns/previews/${x.id}.webp`, base).href); }
    box.count.textContent = more > 40 ? `Showing 40 of ${more} matching views.` : words.length && missed ? 'The views could not be loaded. Close the search and open it again to retry.' : hits.length ? '' : words.length && !views ? 'Loading the views.' : 'Nothing matches. Try a shape, a field or a number.';
    box.count.hidden = !box.count.textContent;
  }

  // ---- The footer says what kind of number this year is. 2027 will be the first prime year since 2017.
  const foot = document.querySelector('.pa-foot p'), least = n => { for (let d = 2; d * d <= n; d++) if (n % d === 0) return d; return n; }, prime = n => least(n) === n;
  if (foot) {
    const y = new Date().getFullYear(), parts = [], line = document.createElement('p'); let next = y + 1, last = y - 1; while (!prime(next)) next++; while (!prime(last)) last--;
    for (let n = y; n > 1;) { const d = least(n); let k = 0; while (n % d === 0) { n /= d; k++; } parts.push(fmt(d) + (k > 1 ? String(k).replace(/\d/g, c => '⁰¹²³⁴⁵⁶⁷⁸⁹'[c]) : '')); }
    line.textContent = prime(y) ? `${y} is prime, the first such year since ${last}.` : `${y} = ${parts.join(' × ')}. ${next === y + 1 ? 'Next year is prime.' : `The next prime year is ${next}.`}`; foot.after(line);
  }
  // ---- A row of tabs that is wider than a phone moves the open tab to its middle, and the one that the Tab key reaches.
  const tabs = document.querySelector('.study :is(#tabs,.bar nav)');
  if (tabs) {
    const centre = t => { if (!t || tabs.scrollWidth <= tabs.clientWidth) return; const a = t.getBoundingClientRect(), b = tabs.getBoundingClientRect(); tabs.scrollLeft += a.left - b.left - (b.width - a.width) / 2; };
    const open = () => centre(tabs.querySelector('[aria-current=page]')); new MutationObserver(open).observe(tabs, {attributes: true, attributeFilter: ['aria-current'], childList: true, subtree: true}); addEventListener('load', open);
    tabs.addEventListener('focusin', e => { if (e.target.matches(':focus-visible')) centre(e.target); });
  }

  // ---- The big word travels between the homepage and a result page, in browsers that can do it.
  const mine = new URL('.', location.href).href, wordFor = url => {
    const here = document.querySelector('[data-pa-word]');
    if (here && here.dataset.paWord === '') return here;                    // a result page has one word
    if (!url) return null; const u = new URL(url);
    for (const w of document.querySelectorAll('[data-pa-word]')) if (plain(new URL(w.dataset.paWord, base)) === plain(u)) return w;
    return null;
  };
  const quiet = t => { for (const k of ['ready', 'finished', 'updateCallbackDone']) t[k]?.catch?.(() => {}); };   // a page may decline
  // Browsers hide the address of the page before, because these pages send no referrer. So the page before leaves a note.
  const seen = w => { const r = w?.getBoundingClientRect(); return r && r.width && r.bottom > 0 && r.top < innerHeight ? w : null; };
  const model = /\/(atlas|views)\//, name = (w, t) => { if (!w) return; w.style.viewTransitionName = 'pa-word'; t.finished.catch(() => {}).then(() => { w.style.viewTransitionName = ''; }); };
  addEventListener('pageswap', e => { try { sessionStorage.setItem('pa-from', location.href); } catch {} if (!e.viewTransition) return; quiet(e.viewTransition); name(seen(wordFor(e.activation?.entry?.url)), e.viewTransition); });
  addEventListener('pagereveal', e => { let was = null; try { was = sessionStorage.getItem('pa-from'); sessionStorage.removeItem('pa-from'); } catch {} if (!e.viewTransition) return; quiet(e.viewTransition); if (was && model.test(was) && model.test(mine)) e.viewTransition.types?.add('same'); name(seen(wordFor(was)), e.viewTransition); });
})();
