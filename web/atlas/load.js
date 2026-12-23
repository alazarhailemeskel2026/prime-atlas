// Prime Atlas · how the atlas gets its program and its data.
// The start needs the program and data/core.json. The larger tables are separate files. A view waits only for the
// tables it uses, listed in data/views.json. If the program ever asks for a table that is not here yet, it is
// fetched on the spot, so a missing entry in that list can make a view slower, but never wrong.
(() => {
  'use strict';
  const here = new URL('.', document.currentScript.src).href, parts = {}, coming = {}, meters = new Map();
  const wait = ms => new Promise(r => setTimeout(r, ms));

  // ---- Files, with progress. Three more attempts follow a failure, each after a longer pause.
  const tell = () => { let got = 0, all = 0; for (const m of meters.values()) { got += Math.min(m.got, m.all); all += m.all; } ATLAS.onprogress?.(all ? got / all : 0); };
  async function fetchText(file, size = 0) {
    const m = {got: 0, all: size}; if (size) meters.set(file, m);
    for (let turn = 0; ; turn++) {
      try {
        const r = await fetch(here + file); if (!r.ok) throw Error(`${file}: ${r.status}`);
        if (!r.body) return await r.text();
        const reader = r.body.getReader(), decoder = new TextDecoder(); let text = ''; m.got = 0;
        for (;;) { const {done, value} = await reader.read(); if (done) break; text += decoder.decode(value, {stream: true}); m.got += value.length; tell(); }
        m.got = m.all; tell(); return text + decoder.decode();
      } catch (e) { if (turn > 2) { meters.delete(file); throw e; } await wait(500 * 3 ** turn); }
    }
  }
  const script = (file, size, ready) => new Promise((yes, no) => {
    const m = {got: 0, all: size}; meters.set(file, m); let turn = 0;
    const add = () => { const s = document.createElement('script'); s.src = here + file; s.async = true; s.onload = () => { m.got = m.all; tell(); ready() ? yes(ready()) : no(Error(file)); }; s.onerror = () => { s.remove(); if (turn++ > 2) no(Error(file)); else setTimeout(add, 500 * 3 ** turn); }; document.head.append(s); };
    add();
  });

  // ---- Tables
  const need = name => coming[name] ??= fetchText(`data/${name}.json`, ATLAS.sizes[name]).then(t => { parts[name] ??= JSON.parse(t); return parts[name]; }).catch(e => { delete coming[name]; throw e; });
  function now(name) {
    if (parts[name]) return parts[name];
    const x = new XMLHttpRequest(); x.open('GET', `${here}data/${name}.json`, false); x.send(); if (x.status !== 200 && x.status !== 0) throw Error(`${name}: ${x.status}`);
    ATLAS.late.push(name); return parts[name] = JSON.parse(x.responseText);
  }
  // Every table takes its old place in the data. The program reads it there as before.
  function place(census, where) {
    for (const path in where) {
      const way = path.split('.'), last = way.pop(), name = where[path]; let node = census; for (const k of way) node = node[k];
      Object.defineProperty(node, last, {enumerable: true, configurable: true, get: () => now(name)[path]});
    }
  }

  let turn = 0;
  const ATLAS = window.ATLAS = {
    picture: id => `../patterns/previews/${id}.webp`, cover: j => `covers/${j}.webp`, late: [], sizes: {}, need,
    // A list that is read only when it is used
    later: get => new Proxy([], {get: (_, k) => { const list = get(), v = list[k]; return typeof v === 'function' ? v.bind(list) : v; }, has: (_, k) => k in get()}),
    missing: id => (ATLAS.needs?.[id] ?? []).filter(p => !parts[p]),
    // Runs at once if everything the view needs is here, otherwise as soon as it is. Only the last request counts.
    ready(id, run) {
      const mine = ++turn, missing = ATLAS.missing(id); if (!missing.length) { run(); return; }
      meters.clear(); ATLAS.onwait?.(true, id);
      Promise.all(missing.map(need)).then(() => { if (mine !== turn) return; ATLAS.onwait?.(false); run(); }, e => { if (mine === turn) ATLAS.onfail?.(e, () => ATLAS.ready(id, run)); });
    }
  };

  // Once the controls are open, the other tables follow one by one in the background, small ones first.
  let filling = false;
  ATLAS.fill = async () => {
    if (filling || navigator.connection?.saveData) return; filling = true; await wait(2500);
    for (const name of Object.keys(ATLAS.sizes).sort((a, b) => ATLAS.sizes[a] - ATLAS.sizes[b])) { if (!parts[name]) await need(name).catch(() => {}); await wait(250); }
  };

  // Titles first: they are small, and they say what else is needed.
  ATLAS.index = fetchText('data/views.json').then(t => { const d = JSON.parse(t); Object.assign(ATLAS, {needs: d.needs, sizes: d.parts, views: new Map(d.views.map(v => [v[0], v])), order: d.order}); return d; });

  ATLAS.load = async first => {
    const d = await ATLAS.index, tables = first == null ? [] : ATLAS.missing(first).map(need);
    const [core, start, text] = await Promise.all([fetchText('data/core.json', d.files.core).then(JSON.parse), script('atlas.js', d.files.program, () => window.startPrimeAtlas), script('programs.js', 1, () => window.PrimeAtlasText), ...tables]);
    core.gallery = d.views; place(core, d.where); ATLAS.census = core; ATLAS.text = text; meters.clear(); start(ATLAS);
  };
})();
