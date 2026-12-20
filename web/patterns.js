'use strict';
(() => {
  // Shared by the lightweight homepage and the full 3D atlas.
function patternSearch(rows) {
  const fold = value => value.toLowerCase().normalize('NFKD')
    .replace(/[\u0300-\u036f'’^]/g, '')
    .replace(/(\d)[,\s](?=\d{3}\b)/g, '$1')
    .replace(/\s*[−–-]\s*/g, '-')
    .replace(/\s*\+\s*/g, '+')
    .replace(/\s+/g, ' ').trim();
  const index = new Map(rows.map(([id, ...rest]) => [id, fold(rest.join(' '))]));
  return (subject, term) => {
    const words = fold(term).split(' ').filter(Boolean);
    return rows.filter(([id, topic]) =>
      (subject === 'All' || topic === subject) &&
      words.every(w => /^#\d+$/.test(w) ? +w.slice(1) === id : index.get(id).includes(w))
    );
  };
}
function patternParams(topic, term, at) {
  const args = new URLSearchParams();
  if (topic !== 'All') args.set('topic', topic);
  if (term) args.set('q', term);
  if (Number.isInteger(at)) args.set('at', at);
  return args.toString();
}

  const byID = id => document.getElementById('patterns-' + id);
  const list = byID('list'), query = byID('query'), subject = byID('subject');
  const chips = [...document.querySelectorAll('.pattern-topics [data-topic]')];
  const cards = new Map([...list.children].map(a => [+a.dataset.view, a]));
  const rows = [...cards].map(([id, a]) => [id, ...[...a.lastElementChild.children].map(el => el.textContent)]);
  const find = patternSearch(rows);
  const fullHint = query.placeholder;
  const narrow = matchMedia('(max-width: 389px)');
  const resizeHint = () => { query.placeholder = narrow.matches ? 'Search prime patterns' : fullHint; };
  resizeHint();
  narrow.addEventListener('change', resizeHint);
  const anchor = '#prime-patterns';
  let matches = rows;
  let firstRender = true;
  const state = () => patternParams(subject.value, query.value);
  function link(mode, id, args = state()) {
    return 'atlas/index.html#' + mode + '=' + id + '&from=patterns' + (args ? '&' + args : '');
  }

  function remember(at) {
    const args = patternParams(subject.value, query.value, at);
    const hash = anchor + (args ? '?' + args : '');
    if (location.hash === hash) return;
    // Some file viewers restrict history edits. The card links carry the state too.
    try { history.replaceState(history.state, '', hash); } catch {}
  }

  function show(save = true) {
    matches = find(subject.value, query.value);
    const n = matches.length;
    const args = state();
    if (!firstRender || args) {
      const visible = new Set(matches.map(r => r[0]));
      for (const [id, a] of cards) {
        a.hidden = !visible.has(id);
        if (!a.hidden) a.href = link('view', id, args);
        a.removeAttribute('aria-current');
      }
    }
    firstRender = false;
    list.scrollTop = 0;
    for (const b of chips) b.setAttribute('aria-pressed', String(b.dataset.topic === subject.value));
    byID('count').textContent = n + (n === 1 ? ' view' : ' views');
    byID('empty').hidden = n > 0;
    list.hidden = n === 0;
    byID('play').disabled = byID('random').disabled = n === 0;
    if (save) remember();
  }

  function restore() {
    const h = location.hash;
    if (!firstRender && h !== anchor && !h.startsWith(anchor + '?')) return;
    const args = new URLSearchParams(h.startsWith(anchor + '?') ? h.slice(anchor.length + 1) : '');
    subject.value = args.get('topic') || 'All';
    if (!subject.value) subject.value = 'All';
    query.value = (args.get('q') || '').slice(0, query.maxLength);
    show(false);
    if (h.startsWith(anchor + '?')) {
      const selected = args.has('at') && cards.get(Number(args.get('at')));
      const align = () => {
        if (location.hash !== h) return;
        document.getElementById('prime-patterns').scrollIntoView({block:'start', behavior:'instant'});
        if (selected && !selected.hidden) {
          selected.setAttribute('aria-current', 'true');
          list.scrollTop = selected.offsetTop - Math.max(0, (list.clientHeight - selected.offsetHeight) / 2);
        }
      };
      requestAnimationFrame(align);
      if (document.fonts) document.fonts.ready.then(align);
    }
  }

  for (const button of chips) {
    button.addEventListener('click', () => {
      subject.value = button.dataset.topic;
      show();
    });
  }
  subject.addEventListener('change', () => show());
  query.addEventListener('input', () => show());
  query.addEventListener('keydown', event => {
    if (event.isComposing) return;
    if (event.key === 'Enter' && matches.length) {
      event.preventDefault();
      cards.get(matches[0][0]).click();
    }
  });
  byID('reset').addEventListener('click', () => {
    query.value = '';
    subject.value = 'All';
    show();
    query.focus({preventScroll:true});
  });
  list.addEventListener('click', event => {
    const card = event.target.closest('a[data-view]');
    if (card && !event.ctrlKey && !event.metaKey && !event.shiftKey) remember(+card.dataset.view);
  });
  document.querySelector('.pa-browse').addEventListener('click', () => {
    if (location.hash === anchor) list.scrollTop = 0;
  });
  byID('play').addEventListener('click', () => {
    if (matches.length) location.href = link('play', matches[0][0]);
  });
  byID('random').addEventListener('click', () => {
    if (matches.length) location.href = link('view', matches[Math.floor(Math.random() * matches.length)][0]);
  });
  window.addEventListener('hashchange', restore);
  restore();
})();
