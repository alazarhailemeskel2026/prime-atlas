'use strict';
// The online paper: the section you are in, a section menu for small screens, and a preview of what a citation or an equation number points to.
(() => {
  const sheet = document.getElementById('paper');
  const sections = [...sheet.querySelectorAll(':scope > section')];
  const links = [...document.querySelectorAll('.contents nav a')];

  // ---- Section menu
  const choose = document.querySelector('.page-chooser select');
  choose.addEventListener('change', () => { location.hash = choose.value; });

  // ---- The section you are in
  let current = -1, asked = false;
  function sync() {
    asked = false;
    let at = 0;
    sections.forEach((s, i) => { if (s.getBoundingClientRect().top <= innerHeight * .34) at = i; });
    if (at === current) return;
    current = at;
    choose.selectedIndex = at;
    links.forEach((a, i) => i === at ? a.setAttribute('aria-current', 'location') : a.removeAttribute('aria-current'));
  }
  const ask = () => { if (!asked) { asked = true; requestAnimationFrame(sync); } };
  addEventListener('scroll', ask, {passive: true});
  addEventListener('resize', ask);
  addEventListener('load', ask);
  sync();

  // ---- The preview
  const card = document.createElement('div');
  card.className = 'peek'; card.id = 'peek'; card.hidden = true;
  sheet.append(card);
  let from = null, lit = null, timer = 0;
  const pointer = e => { const a = e.target.closest?.('a[href^="#eq-"], a[href^="#ref-"]'); return a && !card.contains(a) ? a : null; };
  function hide() {
    clearTimeout(timer);
    from?.removeAttribute('aria-describedby'); lit?.classList.remove('lit');
    from = lit = null; card.hidden = true;
  }
  function show(a, touch) {
    if (from === a) { clearTimeout(timer); return; }
    hide();
    const goal = document.getElementById(a.hash.slice(1)); if (!goal) return;
    from = a;
    const r = goal.getBoundingClientRect(), top = document.querySelector('.pa-bar')?.offsetHeight ?? 0;
    if (r.top >= top && r.bottom <= innerHeight) { lit = goal; goal.classList.add('lit'); return; }   // it is on the screen already
    const copy = goal.cloneNode(true);
    for (const e of [copy, ...copy.querySelectorAll('[id]')]) e.removeAttribute('id');
    card.replaceChildren(copy);
    if (touch) { const go = document.createElement('a'); go.className = 'go'; go.href = a.hash; go.textContent = a.hash.startsWith('#eq') ? 'Go to the formula' : 'Go to the reference'; go.addEventListener('click', hide); card.append(go); }
    card.hidden = false;
    const line = a.getClientRects()[0], page = sheet.getBoundingClientRect(), w = card.offsetWidth, h = card.offsetHeight;
    const above = line.bottom + h + 16 > innerHeight && line.top - h - 12 > top;
    card.style.left = Math.max(12, Math.min(page.width - w - 12, line.left - page.left - 28)) + 'px';
    card.style.top = (above ? line.top - page.top - h - 10 : line.bottom - page.top + 10) + 'px';
    a.setAttribute('aria-describedby', 'peek');
  }
  const later = () => { clearTimeout(timer); timer = setTimeout(hide, 260); };
  sheet.addEventListener('pointerover', e => {
    if (e.pointerType !== 'mouse') return;
    const a = pointer(e);
    if (a) { clearTimeout(timer); timer = setTimeout(() => show(a), from ? 0 : 110); } else if (card.contains(e.target)) clearTimeout(timer);
  });
  sheet.addEventListener('pointerout', e => { if (e.pointerType === 'mouse' && (pointer(e) || card.contains(e.target))) later(); });
  sheet.addEventListener('focusin', e => { const a = pointer(e); if (a?.matches(':focus-visible')) show(a); });
  sheet.addEventListener('focusout', e => { if (pointer(e)) later(); });
  // On a touch screen the first tap opens the preview, the second one follows the link.
  sheet.addEventListener('click', e => { const a = pointer(e); if (a && e.pointerType === 'touch' && from !== a) { show(a, true); if (!card.hidden) e.preventDefault(); } else if (a) hide(); });
  document.addEventListener('pointerdown', e => { if (e.pointerType === 'touch' && from && !card.contains(e.target) && !from.contains(e.target)) hide(); });
  document.addEventListener('keydown', e => { if (e.key === 'Escape') hide(); });
})();