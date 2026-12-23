// Prime Atlas · runs before the first paint, so that a page has its final shape at once and nothing moves when the larger files arrive.
// If one of those files does not come, the page goes back to what it is without scripts: the whole menu, still pictures, plain lists.
'use strict';
(() => {
  const root = document.documentElement.classList;
  const plain = () => { if (!window.PA) root.remove('js', 'deep'); };                                                                       // the header's script is missing
  const still = () => { if (!root.contains('world-on')) { root.add('world-off', 'page-off'); root.remove('deep'); } };                      // the page's own script is missing
  root.add('js'); if (location.hash.length > 1) root.add('deep');        // deep: the address leads into the page, so its opening should not flash up
  if (!window.WebGL2RenderingContext) root.add('world-off');
  addEventListener('error', e => { const s = e.target, own = s === window; if (/\/ui\/site\.js$/.test(own ? e.filename : s.src)) plain(); else if (own ? e.error : s.type === 'module') still(); }, true);
  addEventListener('load', plain); setTimeout(plain, 20000);
})();
