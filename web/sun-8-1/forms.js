'use strict';
(() => {
  const get = id => document.getElementById(id);
  const buttons = [...document.querySelectorAll('button[data-select]')];
  const curves = [...document.querySelectorAll('[data-curve]')];
  const forms = [[1,0,32],[3,-2,11],[3,2,11],[4,4,9]];
  const signed = value => String(value).replace('-', '−');

  function show(id) {
    const all = id === 'all';
    for (const btn of buttons) btn.setAttribute('aria-pressed', String(btn.dataset.select === id));
    for (const curve of curves) {
      const active = curve.dataset.curve === id;
      curve.classList.toggle('muted', !all && !active);
      curve.classList.toggle('chosen', active);
    }
    if (all) {
      get('disc').textContent = 'B² − 4ac = −128';
      get('current').textContent = 'All four forms';
      get('solutions').textContent = '8 lattice points';
      return;
    }
    const [a,b,c] = forms[Number(id)];
    const pairs = [];
    for (let y=2; y >= -2; y--) {
      for (let x=-5; x<=5; x++) {
        if (a*x*x + b*x*y + c*y*y === 32) pairs.push('(' + signed(x) + ', ' + signed(y) + ')');
      }
    }
    get('solutions').textContent = pairs.join(' and ');
    const mid = b < 0 ? '(' + signed(b) + ')' : String(b);
    get('disc').textContent = mid + '² − 4 · ' + a + ' · ' + c + ' = ' + signed(b*b-4*a*c);
    get('current').textContent = '[' + [a,b,c].map(signed).join(', ') + ']';
  }
  buttons.forEach(btn => btn.addEventListener('click', () => show(btn.dataset.select)));

  const slider = get('step');
  function pairAt(step) {
    let m = 6n, n = 4n;
    for (let j = 0; j < step; j++) [m, n] = [17n*m + 24n*n, 12n*m + 17n*n];
    return [m,n];
  }
  function refresh() {
    const i = slider.valueAsNumber;
    const [m,n] = pairAt(i);
    get('m').textContent = String(m);
    get('n').textContent = String(n);
    get('stepno').textContent = i;
    get('previous').disabled = i <= Number(slider.min);
    get('next').disabled = i >= Number(slider.max);
    const d = 2n;
    const delta = n%8n === 4n && d%4n === 2n ? 4n : null;
    if (delta === null || m%16n !== 6n || m*m-d*n*n !== 4n || m < 6n) {
      get('tests').textContent = 'This pair failed the required checks.';
      return;
    }
    const D = -4n * delta * delta * d;
    get('tests').textContent = 'm² − 2n² = ' + (m*m-d*n*n) + '   ·   δ = ' + delta + '   ·   D = ' + signed(D);
  }
  slider.addEventListener('input',refresh);
  get('previous').addEventListener('click',()=>{ slider.stepDown(); refresh(); });
  get('next').addEventListener('click',()=>{ slider.stepUp(); refresh(); });
  refresh();
  document.body.classList.add('ready');
})();
