// Prime Atlas · a picture of your number with its eight sentences, drawn and saved in the browser.
// Behind the number stands the drum of the first chapter, seen from above: 210 numbers to a turn, the primes in gold, yours in white.
import {CARD, TITLES, itself} from '../world/facts.js';
import {COUNT, fmt, prime} from '../world/math.js';
import {STEP} from '../world/forms.js';

export const W = 1600, H = 2000;
const m = 110, GOLD = '255,191,119';
// The eye is above the drum and looks down its axis. The rim lies at 640 pixels from the middle, the last numbers at 220.
const place = (k, n) => { const r = 684 / (1.069 + 2.04 * k / COUNT), a = STEP * (k - n) - 1.93; return [1290 + r * Math.cos(a), 700 + r * Math.sin(a), r / 640]; };

function light(rgb, core) {
  const c = document.createElement('canvas'), r = 40; c.width = c.height = 2 * r; const g = c.getContext('2d'), f = g.createRadialGradient(r, r, 0, r, r, r);
  for (const [at, alpha] of [[0, 1], [core, 1], [core + .1, .42], [.6, .08], [1, 0]]) f.addColorStop(at, `rgba(${rgb},${alpha})`); g.fillStyle = f; g.fillRect(0, 0, 2 * r, 2 * r); return c;
}
function drum(g, n) {
  const gold = light(GOLD, .2); g.globalCompositeOperation = 'lighter'; g.fillStyle = '#5c7f93';
  for (let k = COUNT - 1; k > 0; k--) {
    const [x, y, s] = place(k, n); if (k === n || y > 1000 || x > W + 20 || y < -20) continue;
    if (prime[k]) { const d = 40 * s; g.globalAlpha = .2 + .8 * s ** 1.6; g.drawImage(gold, x - d / 2, y - d / 2, d, d); } else { const d = 2.6 * s; g.globalAlpha = .5 * s; g.fillRect(x - d / 2, y - d / 2, d, d); }
  }
  g.globalCompositeOperation = 'source-over'; g.globalAlpha = 1;
  for (const [box, ...stops] of [[[0, 560, 0, 880], [0, 0], [1, 1]], [[420, 0, 1130, 0], [0, .92], [1, 0]]]) {      // the words below and the number at the left stand on black
    const f = g.createLinearGradient(...box); for (const [at, alpha] of stops) f.addColorStop(at, `rgba(0,0,0,${alpha})`); g.fillStyle = f; g.fillRect(0, 0, W, H);
  }
}
export function lines(g, text, width) {      // a form such as [3, 2, 11] stays together
  const out = []; let line = '';
  for (const w of text.match(/\[[^\]]*\]\S*|\S+/g)) { const t = line ? line + ' ' + w : w; if (g.measureText(t).width > width && line) { out.push(line); line = w; } else line = t; }
  out.push(line); return out;
}
export async function draw(n) {
  await Promise.allSettled(['200 100px Newsreader', '300 40px Newsreader', '450 26px "DM Sans"', '650 26px "DM Sans"'].map(f => document.fonts.load(f)).concat(document.fonts.load('450 26px "PA Raised Sans"', '⁴')));
  const c = document.createElement('canvas'); c.width = W; c.height = H; const g = c.getContext('2d'); g.fillStyle = '#000'; g.fillRect(0, 0, W, H); drum(g, n);
  // The number. A thin line leads from it to its own light.
  const text = fmt(n), font = s => { g.font = `200 ${s}px Newsreader`; g.letterSpacing = `${-s * .065}px`; return g.measureText(text).width; }, size = Math.min(430, 430 * 890 / font(430)), right = m - 18 + font(size);
  g.textBaseline = 'alphabetic'; g.fillStyle = '#fff'; g.fillText(text, m - 18, 560); g.letterSpacing = '0px';
  const [x, y] = place(n, n), from = [right + 26, 560 - size * .36], far = Math.hypot(x - from[0], y - from[1]), stop = 1 - 34 / far, white = light('255,255,255', .17);
  g.strokeStyle = '#ffffff8c'; g.lineWidth = 1.6; g.beginPath(); g.moveTo(...from); g.lineTo(from[0] + (x - from[0]) * stop, from[1] + (y - from[1]) * stop); g.stroke(); g.drawImage(white, x - 48, y - 48, 96, 96);
  g.font = '300 52px Newsreader'; g.fillStyle = '#c8d0d3'; g.fillText('in eight results', m, 694); g.font = '450 28px "DM Sans", "PA Raised Sans"'; g.fillText(itself(n), m, 750);
  let down = 856; const left = m + 330;                                                       // at most 16 lines for the eight sentences: the last one ends 100 pixels above the name
  for (const [k, f] of Object.entries(CARD)) {
    let points = 36, name;
    do {
      g.font = '300 ' + points + 'px Newsreader';
      name = lines(g, TITLES[k], left - m - 26);
      if (name.length <= 2 && name.every(s => g.measureText(s).width <= left - m - 26)) break;
      points--;
    } while (points >= 22);
    g.fillStyle = '#91e3da';
    name.forEach((s, i) => g.fillText(s, m, down - 3 + i * (points + 2)));
    g.font = '450 28px "DM Sans"'; g.fillStyle = '#eef3f4'; const L = lines(g, f(n), W - m - left); L.forEach((t, i) => g.fillText(t, left, down - 4 + i * 40)); down += L.length * 40 + 50;
  }
  g.font = '650 30px "DM Sans"'; g.fillStyle = '#fff'; g.fillText('Prime Atlas', m, H - 90); g.font = '450 28px "DM Sans"'; g.fillStyle = '#98a4a9'; g.fillText('Research by Alazar Hailemeskel', m + 190, H - 90); g.textAlign = 'right'; g.fillText('allprimes.com', W - m, H - 90);
  return c;
}
export async function save(n) {
  const c = await draw(n), blob = await new Promise(r => c.toBlob(r, 'image/png')), a = document.createElement('a');
  a.href = URL.createObjectURL(blob); a.download = `Prime Atlas ${n}.png`; a.click(); setTimeout(() => URL.revokeObjectURL(a.href), 4000);
}
