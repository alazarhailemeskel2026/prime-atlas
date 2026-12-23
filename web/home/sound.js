// Prime Atlas · the harp you can hear. Pitch follows length as on a real string: 3,520 Hz divided by the number of points.
// Nothing sounds until the visitor turns it on.
export class Strings {
  constructor() {
    this.ctx = new (window.AudioContext || window.webkitAudioContext)(); this.notes = new Map(); this.last = 0;
    const out = this.out = this.ctx.createGain(), soft = this.ctx.createBiquadFilter(), hold = this.ctx.createDynamicsCompressor();
    soft.type = 'lowpass'; soft.frequency.value = 5200; out.gain.value = .42; out.connect(soft).connect(hold).connect(this.ctx.destination);
  }
  // A plucked string: a burst of noise that is averaged each time it runs around the loop.
  note(points) {
    if (this.notes.has(points)) return this.notes.get(points);
    const rate = this.ctx.sampleRate, n = Math.round(rate / (3520 / points)), len = Math.round(rate * 1.5), buf = this.ctx.createBuffer(1, len, rate), d = buf.getChannelData(0), loop = new Float32Array(n); let seed = 7919 * points;
    for (let i = 0; i < n; i++) { seed = (seed * 16807) % 2147483647; loop[i] = seed / 1073741823.5 - 1; }
    for (let pass = 0; pass < 2; pass++) for (let i = 0; i < n; i++) loop[i] = (loop[i] + loop[(i + 1) % n]) / 2;
    for (let i = 0; i < len; i++) { const a = i % n, b = (a + 1) % n; d[i] = loop[a] * (1 - i / len); loop[a] = (loop[a] + loop[b]) * .4985; }
    this.notes.set(points, buf); return buf;
  }
  pluck(points, loud = 1) {
    if (!points || this.ctx.state === 'suspended') return; const t = this.ctx.currentTime; if (t - this.last < .035) return; this.last = t;
    const s = this.ctx.createBufferSource(), g = this.ctx.createGain(); s.buffer = this.note(points); g.gain.value = .5 * loud; s.connect(g).connect(this.out); s.start();
  }
  on() { return this.ctx.resume(); }
  off() { return this.ctx.suspend(); }
}
