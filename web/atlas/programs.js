// Prime Atlas · the worker that finds primes, and the two shaders that draw them. They are used as text.
window.PrimeAtlasText={
worker:`// Inclusive, segmented prime stream. The callback owns each exact-sized array.
// Array elements are uint32 throughout the 32-bit domain, then float64 (exact
// integers through Number.MAX_SAFE_INTEGER). Storage is bounded by the base
// primes and fixed-size tiles, not the length of the requested interval.
function sieveRange(lo, hi, onChunk) {
  if (!Number.isSafeInteger(lo) || !Number.isSafeInteger(hi) ||
      lo < 0 || hi < lo)
    throw new RangeError("Expected integers with 0 <= lo <= hi <= 9007199254740991");
  if (typeof onChunk !== "function") throw new TypeError("A chunk callback is required");
  if (hi < 2) return 0;

  // A byte represents the eight possible prime residues above 5 in 30 integers.
  const residues = [1, 7, 11, 13, 17, 19, 23, 29];
  const initial = [2, 3, 5, 7, 11, 13, 17];
  const bit = new Uint8Array(30);
  const clear = new Uint8Array(30).fill(255);
  const delta = new Uint8Array(32);
  for (let i = 0; i < 8; i++) {
    bit[residues[i]] = i;
    clear[residues[i]] ^= 1 << i;
    for (let k = 0; k < 4; k++) delta[8*k + i] = 30*k + residues[i];
  }

  // Pre-cross the next four small primes. Their pattern repeats exactly.
  const period = 7 * 11 * 13 * 17;
  const limit = Math.min(period, Math.floor(hi / 30) + 1);
  const seed = new Uint8Array(limit).fill(255);
  for (let i = 3; i < initial.length; i++) {
    const p = initial[i];
    for (const r of residues) {
      const mask = clear[p*r % 30];
      for (let j = Math.floor(p*r / 30); j < limit; j += p) seed[j] &= mask;
    }
  }

  function strikeRegular(primes, flags, offsets, small, n) {
    for (let i = 0; i < small; i++) {
      const p = primes[i];
      for (let k = 0; k < 8; k++) {
        const id = i*8 + k;
        const mask = ~(1 << k);
        let j = offsets[id];
        for (; j < n; j += p) flags[j] &= mask;
        offsets[id] = j - n;
      }
    }
  }

  // m*p is p^2 or the multiple at or just before base. Both fit safely.
  // The next strike can lie above 2^53-1, so only form its local offset.
  function firstOdd(base, p) {
    const m = Math.max(p, Math.floor(base / p));
    const gap = m*p - base;
    // A positive gap is p^2 - base. Otherwise advance one multiplier
    // if m is even, two if odd. Base is even, so gap has m's parity.
    return gap > 0 ? gap : gap + (1 + (gap & 1))*p;
  }

  // A short distant window can consume the large base primes directly
  // without retaining millions of primes and offsets for a future tile.
  function strikeOnce(primes, flags, base, n) {
    const span = n * 30;
    for (let i = 0; i < primes.length; i++) {
      const p = primes[i];
      for (let j = firstOdd(base, p); j < span; j += 2*p)
        flags[(j/30)|0] &= clear[j % 30];
    }
  }

  function strikeSparse(primes, flags, far, split, active, n) {
    const span = n * 30;
    for (let i = split; i < active; i++) {
      const step = 2 * primes[i];
      let j = far[i - split];
      for (; j < span; j += step) flags[(j/30)|0] &= clear[j % 30];
      far[i - split] = j - span;
    }
  }

  // Scan set bits in ascending order, independently of platform endianness.
  function decode(begin, end, base, flags, output, written) {
    for (let u = begin; u < end; u += 4) {
      const start = base + u * 30;
      let word = flags[u] | flags[u+1] << 8 | flags[u+2] << 16 | flags[u+3] << 24;
      while (word) {
        output[written++] = start + delta[31 - Math.clz32(word & -word)];
        word &= word - 1;
      }
    }
    return written;
  }

  function stream(a, b, emit) {
    const type = b <= 0xffffffff ? Uint32Array : Float64Array;
    // At high squares sqrt(p*p-1) can round to p. Correct using only
    // quotients. For integers 0 <= x < 2^53, y >= 1, floor(x/y) is exact:
    // division's rounding error is at most (x/y)*2^-53 < 1/y, the minimum
    // nonzero distance to an integer. An integral quotient is exact already.
    let root = Math.floor(Math.sqrt(b));
    while (root > Math.floor(b / root)) root--;
    while (root + 1 <= Math.floor(b / (root + 1))) root++;
    const first = Math.floor(a / 30);
    const stop = Math.floor(b / 30) + 1;
    // Amortize sparse-prime scanning over larger distant segments. Decode in
    // 64 KiB strips to keep the output scratch space below 4.1 MiB.
    const strip = 65536;
    const distant = b > 100000000000000;
    const stripsPerTile = b <= 0xffffffff ? 1 : distant ? 64 : 8;
    const capacity = Math.min(stop - first, stripsPerTile*strip);
    const direct = distant && stop - first <= 8*strip;
    const retained = direct ? 32767 : root;
    const parts = [];
    const size = retained < 19 ? 0 : stream(19, retained, chunk => parts.push(chunk));
    const primes = new Uint32Array(size);
    let index = 0;
    for (const chunk of parts) { primes.set(chunk, index); index += chunk.length; }
    parts.length = 0;

    const flags = new Uint8Array(capacity + 3);
    const output = new type(8*Math.min(capacity, strip) + initial.length);
    let count = 0, written = 0;
    for (const p of initial) if (p >= a && p <= b) output[written++] = p;

    // Carry the next strike across segments. Small primes have eight regular
    // progressions, each with a fixed bit and stride p. Large ones need just
    // one offset and cross odd multiples to bound memory in distant windows.
    let split = 0;
    while (split < size && primes[split] < 32768) split++;
    const offsets = new Uint32Array(split * 8);
    const far = new Uint32Array(size - split);
    let active = 0;
    for (let block = first; block < stop; block += capacity) {
      const n = Math.min(stop - block, capacity);
      const base = block * 30;
      const last = block + n === stop ? b : base + 30*n - 1;
      const shift = block % period;
      let filled = Math.min(n, limit - shift);
      flags.set(seed.subarray(shift, shift + filled));
      while (filled < n) {
        const len = Math.min(n - filled, limit);
        flags.set(seed.subarray(0, len), filled);
        filled += len;
      }
      flags.fill(0, n, n + 3);
      while (active < size) {
        const p = primes[active];
        if (p * p > last) break;
        if (active < split) {
          const m = Math.max(p, Math.floor(base / p));
          const gap = m*p - base;
          const phase = m % 30;
          for (let k = 0; k < 8; k++) {
            const r = residues[k];
            let distance = gap + ((r + 30 - phase) % 30)*p;
            if (distance < 0) distance += 30*p;
            offsets[active*8 + bit[p*r % 30]] = Math.floor(distance / 30);
          }
        } else {
          far[active - split] = firstOdd(base, p);
        }
        active++;
      }
      strikeRegular(primes, flags, offsets, Math.min(active, split), n);
      if (direct) stream(32768, root, chunk => strikeOnce(chunk, flags, base, n));
      else strikeSparse(primes, flags, far, split, active, n);

      // Clip before casting, including the last partial byte at UINT32_MAX.
      if (block === first) {
        const left = Math.max(a, 19) - base;
        let k = 0;
        while (k < 8 && residues[k] < left) k++;
        flags[0] &= 255 << k;
      }
      if (block + n === stop) {
        const right = b % 30;
        let k = 0;
        while (k < 8 && residues[k] <= right) k++;
        flags[n - 1] &= (1 << k) - 1;
      }
      for (let u = 0; u < n; u += strip) {
        written = decode(u, Math.min(u + strip, n), base, flags, output, written);
        if (written) {
          emit(output.slice(0, written));
          count += written;
          written = 0;
        }
      }
    }
    return count;
  }
  return stream(lo, hi, onChunk);
}
function atlasPreviewWord(z){
  let x=(z^Math.imul(Math.floor(z/4294967296),0x9e3779b1)^0x95ca341d)>>>0;
  x=Math.imul(x^(x>>>16),0x7feb352d);
  x=Math.imul(x^(x>>>15),0x846ca68b);
  return (x^(x>>>16))>>>0;
}
// Prime Atlas compressed range backend. Concatenate in both main and worker
// scripts. Only stream() requires sieveRange. All point indices are 1-based.
const AtlasBillion = (() => {
  'use strict';
  const cap = 1048576, stride = 1024, shift = 9, page = 1 << shift;
  const residue = new Uint8Array([1,7,11,13,17,19,23,29]);
  const local = Array.from({length:30},(_,origin)=>Int8Array.from(residue,r=>r-origin));
  const digit = new Int8Array(30).fill(-9);
  for (let k=0;k<8;k++) digit[residue[k]]=k;
  // For primes 2,3,5, use the three vacant ordinals immediately before 7.
  digit[2]=-2; digit[3]=-1; digit[5]=0;

  function buffers(c) {
    return [c.words.buffer,c.tails.buffer,c.spill.buffer,c.index.buffer,c.preview.buffer];
  }
  function bytes(c) {
    return buffers(c).reduce((s,a)=>s+a.byteLength,0);
  }

  // Raw layout [prior, p1, ..., pn, after], entries relative to base, zero
  // sentinel at range ends. Every nonzero entry must stand for a prime.
  function pack(a,base,first=0) {
    const n=a.length-2;
    if (!(a instanceof Uint32Array) || n<1 || n>cap || !Number.isSafeInteger(base) ||
        base<0 || !Number.isSafeInteger(first) || first<0)
      throw new RangeError('Invalid prime block');
    const origin=base%30, low=base+a[1], high=base+a[n];
    const groups=(n+7)>>>3;
    const words=new Uint32Array(groups), tails=new Uint8Array(groups);
    const index=new Int32Array(2*Math.ceil(n/page));
    let spill=new Uint32Array(Math.max(8,n>>>8)), used=0;
    let cursor=0, packed=0, tail=0;
    // Store jump distances on the mod-30 wheel. A 5-bit symbol represents
    // 1..31 wheel positions. Zero escapes to a full 32-bit jump.
    for(let i=0;i<n;i++) {
      const u=origin+a[i+1], q=(u/30)|0, d=digit[u-q*30];
      const w=(q<<3)+d;
      if (!(i&(page-1))) {
        if(!i) cursor=w-1;
        const k=(i>>>shift)*2;
        index[k]=cursor; index[k+1]=used;
      }
      let code=w-cursor;
      cursor=w;
      if (((code-1)>>>0)>=31) {
        if(code<=0)throw new RangeError('Non-increasing wheel coordinates');
        if (used===spill.length) {
          const more=new Uint32Array(Math.min(n,2*used));
          more.set(spill); spill=more;
        }
        spill[used++]=code; code=0;
      }
      const bit=(i&7)*5;
      if (bit<30) packed|=code<<bit;
      else if (bit===30) {packed|=code<<30; tail=code>>>2;}
      else {
        const k=i>>>3;
        words[k]=packed; tails[k]=tail|(code<<3);
        packed=0; tail=0;
      }
    }
    if (n&7) {words[groups-1]=packed; tails[groups-1]=tail;}
    // Jitter within each disjoint stratum so the motion preview does not
    // preferentially sample a fixed prime-index residue. Preserve both gaps.
    const preview=new Uint32Array(3*Math.ceil(n/stride));
    for(let k=0,start=1;start<=n;start+=stride,k+=3) {
      const seed=atlasPreviewWord(first+start-1);
      const i=start+Math.floor(seed*Math.min(stride,n-start+1)/4294967296);
      preview[k]=a[i-1]; preview[k+1]=a[i]; preview[k+2]=a[i+1];
    }
    return {base,first,n,low,high,previewVersion:2,prior:a[0],after:a[n+1],words,tails,
      spill:used===spill.length?spill:spill.slice(0,used),index,preview};
  }

  // Reuse a single cap+2 staging buffer for arbitrarily many uploads. Unroll
  // the common path so all eight codes share one 32-bit and one 8-bit load.
  function decode(c,scratch) {
    const {base,n,words,tails,spill,index}=c;
    const a=scratch||new Uint32Array(n+2);
    if(!(a instanceof Uint32Array)||a.length<n+2) throw new RangeError('Short decode buffer');
    const r=local[base%30];
    let w=index[0],s=0,j=1;
    a[0]=c.prior;
    const groups=n>>>3;
    for(let k=0;k<groups;k++) {
      const x=words[k],y=tails[k];
      w+=(x&31)||spill[s++];             a[j++]=(w>>3)*30+r[w&7];
      w+=((x>>>5)&31)||spill[s++];       a[j++]=(w>>3)*30+r[w&7];
      w+=((x>>>10)&31)||spill[s++];      a[j++]=(w>>3)*30+r[w&7];
      w+=((x>>>15)&31)||spill[s++];      a[j++]=(w>>3)*30+r[w&7];
      w+=((x>>>20)&31)||spill[s++];      a[j++]=(w>>3)*30+r[w&7];
      w+=((x>>>25)&31)||spill[s++];      a[j++]=(w>>3)*30+r[w&7];
      w+=((x>>>30)|((y&7)<<2))||spill[s++]; a[j++]=(w>>3)*30+r[w&7];
      w+=(y>>>3)||spill[s++];            a[j++]=(w>>3)*30+r[w&7];
    }
    for(;j<=n;j++) {
      w+=symbol(c,j-1)||spill[s++];
      a[j]=(w>>3)*30+r[w&7];
    }
    if(c.low<=5) {
      let initial=index[0],e=0;
      for(let i=1;i<=Math.min(3,n);i++){
        initial+=symbol(c,i-1)||spill[e++];
        if(initial>0)break;
        a[i]=value(0,initial)-base;
      }
    }
    a[n+1]=c.after;
    return a.length===n+2?a:a.subarray(0,n+2);
  }

  // At most 512 small ordinals between jumps. The index contains the wheel
  // position immediately preceding each page and its corresponding escape ID.
  function symbol(c,i) {
    const k=i>>>3, bit=(i&7)*5;
    return bit<30 ? (c.words[k]>>>bit)&31 :
      bit===30 ? (c.words[k]>>>30)|((c.tails[k]&7)<<2) : c.tails[k]>>>3;
  }
  function value(anchor,w) {
    return (anchor>0||w>0) ? anchor+(w>>3)*30+residue[w&7] : w===0?5:w===-1?3:2;
  }
  function pointAt(c,i) {
    if(!Number.isInteger(i)||i<1||i>c.n)return null;
    const block=(i-1)>>>shift, anchor=c.base-c.base%30;
    let w=c.index[2*block],s=c.index[2*block+1];
    for(let j=block*page;j<i-1;j++) w+=symbol(c,j)||c.spill[s++];
    const prev=i===1?(c.prior?c.base+c.prior:0):value(anchor,w);
    w+=symbol(c,i-1)||c.spill[s++];
    const p=value(anchor,w);
    const next=i===c.n?(c.after?c.base+c.after:0):value(anchor,w+(symbol(c,i)||c.spill[s]));
    return {p,idx:c.first+i,g:next?next-p:0,prev:prev?p-prev:0};
  }
  function rank(chunks,idx) {
    if(!chunks.length||!Number.isInteger(idx)||idx<1)return null;
    let lo=0,hi=chunks.length-1;
    while(lo<hi) {
      const m=(lo+hi)>>>1,c=chunks[m];
      if(c.first+c.n<idx)lo=m+1;else hi=m;
    }
    return pointAt(chunks[lo],idx-chunks[lo].first);
  }
  function find(chunks,p,near=false) {
    if(!chunks.length || !Number.isFinite(p))return null;
    let lo=0,hi=chunks.length-1;
    while(lo<hi) {
      const m=(lo+hi)>>>1;
      if(chunks[m].high<p)lo=m+1;else hi=m;
    }
    const c=chunks[lo],anchor=c.base-c.base%30;
    if(p>c.high)return near?pointAt(c,c.n):null;
    lo=0; hi=(c.index.length>>>1)-1;
    while(lo<hi) {
      const m=(lo+hi+1)>>>1;
      if(value(anchor,c.index[2*m])<p) lo=m; else hi=m-1;
    }
    let w=c.index[2*lo],s=c.index[2*lo+1];
    for(let i=lo*page;i<c.n;i++) {
      w+=symbol(c,i)||c.spill[s++];
      const v=value(anchor,w);
      if(v<p)continue;
      if(v!==p&&!near)return null;
      const q=pointAt(c,i+1);
      if(v!==p && q.prev && p-(q.p-q.prev)<q.p-p) return rank(chunks,q.idx-1);
      return q;
    }
    return null;
  }

  // Keep the same statistics, including the neighboring gaps at block edges,
  // as the ordinary stream worker. Track the square boundaries incrementally.
  function statistics() {
    const hist=new Uint32Array(8192), stripCounts=new Uint32Array(902*64), rareStrip=new Map();
    let n=0,first=0,last=0,twins=0,largest=0,start=0;
    function tally(i,g,prev) {
      const t=i*64;
      stripCounts[t]++;
      if(g===2||prev===2)stripCounts[t+1]++;
      if(g>=30)stripCounts[t+2]++;
      if(g&&g%10===0)stripCounts[t+3]++;
      if(g>=2&&g<=120&&g%2===0)stripCounts[t+3+g/2]++;
      else if(g>120||g===1){const key=8192*i+g; rareStrip.set(key,(rareStrip.get(key)||0)+1);}
    }
    function add(a,base,size) {
      const low=a[1]+base;
      if(!n)first=low;
      let q=Math.floor(Math.sqrt(low));
      if(q*q>low)q--;
      let square=q*q-base,next=square+2*q+1;
      let t=0,maxGap=largest,where=start;
      for(let i=1;i<=size;i++) {
        const off=a[i],g=a[i+1]?a[i+1]-off:0,prev=a[i-1]?off-a[i-1]:0;
        t+=(g===2)|(prev===2);
        if(g) {
          if(g>=hist.length)throw new RangeError('Unexpected gap size');
          hist[g]++;
          if(g>maxGap){maxGap=g;where=off+base;}
        }
        while(off>=next) {square=next;q++;next+=2*q+1;}
        const d=off-square, near=d>q?off-next:d,center=d-q;
        if(Math.abs(near)<=225)tally(225+near,g,prev);
        if(Math.abs(center)<=225)tally(676+center,g,prev);
      }
      n+=size; last=base+a[size]; twins+=t; largest=maxGap; start=where;
    }
    function done() {
      let repeat=0,big=0;
      for(let g=10;g<=largest;g+=10)repeat+=hist[g];
      for(let g=30;g<=largest;g++)big+=hist[g];
      return {done:true,n,first,stripCounts,rareStrip,last,twins,repeat,big,largest,start,gaps:hist.slice(0,largest+1)};
    }
    return {add,done};
  }

  // Worker API. post(message, transferList) may transfer immediately.
  function stream(lo,hi,post) {
    if(!Number.isSafeInteger(lo)||lo<2||!Number.isSafeInteger(hi)||hi<lo)
      throw new RangeError('Invalid compressed interval');
    const stats=statistics(),a=new Uint32Array(Math.min(cap,hi-lo+1)+2);
    let base=lo-1,size=0,first=0;
    function send(next) {
      if(next && next-base>0xffffffff)throw new RangeError('Block exceeds 32-bit local coordinates');
      a[size+1]=next?next-base:0;
      stats.add(a,base,size);
      const c=pack(a.subarray(0,size+2),base,first);
      post({packed:c,progress:(c.high-lo+1)/(hi-lo+1)},buffers(c));
      first+=size; size=0;
      base=c.high-1; a[0]=1;
    }
    sieveRange(lo,hi,chunk=>{
      let i=0;
      while(i<chunk.length) {
        if(size===cap)send(chunk[i]);
        const end=Math.min(chunk.length,i+cap-size);
        if(chunk[end-1]-base>0xffffffff)throw new RangeError('Block exceeds 32-bit local coordinates');
        for(;i<end;i++)a[++size]=chunk[i]-base;
      }
    });
    if(size)send(0);
    const v=stats.done();
    post(v,[v.stripCounts.buffer,v.gaps.buffer]);
  }
  return {cap,stride,stream,pack,decode,find,rank,pointAt,buffers,bytes};
})();
// Optional exact wide-range codecs. Load after billion.js in main and worker.
const AtlasSuper = (() => {
  'use strict';
  const old={...AtlasBillion};
  const cap=524288, stride=4096, page=1024, step=2048;
  const limit=100000000000, cutoff=22801763488;
  const wheel=[1,7,11,13,17,19,23,29];
  let core,replayTables,flags,marked;

  function tables() {
    if(core)return core;
    const bit=new Uint8Array(30),clear=new Uint8Array(30).fill(255);
    const delta=new Uint8Array(32);
    for(let i=0;i<8;i++){
      bit[wheel[i]]=1<<i;clear[wheel[i]]^=1<<i;
      for(let j=0;j<4;j++)delta[8*j+i]=30*j+wheel[i];
    }
    const seed=new Uint8Array(7*11*13*17).fill(255);
    const small=[];
    for(let p=7;p<=251;p+=2){
      let ok=true;
      for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break;}
      if(!ok)continue;
      const row=[p];
      for(const r of wheel){
        const j=(p*r/30)|0, mask=clear[p*r%30];
        if(p<=17){for(let k=j;k<seed.length;k+=p)seed[k]&=mask;}
        else row.push(j,mask);
      }
      if(p>17)small.push(...row);
    }
    const take=new Uint8Array(65536),put=new Uint8Array(65536),width=new Uint8Array(256);
    for(let m=0;m<256;m++){
      for(let x=0;x<256;x++){
        let a=0,b=0,k=0;
        for(let i=0;i<8;i++)if((m>>>i)&1){
          a|=((x>>>i)&1)<<k; b|=((x>>>k)&1)<<i; k++;
        }
        take[(m<<8)|x]=a;put[(m<<8)|x]=b;width[m]=k;
      }
    }
    return core={bit,clear,delta,seed,rows:Uint16Array.from(small),take,put,width};
  }

  // One byte per 30-integer cell. Cross the small primes through 251.
  // The small primes themselves are recorded once at the head of the range.
  function candidates(block,n) {
    const {seed,rows}=tables();
    if(!flags || n+3>flags.length)flags=new Uint8Array(Math.ceil((n+3)/65536)*65536);
    const dst=flags,shift=block%seed.length;
    let done=Math.min(n,seed.length-shift);
    dst.set(seed.subarray(shift,shift+done));
    while(done+seed.length<=n){dst.set(seed,done);done+=seed.length;}
    if(done<n)dst.set(seed.subarray(0,n-done),done);
    dst.fill(0,n,n+3);
    for(let i=0;i<rows.length;i+=17){
      const p=rows[i],r=(block%p)|0;
      for(let k=i+1;k<i+17;k+=2){
        const mask=rows[k+1];
        let j=rows[k]-r;if(j<0)j+=p;
        for(;j<n;j+=p)dst[j]&=mask;
      }
    }
    return dst;
  }

  // Primes needed after the pre-sieve for all replay windows up to 10^11.
  function bases() {
    if(replayTables)return replayTables;
    const {clear}=tables();
    const max=Math.floor(Math.sqrt(limit)),composite=new Uint8Array(max+1);
    const list=[],rows=[];
    for(let p=2;p<=max;p++)if(!composite[p]){
      for(let k=p*p;k<=max;k+=p)composite[k]=1;
      if(p>251){
        list.push(p);
        if(p<65536)for(const r of wheel)rows.push((p*r/30)|0,clear[p*r%30]);
      }
    }
    return replayTables={primes:Uint32Array.from(list),rows:Uint16Array.from(rows)};
  }

  function replayCells(low,high,block,n) {
    const dst=candidates(block,n),{primes,rows}=bases(),clear=core.clear;
    const base=30*block,span=30*n,bound=Math.floor(Math.sqrt(high));
    let i=0;
    const split=n<4096?0:Math.min(65535,bound);
    for(;i<primes.length&&primes[i]<=split;i++){
      const p=primes[i],start=Math.max(block,Math.floor(p*p/30));
      const rem=(start%p)|0,skip=(start-block)|0;
      for(let k=i*16;k<(i+1)*16;k+=2){
        const mask=rows[k+1];
        let j=rows[k]-rem;
        if(j<0)j+=p;
        for(j+=skip;j<n;j+=p)dst[j]&=mask;
      }
    }
    for(;i<primes.length&&primes[i]<=bound;i++){
      const p=primes[i];
      let start=p*p-base;
      if(start<0) {
        const rem=(base-Math.floor(base/p)*p)|0;
        start=(1+(rem&1))*p-rem;
      }
      for(let j=start|0;j<span;j+=2*p)dst[(j/30)|0]&=clear[j%30];
    }
    const left=low-base,right=high%30;
    let l=0,h=0;
    while(l<8&&wheel[l]<left)l++;
    while(h<8&&wheel[h]<=right)h++;
    dst[0]&=255<<l; dst[n-1]&=(1<<h)-1;
    return dst;
  }

  function scan(mask,n,origin,out,j) {
    const delta=core.delta;
    for(let i=0;i<n;i+=4){
      const start=origin+30*i;
      let word=mask[i]|(mask[i+1]<<8)|(mask[i+2]<<16)|(mask[i+3]<<24);
      while(word){
        out[j++]=start+delta[31-Math.clz32(word&-word)];
        word&=word-1;
      }
    }
    return j;
  }

  // A bit for each survivor. The directory records the bit and prime rank
  // at the beginning of each page of 1,024 cells.
  function encodeMask(c,a,tiny) {
    const {base,low,high}=c;
    const block=Math.floor(low/30),n=Math.floor(high/30)-block+1,origin=block*30-base;
    const sieve=candidates(block,n),{bit,take,width}=core;
    if(!marked||n>marked.length)marked=new Uint8Array(Math.ceil(n/65536)*65536);
    const prime=marked;
    prime.fill(0,0,n);
    for(let i=1+tiny;i<=c.n;i++){
      const u=a[i]-origin,j=(u/30)|0;
      prime[j]|=bit[u-j*30];
    }
    const data=new Uint8Array(n+1),index=new Uint32Array(2*(Math.ceil(n/page)+1));
    let pos=0,rank=tiny,k=0;
    for(let first=0;first<n;first+=page){
      index[k++]=first?rank:0;index[k++]=pos;
      const end=Math.min(n,first+page);
      for(let j=first;j<end;j++){
        const m=sieve[j],v=prime[j],code=take[(m<<8)|v],i=pos>>>3,s=pos&7;
        data[i]|=code<<s; data[i+1]=code>>>(8-s);
        pos+=width[m];rank+=width[v];
      }
    }
    if(rank!==c.n)throw new Error('Prime count changed during compression');
    index[k++]=rank;index[k]=pos;
    c.index=index;c.bits=data.slice(0,Math.ceil(pos/8)+1);
    c.block=block;c.cells=n;
  }

  function unpack(c,first,n,offset) {
    const dst=candidates(c.block+first,n),{put,width}=core,src=c.bits;
    let pos=offset;
    for(let j=0;j<n;j++){
      const m=dst[j],i=pos>>>3;
      dst[j]=put[(m<<8)|(((src[i]|(src[i+1]<<8))>>>(pos&7))&255)];
      pos+=width[m];
    }
    return dst;
  }

  function pack(a,base,first=0,codec='mask') {
    const n=a.length-2,low=base+a[1],high=base+a[n];
    if(!(a instanceof Uint32Array)||n<1||n>cap||first+n>0xffffffff)
      throw new RangeError('Invalid wide block');
    const c={base,n,first,low,high,previewVersion:2,prior:a[0],after:a[n+1],stride,codec};
    let tiny=0;
    if(low<=251)while(tiny<n&&base+a[tiny+1]<=251)tiny++;
    if(tiny)c.tiny=a.slice(1,tiny+1);
    if(codec==='mask')encodeMask(c,a,tiny);
    else if(codec==='replay'){
      if(high>limit)throw new RangeError('Replay requires an upper bound of 100,000,000,000 or less');
      c.index=new Uint32Array(2*Math.ceil(n/step));
      for(let i=1,k=0;i<=n;i+=step){c.index[k++]=a[i];c.index[k++]=a[i-1];}
    }else throw new Error('Unknown wide codec');
    const preview=c.preview=new Uint32Array(3*Math.ceil(n/stride));
    for(let k=0,start=1;start<=n;start+=stride,k+=3) {
      const seed=atlasPreviewWord(first+start-1);
      const i=start+Math.floor(seed*Math.min(stride,n-start+1)/4294967296);
      preview[k]=a[i-1];preview[k+1]=a[i];preview[k+2]=a[i+1];
    }
    return c;
  }

  function buffers(c) {
    const out=[c.index.buffer,c.preview.buffer];
    if(c.bits)out.push(c.bits.buffer);
    if(c.tiny)out.push(c.tiny.buffer);
    return out;
  }
  function bytes(c) {return buffers(c).reduce((s,b)=>s+b.byteLength,0);}

  function materialize(c,out,start,end) {
    let j=1;
    if(start===0&&c.tiny){out.set(c.tiny,1);j+=c.tiny.length;}
    if(c.codec==='mask'){
      const first=start*page,n=Math.min(c.cells,end*page)-first;
      const mask=unpack(c,first,n,c.index[2*start+1]);
      return scan(mask,n,(c.block+first)*30-c.base,out,j)-1;
    }
    const low=Math.max(252,c.base+c.index[start*2]);
    const high=end*step<c.n?c.base+c.index[end*2]-1:c.high;
    if(high<low)return j-1;
    const block=Math.floor(low/30),n=Math.floor(high/30)-block+1;
    const mask=replayCells(low,high,block,n);
    return scan(mask,n,block*30-c.base,out,j)-1;
  }
  function decode(c,scratch) {
    const a=scratch||new Uint32Array(c.n+2);
    if(!(a instanceof Uint32Array)||a.length<c.n+2)throw new RangeError('Short decode buffer');
    const end=(c.index.length>>>1)-(c.codec==='mask'?1:0);
    const n=materialize(c,a,0,end);
    if(n!==c.n||a[1]+c.base!==c.low||a[n]+c.base!==c.high)
      throw new Error('Prime block failed reconstruction');
    a[0]=c.prior;a[n+1]=c.after;
    return a.length===n+2?a:a.subarray(0,n+2);
  }
  // Keep a single lookup page. Consecutive inspectors and trace steps usually
  // share that page. Rank counts and absolute prime values remain Numbers.
  let cached=null;
  function lookup(c,id) {
    if(cached&&cached.c===c&&cached.id===id)return cached;
    const mask=c.codec==='mask',idx=c.index;
    let start=id,end=id+1,skip,count;
    if(mask){
      // Include the closest nonempty neighbors of the requested cell range.
      const pages=(idx.length>>>1)-1;
      while(start>0&&idx[2*start]===idx[2*id])start--;
      while(end<pages&&idx[2*end]===idx[2*id+2])end++;
      skip=idx[2*start];count=idx[2*end]-skip;
    }else{
      skip=start*step;count=Math.min(step,c.n-skip);
    }
    let a=cached?.a;
    if(!a||a.length<count+2)a=new Uint32Array(Math.max(8192,count+2));
    const got=materialize(c,a,start,end);
    if(got!==count)throw new Error('Rank lookup failed reconstruction');
    a[0]=skip===0?c.prior:mask?0:idx[2*start+1];
    a[count+1]=skip+count===c.n?c.after:mask?0:idx[2*end];
    return cached={c,id,skip,count,a};
  }
  function pointAt(c,i) {
    if(!Number.isInteger(i)||i<1||i>c.n)return null;
    let id;
    if(c.codec==='mask'){
      let lo=0,hi=(c.index.length>>>1)-2;
      while(lo<hi){
        const m=(lo+hi+1)>>>1;
        if(c.index[2*m]<i)lo=m;else hi=m-1;
      }
      id=lo;
    }else id=Math.floor((i-1)/step);
    const {a,skip}=lookup(c,id),j=i-skip,off=a[j];
    return {p:c.base+off,idx:c.first+i,g:a[j+1]?a[j+1]-off:0,prev:a[j-1]?off-a[j-1]:0};
  }
  function rank(chunks,idx) {
    if(!chunks.length||!Number.isInteger(idx)||idx<1)return null;
    let lo=0,hi=chunks.length-1;
    while(lo<hi){
      const m=(lo+hi)>>>1,c=chunks[m];
      if(c.first+c.n<idx)lo=m+1;else hi=m;
    }
    const c=chunks[lo];
    return pointAt(c,idx-c.first);
  }
  function find(chunks,p,near=false) {
    if(!chunks.length||!Number.isFinite(p))return null;
    let lo=0,hi=chunks.length-1;
    while(lo<hi){
      const m=(lo+hi)>>>1;
      if(chunks[m].high<p)lo=m+1;else hi=m;
    }
    const c=chunks[lo],target=p-c.base;
    if(p>c.high)return near?pointAt(c,c.n):null;
    let id;
    if(c.codec==='mask'){
      id=Math.max(0,Math.floor((Math.floor(p/30)-c.block)/page));
    }else{
      lo=0;hi=(c.index.length>>>1)-1;
      while(lo<hi){
        const m=(lo+hi+1)>>>1;
        if(c.index[2*m]<=target)lo=m;else hi=m-1;
      }
      id=lo;
    }
    const {a,count,skip}=lookup(c,id);
    lo=1;hi=count+1;
    while(lo<hi){
      const m=(lo+hi)>>>1;
      if(a[m]<target)lo=m+1;else hi=m;
    }
    if(!near&&a[lo]!==target)return null;
    if(near&&a[lo-1]&&target-a[lo-1]<a[lo]-target)lo--;
    return rank(chunks,c.first+skip+lo);
  }

  function statistics() {
    const hist=new Uint32Array(8192),stripCounts=new Uint32Array(902*64),rareStrip=new Map();
    let n=0,first=0,last=0,largest=0,start=0;
    function tally(i,g,prev) {
      const t=i*64;
      stripCounts[t]++;
      if(g===2||prev===2)stripCounts[t+1]++;
      if(g>=30)stripCounts[t+2]++;
      if(g&&g%10===0)stripCounts[t+3]++;
      if(g>=2&&g<=120&&g%2===0)stripCounts[t+3+g/2]++;
      else if(g>120||g===1){const key=8192*i+g;rareStrip.set(key,(rareStrip.get(key)||0)+1);}
    }
    function add(a,base,size) {
      const low=a[1]+base;
      if(!n)first=low;
      let q=Math.floor(Math.sqrt(low));
      if(q*q>low)q--;
      let square=q*q-base,next=square+2*q+1;
      let maxGap=largest,where=start;
      for(let i=1;i<=size;i++){
        const off=a[i],g=a[i+1]?a[i+1]-off:0;
        if(g){
          if(g>=hist.length)throw new RangeError('Unexpected gap size');
          hist[g]++;
          if(g>maxGap){maxGap=g;where=off+base;}
        }
        while(off>=next){square=next;q++;next+=2*q+1;}
        const d=off-square,near=d>q?off-next:d,center=d-q;
        if(Math.abs(near)<=225)tally(225+near,g,a[i-1]?off-a[i-1]:0);
        if(Math.abs(center)<=225)tally(676+center,g,a[i-1]?off-a[i-1]:0);
      }
      n+=size;last=base+a[size];largest=maxGap;start=where;
    }
    function done(){
      let repeat=0,big=0;
      for(let g=10;g<=largest;g+=10)repeat+=hist[g];
      for(let g=30;g<=largest;g++)big+=hist[g];
      // Only 3,5,7 are three primes with both adjacent gaps equal to 2.
      const twins=2*hist[2]-(first<=3&&last>=7?1:0);
      return {done:true,n,first,stripCounts,rareStrip,last,twins,repeat,big,largest,start,gaps:hist.slice(0,largest+1)};
    }
    return {add,done};
  }

  // The existing path remains unchanged up to the billionth prime. Explicit
  // codec choices also work on small intervals for verification and testing.
  function stream(lo,hi,post,mode='auto') {
    if(!Number.isSafeInteger(lo)||lo<2||!Number.isSafeInteger(hi)||hi<lo)
      throw new RangeError('Invalid wide interval');
    const width=hi-lo+1;
    if(width>limit)throw new RangeError('Use a window of at most 100,000,000,000 integers');
    if(mode==='auto'&&width<=cutoff)return old.stream(lo,hi,post);
    const codec=mode==='auto'?'mask':mode;
    if(codec!=='mask'&&codec!=='replay')throw new Error('Unknown wide codec');
    if(codec==='replay'&&hi>limit)throw new RangeError('Replay requires an upper bound of 100,000,000,000 or less');
    const capacity=codec==='replay'?cap/2:cap;
    const stats=statistics(),a=new Uint32Array(Math.min(capacity,width)+2);
    let base=lo-1,size=0,first=0,payload=0;
    function send(next){
      if(next&&next-base>0xffffffff)throw new RangeError('Block exceeds local coordinates');
      a[size+1]=next?next-base:0;
      stats.add(a,base,size);
      const c=pack(a.subarray(0,size+2),base,first,codec);
      payload+=bytes(c);
      post({packed:c,progress:(c.high-lo+1)/width},buffers(c));
      first+=size;size=0;
      base=c.high-1;a[0]=1;
    }
    sieveRange(lo,hi,chunk=>{
      let i=0;
      while(i<chunk.length){
        if(size===capacity)send(chunk[i]);
        const end=Math.min(chunk.length,i+capacity-size);
        if(chunk[end-1]-base>0xffffffff)throw new RangeError('Block exceeds local coordinates');
        for(;i<end;i++)a[++size]=chunk[i]-base;
      }
    });
    if(size)send(0);
    const v=stats.done();v.codec=codec;v.payload=payload;
    post(v,[v.gaps.buffer,v.stripCounts.buffer]);
  }
  // Extend the old facade without editing or copying its codecs.
  Object.assign(AtlasBillion,{
    stream,
    decode:(c,a)=>c.codec?decode(c,a):old.decode(c,a),
    pointAt:(c,i)=>c.codec?pointAt(c,i):old.pointAt(c,i),
    rank:(cs,i)=>cs[0]?.codec?rank(cs,i):old.rank(cs,i),
    find:(cs,p,near)=>cs[0]?.codec?find(cs,p,near):old.find(cs,p,near),
    buffers:c=>c.codec?buffers(c):old.buffers(c),
    bytes:c=>c.codec?bytes(c):old.bytes(c)
  });
  return {cap,stride,pack,decode,buffers,bytes,pointAt,find,rank,stream};
})();
// Optional replay for consecutive primes through 10^13. Append after
// billion.js and super.js in the page and its worker. Absolute coordinates,
// ordinal values and totals are Numbers. Only block-local offsets use uint32.
const AtlasTrillion = (() => {
  'use strict';
  const old={...AtlasBillion};
  const limit=10000000000000, legacy=1000000000000, cap=524288, step=8192, stride=32768;
  // Each full block retains 64 exact checkpoint pairs and 16 preview
  // triples in both formats. c.stride identifies the rank-page size.
  const wideCap=4194304,wideStep=65536,wideStride=262144;
  const cells=524288, span=30*cells, shortCells=131072, splitPrime=65536;
  // The first periodic mask has 8*(7−1)*(11−1)*(13−1)*(17−1) hits in
  // every complete cycle. Rounding up to whole cycles bounds the maximum
  // carry from a tile, even before the other crossing passes.
  const tileBound=Math.ceil(cells/(7*11*13*17))*8*6*10*12*16;
  const residues=[1,7,11,13,17,19,23,29];
  const initial=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53];
  const clear=new Uint8Array(30).fill(255),position=new Uint8Array(30);
  const left=new Uint8Array(30),right=new Uint8Array(30),delta=new Uint8Array(32),advance=new Uint8Array(30);
  for(let i=0;i<8;i++){
    const r=residues[i];position[r]=i;clear[r]^=1<<i;
    for(let k=0;k<4;k++)delta[8*k+i]=30*k+r;
    for(let k=0;k<30;k++){if(k<=r)left[k]|=1<<i;if(k>=r)right[k]|=1<<i;}
  }
  for(let r=0;r<30;r++)while(clear[(r+advance[r])%30]===255)advance[r]++;
  let tables=null, drawing=null, direct=null, cached=null;

  // A pattern repeats every product of its primes, measured in 30-cells.
  // The period is odd, so 4 has an inverse. This lets one aligned word
  // lookup represent four adjacent cells, even after a partial first tile.
  function pattern(ps) {
    const period=ps.reduce((a,b)=>a*b,1),inv=(1+period*(4-(period&3)))/4;
    const bytes=new Uint8Array(4*period).fill(255);
    for(const p of ps)for(const r of residues){
      const mask=clear[(p*r)%30];
      for(let j=(p*r/30)|0;j<bytes.length;j+=p)bytes[j]&=mask;
    }
    const src=new Uint32Array(bytes.buffer),words=new Uint32Array(period+cells/4);
    for(let j=0;j<words.length;j+=period)words.set(src.subarray(0,words.length-j),j);
    return {period,inv,words};
  }
  function prepare(hi=0) {
    // Grow once, only on demand. Drop tile cursors tied to smaller
    // prime tables when a query moves beyond the old ceiling.
    const max=hi>legacy?Math.floor(Math.sqrt(limit)):1000000;
    if(tables&&tables.max>=max)return tables;
    drawing=direct=null;
    const mark=new Uint8Array(max+1);
    let count=0;
    for(let i=2;i*i<=max;i++)if(!mark[i])for(let j=i*i;j<=max;j+=i)mark[j]=1;
    for(let i=59;i<=max;i+=2)count+=1-mark[i];
    const primes=new Uint32Array(count);
    for(let i=59,j=0;i<=max;i+=2)if(!mark[i])primes[j++]=i;
    let split=0;
    while(split<primes.length&&primes[split]<splitPrime)split++;
    const rows=new Uint16Array(split*8);
    for(let i=0;i<split;i++){
      const p=primes[i];
      for(const r of residues)rows[8*i+position[(p*r)%30]]=(p*r/30)|0;
    }
    // For larger factors, jump between multiples whose cofactor is
    // coprime to 30. Multiplication by p permutes the eight residues, so
    // the current low three bits identify the unique next jump. All eight
    // steps repeat after exactly 30*p integers.
    const jumps=new Uint32Array(8*(primes.length-split));
    for(let i=split;i<primes.length;i++){
      const p=primes[i];
      for(let k=0;k<8;k++){
        const a=p*residues[k],b=p*(k===7?31:residues[k+1]),r=position[a%30];
        jumps[8*(i-split)+r]=8*(Math.floor(b/30)-Math.floor(a/30))+position[b%30]-r;
      }
    }
    const pats=[[7,11,13,17],[19,23,29],[31,37,41],[43,47,53]].map(pattern);
    return tables={max,primes,split,rows,pats,jumps};
  }
  function seed(words,cell,n) {
    const pats=tables.pats,a=pats[0],b=pats[1],c=pats[2],d=pats[3];
    const x=((cell%a.period)*a.inv%a.period)|0,y=((cell%b.period)*b.inv%b.period)|0;
    const z=((cell%c.period)*c.inv%c.period)|0,t=((cell%d.period)*d.inv%d.period)|0;
    const A=a.words,B=b.words,C=c.words,D=d.words,len=(n+3)>>>2;
    for(let j=0;j<len;j++)words[j]=A[x+j]&B[y+j]&C[z+j]&D[t+j];
  }
  function state(small=false) {
    const {split,primes}=prepare(),flags=new Uint8Array(small?shortCells:cells);
    const s={flags,words:new Uint32Array(flags.buffer),view:new DataView(flags.buffer),id:-2,active:0};
    if(!small){s.rows=new Uint32Array(split*8);s.far=new Uint32Array(primes.length-split);}
    return s;
  }
  function firstOdd(base,p) {
    const gap=Math.max(p,Math.floor(base/p))*p-base;
    return (gap>0?gap:gap+(1+(gap&1))*p)|0;
  }
  function strikeSmall(primes,rows,m,flags) {
    for(let i=0;i<m;i++){
      const p=primes[i];
      for(let k=0;k<8;k++){
        const id=8*i+k,mask=~(1<<k);
        let j=rows[id]|0;
        for(;j<cells;j+=p)flags[j]&=mask;
        rows[id]=j-cells;
      }
    }
  }
  function strikeLarge(jumps,far,count,flags) {
    const end=cells*8;
    for(let i=0;i<count;i++){
      let j=far[i]|0;
      while(j<end){
        const r=j&7;
        flags[j>>>3]&=~(1<<r);
        j+=jumps[8*i+r];
      }
      far[i]=j-end;
    }
  }
  // Keep the most recently sieved tile. Sequential blocks often share an
  // edge tile and all forward strikes are already known for the next one.
  function tile(s,id) {
    if(s.id===id)return;
    const {primes,split,rows,jumps}=tables;
    const cell=id*cells,base=id*span,last=Math.min(limit,base+span-1);
    let active=s.id+1===id?s.active:0;
    seed(s.words,cell,cells);
    while(active<primes.length){
      const p=primes[active];
      if(p*p>last)break;
      if(active<split){
        const start=Math.max(cell,Math.floor(p*p/30)),skip=(start-cell)|0,rem=(start%p)|0;
        for(let k=8*active;k<8*(active+1);k++){
          const j=rows[k]-rem;
          s.rows[k]=skip+(j<0?j+p:j);
        }
      }else{
        const m=Math.max(p,Math.ceil(base/p));
        const start=(m+advance[m%30])*p-base;
        s.far[active-split]=8*Math.floor(start/30)+position[start%30];
      }
      active++;
    }
    strikeSmall(primes,s.rows,Math.min(active,split),s.flags);
    strikeLarge(jumps,s.far,active-split,s.flags);
    s.id=id;s.active=active;
  }
  // Read exact set bits in order, restoring the edge bytes for reuse.
  function scan(s,cell,lo,hi,base,a,j) {
    const f=s.flags,v=s.view,origin=30*cell-base;
    const begin=Math.floor(lo/30)-cell,end=Math.floor(hi/30)-cell+1;
    const before=f[begin],after=f[end-1];
    f[begin]&=left[lo%30];f[end-1]&=right[hi%30];
    let i=begin;
    for(;i+4<=end;i+=4){
      const first=origin+30*i;
      let word=v.getUint32(i,true);
      while(word){
        a[j++]=first+delta[31-Math.clz32(word&-word)];
        word&=word-1;
      }
    }
    for(;i<end;i++){
      const first=origin+30*i;
      let word=f[i];
      while(word){
        a[j++]=first+delta[31-Math.clz32(word&-word)];
        word&=word-1;
      }
    }
    f[begin]=before;f[end-1]=after;
    return j;
  }
  // A rank query covers only a short interval. Avoid disturbing the rolling
  // tile of a full draw when the user selects a distant prime mid-frame.
  function shortRange(lo,hi,base,a,j) {
    const cell=Math.floor(lo/30),n=Math.floor(hi/30)-cell+1;
    const s=direct||(direct=state(true)),from=30*cell,len=30*n;
    const flags=s.flags,primes=tables.primes;
    seed(s.words,cell,n);
    for(let i=0;i<primes.length;i++){
      const p=primes[i];
      if(p*p>hi)break;
      for(let k=firstOdd(from,p);k<len;k+=2*p)flags[(k/30)|0]&=clear[k%30];
    }
    return scan(s,cell,lo,hi,base,a,j);
  }
  function prefix(lo,hi,base,a) {
    let j=1;
    if(lo<=53)for(const p of initial)if(p>=lo&&p<=hi)a[j++]=p-base;
    return j;
  }
  function recover(lo,hi,base,a) {
    prepare(hi);
    let j=prefix(lo,hi,base,a);
    lo=Math.max(lo,54);
    if(hi<lo)return j-1;
    const begin=Math.floor(lo/span),end=Math.floor(hi/span);
    if(begin===end&&drawing?.id===begin)
      return scan(drawing,begin*cells,lo,hi,base,a,j)-1;
    if(Math.floor(hi/30)-Math.floor(lo/30)<shortCells)
      return shortRange(lo,hi,base,a,j)-1;
    const s=drawing||(drawing=state());
    for(let id=begin;id<=end;id++){
      tile(s,id);
      j=scan(s,id*cells,Math.max(lo,id*span),Math.min(hi,id*span+span-1),base,a,j);
    }
    return j-1;
  }

  // The index and the interleaved preview share one transferable buffer.
  function pack(a,base,first=0,wide=a.length>cap+2) {
    const capHere=wide?wideCap:cap,page=wide?wideStep:step,sample=wide?wideStride:stride;
    const n=a.length-2;
    if(!(a instanceof Uint32Array)||n<1||n>capHere||!Number.isSafeInteger(first)||
       first<0||!Number.isSafeInteger(base)||base<1||base+a[n]>limit)
      throw new RangeError('Invalid trillion-range replay block');
    const k=2*Math.ceil(n/page),v=3*Math.ceil(n/sample);
    const buffer=new ArrayBuffer(4*(k+v)),index=new Uint32Array(buffer,0,k),preview=new Uint32Array(buffer,4*k,v);
    for(let i=1,j=0;i<=n;i+=page){index[j++]=a[i];index[j++]=a[i-1];}
    for(let i=1,j=0;i<=n;i+=sample){
      const seed=atlasPreviewWord(first+i-1);
      const at=i+Math.floor(seed*Math.min(n-i+1,sample)/4294967296);
      preview[j++]=a[at-1];preview[j++]=a[at];preview[j++]=a[at+1];
    }
    return {codec:'trillion',base,first,n,previewVersion:2,low:base+a[1],high:base+a[n],prior:a[0],after:a[n+1],stride:sample,index,preview};
  }
  function buffers(c){return [c.index.buffer];}
  function bytes(c){return c.index.buffer.byteLength;}
  function decode(c,scratch) {
    const a=scratch||new Uint32Array(c.n+2);
    if(!(a instanceof Uint32Array)||a.length<c.n+2)throw new RangeError('Short replay buffer');
    const n=recover(c.low,c.high,c.base,a);
    if(n!==c.n||c.base+a[1]!==c.low||c.base+a[n]!==c.high)
      throw new Error('Trillion-range replay check failed');
    a[0]=c.prior;a[n+1]=c.after;
    return a.length===n+2?a:a.subarray(0,n+2);
  }
  function lookup(c,id) {
    if(cached&&cached.c===c&&cached.id===id)return cached;
    const page=c.stride===wideStride?wideStep:step;
    const a=cached?.a||new Uint32Array(wideStep+2),skip=id*page;
    const n=Math.min(page,c.n-skip),lo=c.base+c.index[2*id];
    const end=skip+n===c.n,hi=end?c.high:c.base+c.index[2*id+2]-1;
    const count=recover(lo,hi,c.base,a);
    if(count!==n||c.base+a[1]!==lo)throw new Error('Trillion-range rank check failed');
    a[0]=c.index[2*id+1];a[n+1]=end?c.after:c.index[2*id+2];
    return cached={c,id,a,n,skip};
  }
  function pointAt(c,i) {
    if(!Number.isInteger(i)||i<1||i>c.n)return null;
    const page=c.stride===wideStride?wideStep:step;
    const {skip,a}=lookup(c,Math.floor((i-1)/page)),j=i-skip,off=a[j];
    return {p:c.base+off,idx:c.first+i,g:a[j+1]?a[j+1]-off:0,prev:a[j-1]?off-a[j-1]:0};
  }
  function rank(cs,idx) {
    if(!cs.length||!Number.isSafeInteger(idx)||idx<1)return null;
    let lo=0,hi=cs.length-1;
    while(lo<hi){
      const m=(lo+hi)>>>1,c=cs[m];
      if(c.first+c.n<idx)lo=m+1;else hi=m;
    }
    return pointAt(cs[lo],idx-cs[lo].first);
  }
  function find(cs,p,near=false) {
    if(!cs.length||!Number.isFinite(p))return null;
    let lo=0,hi=cs.length-1;
    while(lo<hi){
      const m=(lo+hi)>>>1;
      if(cs[m].high<p)lo=m+1;else hi=m;
    }
    const c=cs[lo];
    if(p>c.high)return near?pointAt(c,c.n):null;
    const target=p-c.base;
    lo=0;hi=c.index.length/2-1;
    while(lo<hi){
      const m=(lo+hi+1)>>>1;
      if(c.index[2*m]<=target)lo=m;else hi=m-1;
    }
    const {a,n,skip}=lookup(c,lo);
    lo=1;hi=n+1;
    while(lo<hi){
      const m=(lo+hi)>>>1;
      if(a[m]<target)lo=m+1;else hi=m;
    }
    if(!near&&a[lo]!==target)return null;
    if(near&&a[lo-1]&&target-a[lo-1]<a[lo]-target)lo--;
    return rank(cs,c.first+skip+lo);
  }

  // Gap totals can exceed a uint32. All counts are exact integers in float64.
  // Intersect only the narrow windows around each square and pronic center
  // with the sorted block, avoiding per-point square roots and divisions.
  function statistics() {
    const hist=new Float64Array(8192),stripCounts=new Uint32Array(902*64),rareStrip=new Map();
    let n=0,first=0,last=0,largest=0,start=0;
    function strip(a,size,center,lower,upper,row) {
      const begin=center+lower,end=center+upper;
      if(a[size]<begin||a[1]>end)return;
      let lo=1,hi=size;
      while(lo<hi){
        const m=(lo+hi)>>>1;
        if(a[m]<begin)lo=m+1;else hi=m;
      }
      for(let j=lo;j<=size&&a[j]<=end;j++){
        const off=a[j],g=a[j+1]?a[j+1]-off:0,prev=a[j-1]?off-a[j-1]:0;
        const i=row+off-center,t=i*64;
        stripCounts[t]++;
        if(g===2||prev===2)stripCounts[t+1]++;
        if(g>=30)stripCounts[t+2]++;
        if(g&&g%10===0)stripCounts[t+3]++;
        if(g>=2&&g<=120&&g%2===0)stripCounts[t+3+g/2]++;
        else if(g>120||g===1){const key=8192*i+g;rareStrip.set(key,(rareStrip.get(key)||0)+1);}
      }
    }
    function add(a,base,size) {
      const low=base+a[1],high=base+a[size],stop=a[size+1]?size:size-1;
      if(!n)first=low;
      let maxGap=largest,where=start;
      for(let i=1;i<=stop;i++){
        const g=a[i+1]-a[i];
        if(g>maxGap){
          if(g>=hist.length)throw new RangeError('Unexpected gap size');
          maxGap=g;where=base+a[i];
        }
        hist[g]++;
      }
      const end=Math.floor(Math.sqrt(high));
      for(let q=Math.floor(Math.sqrt(low));q<=end+1;q++){
        const center=q*q-base;
        // The nearest-square cell is [q²−q+1, q²+q]. Pronic offsets
        // use floor(sqrt(p)), giving [q², q²+2q].
        strip(a,size,center,Math.max(1-q,-225),Math.min(q,225),225);
        if(q<=end){
          const w=Math.min(q,225);
          strip(a,size,center+q,-w,w,676);
        }
      }
      n+=size;last=high;largest=maxGap;start=where;
    }
    function done(payload) {
      let repeat=0,big=0;
      for(let g=10;g<=largest;g+=10)repeat+=hist[g];
      for(let g=30;g<=largest;g++)big+=hist[g];
      const twins=2*hist[2]-(first<=3&&last>=7?1:0);
      return {done:true,codec:'trillion',payload,n,first,last,twins,repeat,big,largest,start,
        stripCounts,rareStrip,gaps:hist.slice(0,largest+1)};
    }
    return {add,done};
  }

  function stream(lo,hi,post,wide=hi-lo+1>legacy) {
    if(!Number.isSafeInteger(lo)||lo<2||!Number.isSafeInteger(hi)||hi<lo||hi>limit)
      throw new RangeError('Use integer bounds with 2 ≤ low ≤ high ≤ 10,000,000,000,000');
    prepare(hi);
    const block=wide?wideCap:cap;
    const width=hi-lo+1,stats=statistics();
    const a=new Uint32Array(Math.min(width,block+tileBound+initial.length)+2);
    let base=lo-1,first=0,size=prefix(lo,hi,base,a)-1,payload=0;
    function send(count) {
      stats.add(a,base,count);
      const c=pack(a.subarray(0,count+2),base,first,wide);
      payload+=bytes(c);
      post({packed:c,progress:(c.high-lo+1)/width},buffers(c));
      first+=count;
    }
    const lower=Math.max(54,lo);
    if(hi>=lower&&Math.floor(hi/30)-Math.floor(lower/30)<shortCells){
      size=shortRange(lower,hi,base,a,size+1)-1;
    }else if(hi>=lower){
      const s=state();
      const end=Math.floor(hi/span);
      for(let id=Math.floor(lower/span);id<=end;id++){
        const left=Math.max(lower,id*span),right=Math.min(hi,id*span+span-1);
        if(right-base>0xffffffff)throw new RangeError('Replay block exceeds its local coordinate limit');
        tile(s,id);
        size=scan(s,id*cells,left,right,base,a,size+1)-1;
        // A following prime, possibly in the next tile, is needed for the
        // right guard. Carry the short remainder in the same staging array.
        while(size>block){
          send(block);
          const shift=a[block]-1;
          base+=shift;size-=block;a[0]=1;
          for(let i=1;i<=size;i++)a[i]=a[block+i]-shift;
        }
      }
    }
    if(size){a[size+1]=0;send(size);}
    const v=stats.done(payload);
    post(v,[v.stripCounts.buffer,v.gaps.buffer]);
  }

  Object.assign(AtlasBillion,{
    stream:(lo,hi,post,mode='auto')=>mode==='trillion'||(mode==='auto'&&hi-lo+1>100000000000)
      ?stream(lo,hi,post):old.stream(lo,hi,post,mode),
    decode:(c,a)=>c.codec==='trillion'?decode(c,a):old.decode(c,a),
    rank:(cs,i)=>cs[0]?.codec==='trillion'?rank(cs,i):old.rank(cs,i),
    pointAt:(c,i)=>c.codec==='trillion'?pointAt(c,i):old.pointAt(c,i),
    find:(cs,p,near)=>cs[0]?.codec==='trillion'?find(cs,p,near):old.find(cs,p,near),
    buffers:c=>c.codec==='trillion'?buffers(c):old.buffers(c),
    bytes:c=>c.codec==='trillion'?bytes(c):old.bytes(c)
  });
  return {cap,step,stride,wideCap,wideStep,wideStride,limit,stream,pack,decode,rank,pointAt,find,buffers,bytes};
})();
// Exact scalar pi(x) on 0..2^53-1. Pure JavaScript, no imports.
// Meissel's identity, grouped prime-product leaves and a segmented partial sieve.
// report, if provided, receives monotone progress from 0 to 1.
function primePi(x, report) {
  'use strict';
  if (!Number.isSafeInteger(x) || x<0) throw RangeError('pi expects a nonnegative safe integer');
  const {floor,min,max}=Math;
  let fraction=-1;
  function progress(f){
    if (report && (f>=fraction+.002 || f===1)) {fraction=f;report(f);}
  }
  function div(n,d){
    let u=floor(n/d);
    // Products below 2^53 are exact. If the product is higher, its
    // correctly rounded value is at least 2^53, still greater than n.
    return u*d>n?u-1:u;
  }
  function sq(n){
    const r=floor(Math.sqrt(n));
    return r*r>n?r-1:r;
  }
  function cube(n){
    let r=floor(Math.cbrt(n));
    while(r*r*r>n)--r;
    while((r+1)*(r+1)*(r+1)<=n)++r;
    return r;
  }
  progress(0);
  if (x<1000000){
    const mark=new Uint8Array(x+1);
    let n=0;
    for(let i=2;i<=x;i++)if(!mark[i]){
      ++n;
      if(i*i<=x)for(let j=i*i;j<=x;j+=i)mark[j]=1;
    }
    progress(1);return n;
  }
  const r=cube(x),root=sq(x),fourth=sq(root);
  // The split affects work and memory only. Any floor(cube root) <= y <= root is valid.
  const scale=min(11,max(1.2,1.85*(Math.log10(x)-10)));
  const y=min(root,max(r,floor(scale*r)));
  const residues=[1,7,11,13,17,19,23,29];
  const bits=new Uint8Array(30),through=new Uint8Array(30),pos=new Uint8Array(30);
  const pc=new Uint8Array(256),upto=new Uint32Array(120);
  for(let j=0;j<8;j++){bits[residues[j]]=1<<j;pos[residues[j]]=j;}
  for(let j=0,m=0;j<30;j++){m|=bits[j];through[j]=m;}
  for(let j=1;j<256;j++)pc[j]=pc[j>>1]+(j&1);
  for(let j=0,m=0;j<120;j++){m|=bits[j%30]<<(8*floor(j/30));upto[j]=m;}
  function pop(w){
    w-=((w>>>1)&0x55555555);
    w=(w&0x33333333)+((w>>>2)&0x33333333);
    return Math.imul((w+(w>>>4))&0x0f0f0f0f,0x01010101)>>>24;
  }
  // One 32-bit table entry holds pi(30 i) and the eight bits for its row.
  const size=floor(root/30)+1,table=new Uint32Array(size),raw=new Uint8Array(size).fill(255);
  raw[0]&=254;raw[size-1]&=through[root%30];
  for(let p=7;p<=fourth;p+=2){
    if(!(raw[floor(p/30)]&bits[p%30]))continue;
    for(let j=0;j<8;j++){
      const m=residues[j],v=p*m,clear=255^bits[v%30];
      let i=floor(v/30)+p*Math.ceil((p-m)/30);
      for(;i<size;i+=p)raw[i]&=clear;
    }
  }
  let total=3;
  for(let i=0;i<size;i++){
    table[i]=(total<<8)|raw[i];
    total+=pc[raw[i]];
  }
  const primes=new Uint32Array(total);
  primes[0]=2;primes[1]=3;primes[2]=5;
  for(let i=0,k=3;i<size;i++)for(let w=raw[i];w;w&=w-1)
    primes[k++]=30*i+residues[31-Math.clz32(w&-w)];
  const pi=new Uint32Array(y+1);
  for(let i=0,b=0;i<=y;i++){
    if(i===primes[b])++b;
    pi[i]=b;
  }
  const a=pi[y],cutoff=max(8,pi[sq(y)]),hc=pi[fourth];
  progress(.05);
  // For each pair of primes p<m in (sqrt(y),y], write Q=floor(x/p).
  // When floor(Q/m)<p^2, the sifted integers are 1 and the primes >= p.
  // Use the product hyperbola to group m>sqrt(Q) by their cofactor.
  function primesSum(Q,lo,hi){
    let s=0;
    for(let j=lo;j<hi;j++){
      const q=floor(Q/primes[j]);
      const z=floor(q/30),w=table[z];
      s+=(w>>>8)+pc[w&through[q-30*z]];
    }
    return s;
  }
  function denseSum(Q,lo,hi){
    let s=0;
    for(let j=lo;j<hi;j++)s+=pi[floor(Q/primes[j])];
    return s;
  }
  // A factor or its cofactor must be <= sqrt(Q). The two resulting
  // index ranges may overlap, in which case the shared sum has weight two.
  let easy=(a-cutoff)*(a-cutoff-1)/2;
  const lastP=pi[r];
  for(let k=cutoff;k<lastP;k++){
    const p=primes[k],Q=div(x,p),u=max(p,min(y,floor(Q/(p*p))));
    const start=pi[u];
    easy-=start-k-1; // the hard leaves include their own unit term
    if(u>=y)continue;
    const h=sq(Q);
    if(h>=y){
      easy+=primesSum(Q,start,a)-k*(a-start);
    }else{
      const end=pi[h],b=max(k,pi[floor(Q/y)]);
      if(start<=end){
        const lo=min(b,start),hi=max(b,start);
        const one=start<b ? primesSum(Q,lo,hi) : denseSum(Q,lo,hi);
        easy+=one+2*denseSum(Q,hi,end)-k*(end-start)-end*(end-b)+(b-k)*(a-end);
      }else{
        const upper=pi[floor(Q/(u+1))];
        easy+=denseSum(Q,b,upper)-start*(upper-b)+(b-k)*(a-start);
      }
    }
    if((k&63)===0)progress(.05+.23*Math.sqrt(k/lastP));
  }
  progress(.28);
  // Fix the first eight primes as a periodic base sieve. The remaining
  // squarefree factors <= y produce the ordinary leaves.
  const c=8,period=9699690/30,rows=32768,width=30*rows;
  const seed=new Uint8Array(period+rows).fill(255),wp=new Uint32Array(period+rows+1);
  for(let k=3;k<c;k++){
    const p=primes[k];
    for(let j=0;j<8;j++){
      const v=p*residues[j],clear=255^bits[v%30];
      for(let i=floor(v/30);i<seed.length;i+=p)seed[i]&=clear;
    }
  }
  for(let j=0;j<seed.length;j++)wp[j+1]=wp[j]+pc[seed[j]];
  function wheel(v){
    const cycles=div(v,period*30),t=v-cycles*period*30,row=floor(t/30);
    return cycles*wp[period]+wp[row]+pc[seed[row]&through[t%30]];
  }
  // Every composite <= y has a least factor <= sqrt(y) < 65535.
  // A prime gets sentinel 65535. At most floor(y/3)+2 integers avoid 2 and 3.
  const lpf=new Uint16Array(y+1),mu=new Int8Array(y+1),rough=new Uint32Array(floor(y/3)+8);
  for(let k=0;k<cutoff;k++){
    const p=primes[k];
    for(let j=p*p;j<=y;j+=p)if(!lpf[j])lpf[j]=p;
  }
  let nRough=0,ordinary=wheel(x);mu[1]=1;
  for(let m=primes[c];m<=y;m++){
    const p=lpf[m]||m;if(p<=primes[c-1])continue;
    if(!lpf[m])lpf[m]=65535;
    const v=m/p;
    if(v%p&&mu[v]){
      mu[m]=-mu[v];
      rough[nRough++]=m;
      ordinary+=mu[m]*wheel(div(x,m));
      if(!Number.isSafeInteger(ordinary))throw Error('ordinary sum overflow');
    }
  }
  const ptr=new Int32Array(hc),lower=new Uint32Array(hc),prefix=new Float64Array(hc),xp=new Float64Array(hc);
  for(let k=c;k<hc;k++){
    const p=primes[k],Q=xp[k]=div(x,p);
    ptr[k]=k<cutoff?nRough-1:pi[min(y,floor(Q/(p*p)))]-1;
    lower[k]=floor(y/p);
  }
  progress(.3);
  // Sieve numbers only through floor(x/(y+1)). Each 128-row group has a
  // running popcount so wide prefix sums can skip its constituent words.
  const mask=new Uint8Array(rows),words=new Uint32Array(mask.buffer);
  const group=new Uint16Array(rows>>7),limit=div(x,y+1),tiles=floor(limit/width)+1;
  function interval(start,end){
    let z=0;
    if(end-start>40){
      while(start&31)z+=pop(words[start++]);
      for(;start+32<=end;start+=32)z+=group[start>>>5];
    }
    for(;start<end;start++)z+=pop(words[start]);
    return z;
  }
  let hard=0,pairs=0,idx=total-1,prior=c;
  for(let t=0;t<tiles;t++){
    const base=t*rows,first=t*width,last=min(limit,first+width-1);
    const off=base%period;
    mask.set(seed.subarray(off,off+rows));
    for(let j=0;j<group.length;j++){
      const l=off+(j<<7);
      group[j]=wp[l+128]-wp[l];
    }
    let remaining=wp[off+rows]-wp[off],k=c;
    const cap=first?sq(div(x,first)):fourth;
    for(;k<hc&&primes[k]<=cap;k++){
      const p=primes[k],Q=xp[k],compositeOK=k<cutoff;
      let n=prefix[k],left=0,j=ptr[k];
      prefix[k]+=remaining;
      while(j>=0){
        let m;
        if(compositeOK){
          const low=lower[k];
          while(j>=0&&rough[j]>low&&lpf[rough[j]]<=p)--j;
          if(j<0||rough[j]<=low){j=-1;break;}
          m=rough[j];
        }else{
          if(j<=k){j=-1;break;}
          m=primes[j];
        }
        const q=floor(Q/m);
        if(q>last)break;
        const at=q-first,right=floor(at/120);
        n+=interval(left,right);left=right;
        const value=n+pop(words[right]&upto[at-right*120]);
        hard-=mu[m]*value;
        --j;
      }
      ptr[k]=j;
      const r=base%p;
      for(let j=0;j<8;j++){
        const v=p*residues[j],shift=pos[v%30],kill=255^(1<<shift);
        let i=floor(v/30)-r;i+=(i>>31)&p;
        for(;i<rows;i+=p){
          const w=mask[i],removed=(w>>>shift)&1;
          mask[i]=w&kill;remaining-=removed;group[i>>7]-=removed;
        }
      }
    }
    // Use the same segment for the semiprime sum. Remove the remaining
    // composites, restore the crossing primes and omit the integer one.
    if(idx>=a){
      for(;k<total&&primes[k]*primes[k]<=last;k++){
        const p=primes[k],r=base%p;
        for(let j=0;j<8;j++){
          const v=p*residues[j],kill=255^bits[v%30];
          let i=floor(v/30)-r;i+=(i>>31)&p;
          for(;i<rows;i+=p)mask[i]&=kill;
        }
      }
      if(!t){
        mask[0]&=254;
        for(let j=c;j<k;j++){const p=primes[j];mask[floor(p/30)]|=bits[p%30];}
      }
      let left=0;
      while(idx>=a){
        const q=div(x,primes[idx]);
        if(q>last)break;
        const at=q-first,right=floor(at/120);
        for(;left<right;left++)prior+=pop(words[left]);
        pairs+=prior+pop(words[right]&upto[at-right*120])-idx;
        --idx;
      }
      if(idx>=a)for(;left<words.length;left++)prior+=pop(words[left]);
    }
    if(!Number.isSafeInteger(hard)||!Number.isSafeInteger(pairs))throw Error('leaf sum overflow');
    if(!(t&7))progress(.30+.696*Math.pow((t+1)/tiles,.67));
  }
  // Phi(x,a) consists of the unit, primes above y, and semiprimes with both factors above y.
  const answer=ordinary+hard+easy-1+a-pairs;
  if(idx!==a-1||!Number.isSafeInteger(answer)||answer<0||answer>x)throw Error('invalid prime count');
  progress(1);return answer;
}
if(typeof module==='object'&&module.exports)module.exports=primePi;
/* Shared by the offline atlas and the command-line tools.
   Block edges and optional extra anchors are exact pairs [x, pi(x)].
   The inverse logarithmic integral only selects an interior starting
   point. Every count and each final neighbor are determined exactly. */
const AtlasRank=(()=>{
  const end=9007199254740991,limit=252252704148404,last=9007199254740881;
  const billion=1e9;
  const {min,max,log,floor,abs,ceil,sqrt}=Math;
  function li(x){
    const t=log(x);let s=.5772156649015329+log(t),v=1;
    for(let k=1;k<125;k++){
      v*=t/k;s+=v/k;
      if(v/k<1e-17*s)break;
    }
    return s;
  }
  function estimate(n,lo,hi){
    while(hi-lo>2){
      const m=lo+floor((hi-lo)/2);
      const count=li(m)-li(sqrt(m))/2-li(Math.cbrt(m))/3;
      if(count<n)lo=m;else hi=m;
    }
    return hi;
  }
  function plan(table,mode,x,pins=[]){
    const {rows:n,prefix}=table;
    if(!['rank','offset'].includes(mode)||!Number.isSafeInteger(x)||x<(mode==='rank'?1:0)||x>(mode==='rank'?limit:end))
      throw RangeError('Rank or endpoint out of bounds');
    const byRank=mode==='rank',top=n*billion,lastN=prefix[n];
    if(byRank?x<=lastN:x<=top){
      let i;
      if(!byRank)i=min(n-1,floor(x/billion));
      else{
        let a=0,b=n;
        while(a+1<b){const j=floor((a+b)/2);if(x<=prefix[j])b=j;else a=j}
        i=a;
      }
      const count=prefix[i+1]-prefix[i];
      return {mode,x,base:i*billion,index:prefix[i],count};
    }
    let low=top,high=end,nLow=lastN,nHigh=limit;
    for(const [a,r] of pins){
      if((byRank?r>=x:a>=x)&&a<high){high=a;nHigh=r}
      if((byRank?r<x:a<x)&&a>low){low=a;nLow=r}
    }
    const d1=byRank?x-nLow:x-low,d2=byRank?nHigh-x:high-x;
    const remote=min(d1,d2)>(byRank?8000000:300000000);
    const base=remote?(byRank?estimate(x,low,high):x):d1<=d2?low:high;
    const index=remote?null:d1<=d2?nLow:nHigh;
    return {mode,x,base,index,low,high,nLow,nHigh,remote};
  }
  function solve(query,report=()=>{}){
    const {base,mode,x,count,remote}=query;
    let index=query.index;
    if(remote){
      index=primePi(base,v=>report(.89*v));
      if(index<query.nLow||index>query.nHigh)throw Error('Prime count outside the known bounds');
    }
    const pin=[base,index];
    if(mode==='offset'){
      let offset=index;
      if(x===base)return {offset,pin};
      if(count&&x>base+billion/2){
        offset=index+count;
        if(x<base+billion)offset-=sieveRange(x+1,base+billion,()=>{});
      }else if(x>base)offset+=sieveRange(base+1,x,()=>{});
      else offset-=sieveRange(x+1,base,()=>{});
      return {offset,pin};
    }
    const reverse=count?x>index+count/2:x<=index;
    const stop=count?base+billion:query.high;
    let need=reverse?index+(count||0)-x+1:x-index;
    if(need<1)throw Error('Invalid anchor');
    const total=need;
    let lo=count?base+1:reverse?query.low+1:base+1;
    let hi=count?stop:reverse?base:stop;
    const ceiling=120000000;
    while(lo<=hi){
      const w=min(ceiling,max(65536,ceil(need*(log(hi)+2)+35000)));
      const a=reverse?max(lo,hi-w+1):lo,b=reverse?hi:lo+min(hi-lo,w-1);
      let seen=0,answer=0,parts=[];
      sieveRange(a,b,arr=>{
        if(reverse){parts.push(arr);seen+=arr.length}
        else if(!answer){
          if(need<=arr.length)answer=arr[need-1];
          else need-=arr.length;
        }
      });
      if(reverse){
        if(seen<need)need-=seen;
        else for(let i=parts.length-1;i>=0;i--){
          if(need>parts[i].length)need-=parts[i].length;
          else{answer=parts[i][parts[i].length-need];break}
        }
        hi=a-1;
      }else lo=b+1;
      if(answer)return {p:answer,pin};
      report(min(.998,1-(remote?.11:1)*need/total));
    }
    throw Error('Rank not found between the recorded prime counts');
  }
  return {end,limit,last,plan,solve,estimate};
})();
function answerQuery(query){
  const value=AtlasRank.solve(query,progress=>postMessage({progress}));
  postMessage(value);
}
'use strict';
// Offsets count from lo−1 so zero is always available for a missing neighbor.
// The two guard entries per block let one VBO serve three attributes.
self.onmessage = ({data:{lo,hi,shuffle,query}}) => {
  try {
    if(query){answerQuery(query);return}
    if(!shuffle&&hi-lo+1>=1073741824||hi-lo+1>4294967295){
      if(shuffle)throw Error('Shuffle requires a window no wider than 4,294,967,295.');
      const width=hi-lo+1;
      if(width>99999999999&&hi>10000000000000)throw RangeError('For windows this wide, use an upper endpoint of ten trillion or below.');
      const policy=width>99999999999?'trillion':width>22801763488&&hi<=100000000000?'replay':'auto';
      const maxIDs=policy==='trillion'?1099511627775:4294967295;
      AtlasBillion.stream(lo,hi,(v,transfer)=>{
        if(v.packed&&v.packed.first+v.packed.n>maxIDs)throw RangeError('Too many points for the picker. Narrow the window.');
        postMessage(v,transfer);
      },policy);
      return;
    }
    const base=lo-1, width=hi-base, cap=1048576;
    const hist=new Uint32Array(8192);
    // Per-offset counts are exact even when the screen shows a thin strip.
    // Slots are all, twins, gap ≥ 30, repeat, then exact gaps 2,4,...,120.
    const stripCounts=new Uint32Array(902*64),rareStrip=new Map();
    function tally(i,g,prev){
      const t=i*64;
      stripCounts[t]++;
      if(g===2||prev===2)stripCounts[t+1]++;
      if(g>=30)stripCounts[t+2]++;
      if(g&&g%10===0)stripCounts[t+3]++;
      if(g>=2&&g<=120&&g%2===0)stripCounts[t+3+g/2]++;
      else if(g>120||g===1){const key=8192*i+g;rareStrip.set(key,(rareStrip.get(key)||0)+1)}
    }
    function offsets(p,g,prev){
      const u=Math.floor(Math.sqrt(p)),q=u*u>p?u-1:u,d=p-q*q;
      const a=d>q?d-2*q-1:d,b=d-q;
      if(Math.abs(a)<=225)tally(225+a,g,prev);
      if(Math.abs(b)<=225)tally(676+b,g,prev);
    }
    let pack=new Uint32Array(Math.min(cap,width)+2),size=0,last=0,n=0,twins=0,repeat=0,big=0,oldGap=0,largest=0,start=0,first=0;
    function send(next) {
      pack[size+1]=next;
      const data=size===pack.length-2?pack:pack.slice(0,size+2);
      postMessage({data,progress:last/width},[data.buffer]);
      size=0;
    }
    function add(off) {
      if(size===pack.length-2){
        send(off);
        pack=new Uint32Array(cap+2);
        pack[0]=last;
      }
      pack[++size]=off;
      if(last){
        const g=off-last;
        if(g>=hist.length)throw Error('Unexpected gap size');
        hist[g]++;offsets(last+base,g,oldGap);
        if(g===2)twins+=oldGap===2?1:2;
        if(g%10===0)repeat++;
        if(g>=30)big++;
        if(g>largest){largest=g;start=last+base}
        oldGap=g;
      }else first=off+base;
      n++; last=off;
    }
    if(!shuffle){
      sieveRange(lo,hi,chunk=>{for(let i=0;i<chunk.length;i++)add(chunk[i]-base)});
    }else{
      // Random permutation without expanding a sparse, possibly high interval.
      let gaps=[],prev=0,count=0,one=0;
      sieveRange(lo,hi,chunk=>{
        const g=new Uint16Array(chunk.length);
        let k=0;
        for(let i=0;i<chunk.length;i++){
          if(prev){if(chunk[i]-prev>=65536)throw Error('Unexpected gap size');g[k++]=chunk[i]-prev}
          else one=chunk[i]-base;
          prev=chunk[i];
        }
        gaps.push(g.subarray(0,k));count+=k;
      });
      const d=new Uint16Array(count);
      let i=0;
      for(const v of gaps){d.set(v,i);i+=v.length}
      gaps=null;
      let seed=0x5e44d8af;
      const begin=d[0]===1?1:0;
      for(let i=d.length-1;i>begin;i--){
        seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;
        const j=begin+Math.floor((seed>>>0)/4294967296*(i+1-begin));
        const a=d[i];d[i]=d[j];d[j]=a;
      }
      if(one)add(one);
      for(let i=0;i<d.length;i++)add(last+d[i]);
    }
    if(last)offsets(last+base,0,oldGap);
    if(size)send(0);
    postMessage({done:true,n,first,stripCounts,rareStrip,last:last?last+base:0,twins,repeat,big,largest,start,gaps:hist.slice(0,largest+1)});
  }catch(error){postMessage({error:error.message})}
};`,
vertex:`#version 300 es
precision highp float;
precision highp int;
layout(location=0) in uint prior;
layout(location=1) in uint off;
layout(location=2) in uint after;
uniform vec4 camera;  // cos yaw, sin yaw, cos pitch, sin pitch
uniform vec4 frame;   // half-width, half-height, scale, perspective
uniform vec2 pan;
uniform float size, exposure;
uniform vec2 pickCenter;
uniform bool picking;
uniform int kind, paint, filterBy, filterGap, feature, special;
uniform uint M, N;
uniform vec4 geo; // turns, lift, strip limit, Ulam radius
uniform vec4 square; // sqrt of lower/upper indices, length, lower bound minus one
uniform uvec4 phases,phaseFine;
// In compressed mode each upload has its own origin. pageI = low word
// of its shift, contribution of the high word to phase, phase for 2^32,
// and first one-based ordinal. pageF = shift, earlier grid levels, tail.
// All-zero page uniforms preserve standard single-window rendering.
// Only the wide motion preview uses this variation. The full draw never
// pays for any additional inputs, lookups or branches.
#ifdef MOTION_PAGES
layout(location=3) in uint previewRow;
uniform uvec4 motionRows[128]; // 32 origins, 4 uvec4 per origin
uniform uvec4 fixedWords;
uint low,resM,resN,res10,res6,sqBase,windowLength;
uvec2 pageFine;
uvec4 pageI,rootInfo;
vec3 pageF;
const uint ordinalPage=0u;
void chooseOrigin(){
  int i=int(previewRow)*4;
  uvec4 a=motionRows[i],b=motionRows[i+1],c=motionRows[i+2],d=motionRows[i+3];
  low=a.x;resM=a.y;resN=a.z;res10=a.w;
  res6=b.x;sqBase=b.y;windowLength=b.z;
  rootInfo=uvec4(b.w,c.x,fixedWords.xy);
  pageI=uvec4(c.yz,fixedWords.z,1u);
  pageFine=uvec2(c.w,fixedWords.w);
  pageF=uintBitsToFloat(d.xyz);
}
#else
uniform uint low,resM,resN,res10,res6,sqBase,windowLength;
uniform uvec2 pageFine;
uniform uvec4 pageI;
uniform uvec4 rootInfo; // root at base, base minus root², starting row, row span
uniform uint ordinalPage; // upper bits of first one-based ordinal
uniform vec3 pageF;
#endif
float totalOffset(){return pageF.x+float(off);}
uint fullPhase(){
  uint q=off+pageI.x;
  uvec4 bytes=(uvec4(q)>>uvec4(0,8,16,24))&255u;
  uint f=bytes.x*phases.x+bytes.y*phases.y+bytes.z*phases.z+bytes.w*phases.w;
  // Each byte contributes a 53-bit fraction, carried in two words.
  // Through 10^13 the high coefficient is at most 2328. For the five
  // phaseFine rows the largest bound 255*sum(row[0..3])+2328*row[4]
  // is 3,975,630,891, still within one uint.
  uint lo=bytes.x*phaseFine.x+bytes.y*phaseFine.y+bytes.z*phaseFine.z+bytes.w*phaseFine.w;
  lo+=pageFine.x+(q<pageI.x?pageFine.y:0u);
  return f+pageI.y+(q<pageI.x?pageI.z:0u)+(lo>>21u);
}
uniform bool localOrigin;
flat out vec3 ink;
flat out float power;
flat out uint key;
flat out uint keyPage;
const float tau=6.28318530718;
vec3 spectrum(float t) {
  vec3 a=vec3(.48,.43,1.),b=vec3(.18,.66,1.),c=vec3(.23,1.,.82),d=vec3(1.,.81,.36),e=vec3(1.,.34,.28);
  return t<.25?mix(a,b,t*4.):t<.5?mix(b,c,t*4.-1.):t<.75?mix(c,d,t*4.-2.):mix(d,e,t*4.-3.);
}
vec3 digitColor(uint d){
  if(d==1u)return vec3(.24,1.,.84);
  if(d==3u)return vec3(.35,.62,1.);
  if(d==7u)return vec3(1.,.75,.29);
  if(d==9u)return vec3(1.,.36,.49);
  return vec3(.9);
}
vec3 gapColor(uint g){
  if(g==2u)return vec3(1.,.79,.36);
  if(g==4u)return vec3(1.,.40,.32);
  if(g==6u)return vec3(.23,1.,.82);
  if(g==0u||g==1u)return vec3(.75);
  return mix(vec3(.25,.64,1.),vec3(.66,.36,1.),clamp((float(g)-8.)/22.,0.,1.));
}
// Float sqrt gives an initial guess. An unsigned low-word subtraction recovers
// the exact small difference even when q*q exceeds 32 bits, then we correct it.
uint rootAndDiff(float p,uint word,out int diff){
  uint q;
  if((!localOrigin||kind!=2&&kind!=3)&&rootInfo.x>=4194304u){
    // At high absolute values start from a CPU-supplied exact root and
    // estimate only its change inside this window (at most 513 rows).
    float delta=(float(rootInfo.y)+float(off))/(2.*float(rootInfo.x));
    q=rootInfo.x+uint(delta);
  }else q=uint(sqrt(max(1.,p)));
  for(int j=0;j<6;j++){
    diff=int(word-q*q);
    if(diff<0)q--;
    else if(diff>int(2u*q))q++;
    else break;
  }
  diff=int(word-q*q);
  return q;
}
vec2 cs(float a){return normalize(vec2(cos(a),sin(a)));}
uniform ivec4 channels;
uniform vec2 blendForm;
float signalValue(int id,float t,uint g,uint digit,uint amod){
  uint prevGap=prior==0u?0u:off-prior;
  if(id==0)return t;
  if(id==1)return float(amod)/float(M);
  if(id==2)return float((resN+off%N)%N)/float(N);
  if(id==3){
    int d;
    float v=square.w+totalOffset();
    uint q=rootAndDiff(v,low+off,d);
    return float(d)/(sqrt(v)+float(q));
  }
  if(id==4)return sqrt(float(g)/(float(g)+20.));
  if(id==5)return sqrt(float(prevGap)/(float(prevGap)+20.));
  if(id==6)return float(g)/max(1.,float(g+prevGap));
  if(id==7)return float(g+prevGap)/(float(g+prevGap)+20.);
  if(id==8)return float((amod*amod)%M)/float(M);
  if(id==9||id==13){
    uint b=(low+off+(id==9?0xffffffffu:1u))&255u;
    return b==0u?8./9.:log2(float(b&(0u-b)))/9.;
  }
  if(id==10)return float(digit)/10.;
  if(id==11){
    uint f=fullPhase();
    return float(f)/4294967296.;
  }
  if(id==12){
    uint b=((low+off)>>1u)&255u;
    b=((b&85u)<<1u)|((b&170u)>>1u);
    b=((b&51u)<<2u)|((b&204u)>>2u);
    b=((b&15u)<<4u)|((b&240u)>>4u);
    return float(b)/256.;
  }
  if(id==14)return prior>0u?float((res10+prior%10u)%10u)/10.:0.;
  if(id==15)return after>0u?float((res10+after%10u)%10u)/10.:0.;
  if(id==17)return float((amod*amod*amod)%M)/float(M);
  if(id==18){
    uint area=M*M;
    return float(((sqBase+off%area)%area)/M)/float(M);
  }
  return .94;
}
// Recover the small polar complement without subtracting nearly equal floats.
float studioComplement(float y,uint g){
  float cy=1.-y;
  if(channels.y==0&&square.z>1.)cy=(pageF.z+float(windowLength-off))/(square.z-1.);
  if(channels.y==3){
    int d;float v=square.w+totalOffset();
    uint q=rootAndDiff(v,low+off,d);
    cy=float(int(2u*q+1u)-d)/(sqrt(v)+float(q)+1.);
  }
  uint previousGap=prior==0u?0u:off-prior;
  if(channels.y==4||channels.y==5)cy=(20./(float(channels.y==4?g:previousGap)+20.))/(1.+y);
  if(channels.y==6&&previousGap+g>0u)cy=float(previousGap)/float(previousGap+g);
  if(channels.y==7)cy=20./(float(previousGap+g)+20.);
  if(channels.y==11){
    uint f=fullPhase();
    cy=f==0u?1.:float(0u-f)/4294967296.;
  }
  return cy;
}
vec3 studioShape(int shape,float x,float y,float z,float turns,float cy){
  if(shape==0)return (vec3(x,y,z)-.5)*1.64;
  if(shape==6){
    vec2 u=cs(tau*x),v=cs(tau*(x+z)),l=cs(.25*tau*y),t=cs(tau*turns);
    return vec3(t.x*l.x*u.x+t.y*l.y*v.y,l.y*v.x,l.x*u.y);
  }
  float a=tau*(x+turns*(shape<=2?y-.5:z-.5));
  float r,h;
  if(shape==1){r=.14+.85*z;h=1.56*(y-.5);}
  else if(shape==2){
    float R=.35+.68*z;
    r=R*sqrt(max(0.,4.*y*cy));h=(2.*y-1.)*R;
  }
  else if(shape==3){float R=.09+.29*z;vec2 v=cs(tau*y);r=.66+R*v.x;h=R*v.y;}
  else if(shape==4){float w=.71*(y-.5),d=.17*(z-.5);vec2 v=cs(.5*a);r=.69+w*v.x-d*v.y;h=w*v.y+d*v.x;}
  else if(shape==5){float w=.31+.38*(y-.5);vec2 v=cs(3.*a+1.08*(z-.5));r=.625+w*v.x;h=w*v.y;a*=2.;}
  else if(shape==7){
    float v=2.*y-1.,b=.82*(2.*z-1.)*v;
    vec2 w=cs(a);
    return vec3(.38*w.x-b*w.y,.68*v,.38*w.y+b*w.x);
  }
  else if(shape==8){
    float w=.315+.18*(y-.5);
    vec2 v=cs(5.*a+1.08*(z-.5));r=.655+w*v.x;h=w*v.y;a*=3.;
  }
  else if(shape==9){
    float s=exp(1.65*(x-1.)),w=.30*s*(.55+.45*z);
    vec2 v=cs(tau*y);
    r=.60*s+w*v.x;h=.72-1.21*x+w*v.y;a+=2.*tau*x;
  }
  else if(shape==10){
    float R=1.54*sqrt(max(0.,y)),d=.22*(z-.5)/(1.+R*R);
    vec2 w=R*cs(a);
    float u=w.x,v=w.y;
    return vec3(u*(.4*(1.-u*u/3.+v*v)-2.*d),.4*(u*u-v*v)+d*(1.-R*R),v*(.4*(1.-v*v/3.+u*u)+2.*d));
  }
  else{
    float v=4.2*(y-.5),t=tau*(x-.5);
    vec2 b=cs(a-tau*.5),w=.21*cs(tau*z*.25);
    float R=w.x*cosh(v),q=w.y*sinh(v);
    return vec3(R*b.x+q*b.y,w.x*v+w.y*t,R*b.y-q*b.x);
  }
  vec2 u=cs(a);
  return vec3(r*u.x,h,r*u.y);
}
vec3 studioPoint(float t,uint g,uint digit,uint amod){
  int shape=channels.w;
  float x=signalValue(channels.x,t,g,digit,amod);
  float y=signalValue(channels.y,t,g,digit,amod);
  float z=signalValue(channels.z,t,g,digit,amod);
  int dest=int(blendForm.x);
  float cy=shape==2||(dest==2&&blendForm.y>0.)?studioComplement(y,g):1.-y;
  vec3 start=studioShape(shape,x,y,z,geo.x,cy);
  if(dest<0||blendForm.y<=0.)return start;
  vec3 finish=studioShape(dest,x,y,z,geo.x,cy);
  return blendForm.y>=1.?finish:mix(start,finish,blendForm.y);
}
void main(){
  #ifdef MOTION_PAGES
  chooseOrigin();
  #endif
  gl_Position=vec4(3.,3.,3.,1.);gl_PointSize=1.;
  ink=vec3(0.);power=0.;
  // A low word of zero can denote a genuine point at ordinal 2^32.
  key=(pageI.w!=0u||ordinalPage!=0u)?pageI.w+uint(gl_VertexID):off;
  keyPage=ordinalPage+(key<pageI.w?1u:0u);
  uint g=after==0u?0u:after-off;
  bool twin=g==2u||(prior!=0u&&off-prior==2u);
  if(filterBy==1&&!twin || filterBy==2&&int(g)!=filterGap ||
     filterBy==3&&g<30u || filterBy==4&&(g==0u||g%10u!=0u))return;
  float t=(totalOffset()-1.)/max(1.,square.z-1.);
  float h=sqrt(float(g)/(float(g)+20.));
  uint residue=(resM+off%M)%M;
  uint unit=(res10+off%10u)%10u;
  vec3 pos;
  bool mark=false;
  bool dark=false;
  if(kind==0){
    float angle=tau*(float(residue)/float(M)+geo.x*(t-.5));
    float radius=(.34+.70*h)*(.78+.22*cs(t*tau*.5).y);
    pos=vec3(radius*cs(angle).x,1.48*(t-.5),radius*cs(angle).y);
  }else if(kind==1){
    float major=tau*float(residue)/float(M);
    float minor=tau*(float((resN+off%N)%N)/float(N)+geo.x*t);
    float r=.095+.285*t;
    float path=.665+r*cs(minor).x;
    pos=vec3(path*cs(major).x,r*cs(minor).y,path*cs(major).y);
  }else if(kind==2){
    uint value=localOrigin?pageI.x+off:low+off;
    float valueApprox=localOrigin?totalOffset():square.w+totalOffset();
    int rem;
    int k=int(rootAndDiff(valueApprox-1.,value-1u,rem)+1u)/2;
    uint side=uint(2*k+1);
    int d=int(side*side-value);
    int x,z;
    if(d<2*k){x=k-d;z=k;}
    else if(d<4*k){x=-k;z=3*k-d;}
    else if(d<6*k){x=d-5*k;z=-k;}
    else{x=k;z=d-7*k;}
    pos=vec3(float(x)/geo.w,geo.y*(h-.51),float(z)/geo.w);
  }else if(kind==3){
    int d;
    float v=localOrigin?totalOffset():square.w+totalOffset();
    uint q=rootAndDiff(v,localOrigin?pageI.x+off:low+off,d);
    float angle=tau*float(d)/(sqrt(v)+float(q));
    float r=sqrt(v/(localOrigin?square.z:square.w+square.z));
    pos=vec3(r*cs(angle).x,geo.y*(h-.51),-r*cs(angle).y);
  }else if(kind==4){
    uint area=M*M;
    uint b=sqBase+off%area;
    uint levels=(off/area)+(b/area);
    float x=float(b%M)/float(M-1u);
    float y=float(b%area/M)/float(M-1u);
    float z=(pageF.y+float(levels))/max(1.,geo.w);
    pos=(vec3(x,y,z)-.5)*1.48;
  }else if(kind==5||kind==6){
    int d;
    uint q=rootAndDiff(square.w+totalOffset(),low+off,d);
    if(kind==5&&d>int(q)){d-=int(2u*q+1u);q++;}
    if(kind==6)d-=int(q);
    if(abs(d)>int(geo.z))return;
    int k=int(sqrt(float(abs(d)))+.5);
    mark=kind==5?(d!=0&&k*k==abs(d)):(d==special);
    if(feature==2&&!mark)return;
    dark=feature==1&&!mark;
    float row=rootInfo.w>0u?float(q-rootInfo.z)/float(rootInfo.w):.5;
    pos=vec3(float(d)/geo.z,(row-.5)*1.5,(float(q%30u)-14.5)*.032);
  }else if(kind==8){
    pos=studioPoint(t,g,unit,residue);
  }else{
    uint f=fullPhase();
    float angle=tau*(float(f)/4294967296.);
    float r=sqrt(totalOffset()/square.z);
    pos=vec3(r*cs(angle).x,geo.y*(h-.51),-r*cs(angle).y);
  }
  if(paint==0)ink=spectrum(t);
  else if(paint==1)ink=digitColor(unit);
  else if(paint==2)ink=gapColor(g);
  else if(paint==3)ink=twin?vec3(1.,.73,.28):vec3(.19,.47,.79);
  else if(paint==4){
    uint mod6=(off%6u+res6)%6u;
    ink=mod6==1u?vec3(.26,.98,.86):mod6==5u?vec3(1.,.49,.27):vec3(.65);
  }else if(paint==5)ink=spectrum(float(residue)/float(M-1u));
  else ink=vec3(.37,.91,1.);
  if((kind==5||kind==6)&&feature>0)ink=mark?vec3(1.,.74,.3):vec3(.25,.57,.89);
  float x=pos.x*camera.x-pos.z*camera.y;
  float w=pos.x*camera.y+pos.z*camera.x;
  float y=pos.y*camera.z-w*camera.w;
  float z=pos.y*camera.w+w*camera.z;
  float magnification=1./(1.-z*frame.w);
  vec2 at=vec2(x,y)*frame.z*magnification+pan;
  gl_Position=vec4(picking?(at-pickCenter)/8.5:at/frame.xy,-z*.5,1.);
  float bold=mark&&feature>0?1.65:paint==3&&twin?1.25:1.;
  gl_PointSize=picking?max(2.,size*.65):max(1.,size*bold*magnification);
  power=exposure*exp2(.86*z)*(dark?.19:paint==3&&!twin?.44:1.);
}`,
fragment:`#version 300 es
precision highp float;
precision highp int;
flat in vec3 ink;
flat in float power;
flat in uint key;
flat in uint keyPage;
uniform bool picking,hdr;
layout(location=0) out vec4 color;
layout(location=1) out uvec4 pointID;
layout(location=2) out uint pointPage;
void main(){
 pointID=uvec4(key,key>>8,key>>16,key>>24)&255u;
 pointPage=keyPage;
 if(picking){
   color=vec4(pointID)/255.;
 }else{
   vec2 q=gl_PointCoord*2.-1.;
   float s=dot(q,q);
   if(s>=1.12)discard;
   float f=power*exp2(-3.2*s)*(1.-smoothstep(.72,1.12,s));
   color=hdr?vec4(ink*f,f):vec4(ink*min(1.,f),min(1.,f));
 }
}`
};
