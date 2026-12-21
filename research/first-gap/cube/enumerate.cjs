'use strict';
// Offline certificate. Requires Node.js 18+ and no external packages.
// node enumerate.cjs                       Check the saved graphs.json
// node enumerate.cjs --replay              Reconstruct and compare in memory
// node enumerate.cjs --write               Create graphs.json (never overwrite)
const { readFileSync, writeFileSync } = require('node:fs');
const { deepEqual, ok, equal } = require('node:assert/strict');
const { join } = require('node:path');
const os = require('node:os');
const { createHash } = require('node:crypto');
const { setTimeout: pause } = require('node:timers/promises');
const file = join(__dirname, 'graphs.json');
const format = 'prime-atlas-independent-sets-1', dimension = 16, outputs = 19;
const through = 6910;
function bits(n) {
    let c = 0;
    while (n) { n &= n - 1; c++; }
    return c;
}
const index = m => 31 - Math.clz32(m);

// Independent check of each graph by the include/exclude vertex recurrence.
// Masks in this routine use the full vertex labels. The search below instead
// sums powers of two over subsets of the final s vertices.
function verify(data) {
    deepEqual(Object.keys(data).sort(), ['dimension','format','graphs','outputs','through']);
    equal(data.format, format); equal(data.dimension, dimension);
    equal(data.outputs, outputs); equal(data.through, through);
    equal(data.graphs.length, through);
    const cache = new Int32Array(1 << dimension), seen = new Int32Array(1 << dimension);
    const first = Array(outputs + 1).fill(null);
    let largest = 0;
    for (let t = 1; t <= through; t++) {
        const graph = data.graphs[t-1];
        equal(graph.length, 3);
        const [w, y, g] = graph;
        ok(Number.isInteger(w) && w >= 0 && w <= dimension);
        ok(Array.isArray(y) && Array.isArray(g));
        const s = y.length, n = w + s;
        equal(g.length, s); ok(n <= dimension);
        const adj = new Uint16Array(n);
        for (let i=0; i<s; i++) {
            ok(Number.isInteger(y[i]) && y[i] >= 0 && y[i] < (1 << w));
            ok(Number.isInteger(g[i]) && g[i] >= 0 && g[i] < (1 << s));
            ok(!(g[i] & (1 << i)));
            for (let j=0; j<s; j++) equal((g[i] >> j) & 1, (g[j] >> i) & 1);
            adj[w+i] = y[i] | (g[i] << w);
            for (let a = 0; a<w; a++) if ((y[i]>>a)&1) adj[a] |= 1 << (w+i);
        }
        const cost = adj.reduce((acc,m)=>acc+bits(m), 0)/2 + Number(n < dimension);
        ok(cost <= outputs);
        largest = Math.max(largest, cost);
        for(let k=0; k<cost; k++) if (first[k]===null) first[k]=t;
        function count(mask) {
            if (!mask) return 1;
            if (seen[mask]===t) return cache[mask];
            const v = index(mask), rest = mask ^ (1 << v);
            const value = count(rest) + count(rest & ~adj[v]);
            seen[mask] = t; cache[mask] = value;
            return value;
        }
        equal(count((1<<n)-1), t, 'Incorrect count at t=' + t);
    }
    return {through, largest, firstOverBudget: first};
}

// For the final s vertices (Y), record every graph with the given edge
// budget, together with its independent subsets of size >= 2.
function controls(s, budget) {
    const options = [];
    for(let edges=0; edges<1<<(s*(s-1)/2); edges++) {
        const cost=bits(edges);
        if(cost>budget) continue;
        const g=Array(s).fill(0);
        let bit=0;
        for(let a=0; a<s; a++) for(let b=a+1; b<s; b++) {
            if ((edges>>bit)&1) { g[a]|=1<<b; g[b]|=1<<a; }
            bit++;
        }
        const sets = [];
        for(let m=1; m<1<<s; m++) {
            if(bits(m)>1 && g.every((v,i)=>!(m>>i&1) || !(v&m))) sets.push(m);
        }
        options.push({g, sets, cost});
    }
    return options.sort((a,b)=>a.cost-b.cost);
}

// X is an independent block of w vertices. Every vertex of X gets a
// nonempty neighborhood in Y. Enumerate these neighborhoods as a multiset,
// relabeling Y to make the counts of singleton neighborhoods nonincreasing.
// This explores a bounded family. Existence needs only the saved witnesses.
async function search(best, w, s, maxEdges, minimum = 1) {
    const K=1<<s, pool = Array.from({length:K-1}, (_,i)=>i+1);
    pool.sort((a,b)=>bits(a)-bits(b));
    const cardinal = Uint8Array.from({length:K}, (_,i)=>bits(i));
    const ways = Uint16Array.from({length:1<<w}, (_,i)=>1<<(w-bits(i)));
    const options = controls(s,maxEdges-w);
    const y = new Uint16Array(s), z = new Uint16Array(K);
    const singles = new Uint8Array(s), filler = Number(w+s < dimension);
    function record(edges) {
        // z[m] initially stores the union of X neighborhoods of m.
        let total = 1<<w, base = 1<<w;
        for(let m=1; m<K; m++) {
            const prev=m&(m-1);
            z[m]=z[prev] | y[index(m^prev)];
            total+=ways[z[m]];
        }
        if (total < minimum) return;
        for(let m=1; m<K; m++) {
            z[m]=ways[z[m]];
            if(cardinal[m]===1) base+=z[m];
        }
        if(base>through) return;
        for(const choice of options) {
            const e=edges+choice.cost;
            if(e>maxEdges) break;
            const cost=e+filler;
            if(cost>outputs) break;
            let t=base;
            for(const m of choice.sets) t+=z[m];
            if(t>through || t<minimum) continue;
            if(!best[t] || best[t].cost>cost) {
                best[t]={cost, graph:[w,Array.from(y),choice.g]};
            }
        }
    }
    function visit(k,from,edges) {
        if(k===w) { record(edges); return; }
        for(let i=from; i<pool.length; i++) {
            const m=pool[i];
            if(edges+cardinal[m]*(w-k)>maxEdges) break;
            if(i<s) {
                if(i>0 && singles[i]>=singles[i-1]) continue;
                singles[i]++;
            }
            for(let j=0; j<s; j++) if((m>>j)&1) y[j]|=1<<k;
            visit(k+1,i,edges+cardinal[m]);
            for(let j=0; j<s; j++) if((m>>j)&1) y[j]^=1<<k;
            if(i<s) singles[i]--;
        }
    }
    visit(0,0,0);
    // Run the enumeration at low priority.
    await pause(95);
}
async function build() {
    const best = [null,{cost:1,graph:[0,[],[]]},{cost:1,graph:[1,[],[]]}];
    for(let s=1; s<5; s++) await search(best,1,s,10);
    for(let w=1; w<=10; w++) await search(best,w,5,Math.max(10,w+6));
    await search(best,11,5,18);
    await search(best,11,5,19,6400);
    await search(best,12,4,19);
    const graphs = Array.from({length:through},(_,i)=>{
        ok(best[i+1], 'Missing graph for ' + (i+1));
        return best[i+1].graph;
    });
    return {format, dimension, outputs, through, graphs};
}
async function main() {
    const mode = process.argv[2] || '--verify';
    ok(process.argv.length<=3 && ['--verify','--replay','--write'].includes(mode));
    os.setPriority(0, os.constants.priority.PRIORITY_LOW);
    let data;
    if(mode==='--write') {
        data = await build();
        verify(data);
        const content = '{"format":"'+format+'","dimension":'+dimension+
            ',"outputs":'+outputs+',"through":'+through+',"graphs":[\n'+
            data.graphs.map(g=>JSON.stringify(g)).join(',\n')+'\n]}\n';
        writeFileSync(file, content, {flag:'wx'});
    }
    const raw=readFileSync(file);
    data=JSON.parse(raw);
    const stats=verify(data);
    if(mode==='--replay') deepEqual(data,await build());
    console.log(JSON.stringify({mode,...stats,sha256:createHash('sha256').update(raw).digest('hex')}));
}
main().catch(e=>{ console.error(e); process.exitCode=1; });
