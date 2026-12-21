'use strict';
// Standalone exhaustive check. Node.js 18+, no data files.
// node exclude.cjs
// See ../README.md for the mathematical reduction and scope.
const { equal, ok, deepEqual } = require('node:assert/strict');
const os = require('node:os');
const { setTimeout: pause } = require('node:timers/promises');
const n=16, goal=6911;
const weight = Uint8Array.from({length:1<<n}, (_,m)=>{
    let c=0; while(m){ c++; m &= m-1; } return c;
});
const index = m => 31-Math.clz32(m);
const supported = [4,5,6,7];

// Empty Y subset gives 2^w. A singleton i gives 2^(w-d_i).
// Sort the degrees into X. For larger S, neglect all interactions except
// the union size bounds and the maximum-independence restriction.
function candidates(w,t) {
    let coarse=0;
    const profiles=[], d=new Uint8Array(t);
    function generate(i,minimum,total,base) {
        if(base>goal) return;
        if(i<t) {
            for(let a=minimum; a<=w; a++){
                d[i]=a;
                generate(i+1,a,total+a,base+(1<<(w-a)));
            }
            return;
        }
        if(total<w) return;    // No isolated vertex when the count is odd.
        const residual=goal-base;
        let largest=0;
        const ranges=[];
        for(let m=1; m<1<<t; m++) if(weight[m]>=2) {
            let sum=0, lower=weight[m];
            for(let j=0; j<t; j++) if((m>>j)&1) {
                sum+=d[j]; lower=Math.max(lower,d[j]);
            }
            ranges.push([Math.max(0,w-sum),w-lower]);
            largest+=1<<(w-lower);
        }
        if(largest<residual) return;
        coarse++;
        // Bit r means r can be assembled. For each subset use its old
        // bitset once, allowing exclusion or exactly one possible weight.
        const cap=(1n<<BigInt(residual+1))-1n;
        let possible=1n;
        for(const [low,high] of ranges) {
            const old=possible;
            for(let j=low; j<=high; j++) possible |= old<<BigInt(1<<j);
            possible &= cap;
        }
        if(possible>>BigInt(residual)) profiles.push({degrees:[...d],total,residual});
    }
    generate(0,1,0,1<<w);
    return {coarse,profiles};
}

// Fix each column in turn. Rows having the same earlier column pattern
// form one class. Choosing v of a class of size h gives classes v and h-v.
// This enumerates every multiset of nonzero rows up to X permutations.
// Equal-degree columns remain labeled. No Y tie is broken.
function incidence(w,t,{degrees,total,residual},report) {
    const y=new Uint16Array(t);
    const groups=Array.from({length:t+1},()=>new Uint8Array(w));
    groups[0][0]=w;
    function column(j,classes,covered,left) {
        if(j===t) {
            equal(covered,w); equal(left,0);
            report(y,residual); return;
        }
        const h=groups[j], next=groups[j+1], degree=degrees[j];
        function split(i,used,needed,b,mask) {
            if(i===classes) {
                equal(needed,0);
                // The all-zero row class is last; ones precede zeroes in
                // each split. Only that last class can add covered rows.
                let current=covered;
                while(current<w && ((mask>>(w-current-1))&1)) current++;
                if(current+left-degree < w) return;
                y[j]=mask;
                column(j+1,b,current,left-degree);
                return;
            }
            const count=h[i], after=w-used-count;
            for(let v=Math.max(0,needed-after); v<=Math.min(needed,count); v++) {
                let c=b;
                if(v) next[c++]=v;
                if(v<count) next[c++]=count-v;
                const added=((1<<v)-1)<<(w-used-v);
                split(i+1,used+count,needed-v,c,mask|added);
            }
        }
        split(0,0,degree,0,0);
    }
    column(0,1,0,total);
}

// For each graph on Y, store its independent subsets of size >=2.
// The edge mask of the complete graph on S intersects the chosen edge
// set exactly when S is not independent.
function allControls(t) {
    ok(t<=6, 'Unexpected survivor for t=7, stopping without a conclusion');
    const B=1<<t, edges=new Uint32Array(B);
    for(let m=1; m<B; m++) {
        let bit=0;
        for(let i=0; i<t; i++) for(let j=i+1; j<t; j++) {
            if((m>>i&1) && (m>>j&1)) edges[m]|=1<<bit;
            bit++;
        }
    }
    const controls=[];
    for(let g=0;g<1<<(t*(t-1)/2);g++) {
        const independent=[];
        for(let m=1; m<B; m++) if(edges[m] && !(g&edges[m])) independent.push(m);
        controls.push(independent);
    }
    return controls;
}

async function screen(t) {
    const w=n-t, B=1<<t, {coarse,profiles}=candidates(w,t);
    let rows=0, upper=0, sums=0, tested=0, solutions=0, controls;
    const union=new Uint16Array(B), ways=new Uint16Array(B);
    function inspect(y,residual) {
        rows++;
        let max=0;
        for(let m=1;m<B;m++) {
            const prev=m&(m-1);
            union[m]=union[prev] | y[index(m^prev)];
            const u=weight[union[m]];
            ways[m]=1<<(w-u);
            if(prev && u>=weight[m]) max+=ways[m];
        }
        if(max<residual) return;
        upper++;
        let possible=1n;
        for(let m=1;m<B;m++) if(weight[m]>=2 && weight[union[m]]>=weight[m]) {
            possible|=possible<<BigInt(ways[m]);
        }
        if(!((possible>>BigInt(residual))&1n)) return;
        sums++;
        if(!controls) controls=allControls(t);
        // Count only subsets actually independent under these edges.
        // Include even nonmaximum-X configurations here; that relaxation
        // can never discard a solution.
        for(const family of controls) {
            let amount=0;
            for(const m of family) amount+=ways[m];
            if(amount===residual) solutions++;
        }
        tested+=controls.length;
    }
    for(const p of profiles) {
        incidence(w,t,p,inspect);
        if(t>=6) await pause(20);
    }
    return [t,coarse,profiles.length,rows,upper,sums,tested,solutions];
}

async function main() {
    os.setPriority(0, os.constants.priority.PRIORITY_LOW);
    const cases=[];
    for(let t=0; t<=n; t++) {
        const w=n-t;
        if((1<<w)<=goal && weight[goal]<=1<<t &&
           goal*2**t<=2**w*3**t) cases.push(t);
    }
    ok(goal%2===1); deepEqual(cases,supported);
    const totals=[];
    for(const t of cases) totals.push(await screen(t));
    console.log(JSON.stringify({n,goal,
        columns:['t','coarse','profiles','incidences','upper','optional','Ygraphs','hits'],
        totals}));
    for(const row of totals) equal(row.at(-1),0);
    console.log('No simple graph on 16 vertices has exactly 6911 independent sets.');
}
main().catch(e=>{ console.error(e); process.exitCode=1; });
