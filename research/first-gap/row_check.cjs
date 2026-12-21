'use strict';
// Independent finite exclusion. No input files. Run with Node.js 18+.
// Partitions the vertices of X by their FIRST neighbor in Y, then counts
// the allowed subsets by a subset transform. No reference to exclude.cjs.
const {ok, equal} = require('node:assert/strict');
const {setTimeout: rest} = require('node:timers/promises');
const os = require('node:os');
os.setPriority(0, os.constants.priority.PRIORITY_LOW);
const pop = new Uint8Array(65537);
for(let i=1;i<pop.length;i++) pop[i]=pop[i>>1]+(i&1);

async function exclude(n, t, goal) {
    const w=n-t, N=1<<t, last=N-1;
    const deg=new Int16Array(t), need=new Int16Array(t);
    const mult=new Uint8Array(N), free=new Uint8Array(N);
    const stats={n,t,profiles:0,cuts:0,upper:0,terminals:0,solutions:0};
    const powers = Array.from({length:w+1},(_,e)=>1n<<BigInt(1<<e));
    const ways=new Int32Array(N);
    const pairs=Array.from({length:N},(_,i)=>i).filter(i=>pop[i]===2);
    // Explore which pairs of Y to forbid. Each call handles one subfamily
    // of independent subsets closed downwards under taking subsets.
    function decide(family, total, start) {
        if(total<goal) return;
        stats.terminals++;
        if(total===goal) {stats.solutions++; return;}
        for(let p=start;p<pairs.length;p++) {
            let lower=total;
            const pair=pairs[p];
            for(const s of family) if((s&pair)===pair) lower-=ways[s];
            if(lower>=goal && lower<total)
                decide(family.filter(s=>(s&pair)!==pair),lower,p+1);
        }
    }
    function inspect() {
        stats.cuts++;
        // free[S] now becomes the number of rows contained in S.
        free.set(mult);
        for(let a=1;a<N;a*=2) {
            for(let b=0;b<N;b+=a*2) {
                for(let j=b;j<b+a;j++) free[j+a]+=free[j];
            }
        }
        let upper=0;
        for(let s=0;s<N;s++) {
            const v=free[last^s];
            ways[s]=(v+pop[s]<=w)?(1<<v):0;
            upper+=ways[s];
        }
        if(upper<goal)return;
        stats.upper++;
        let fixed=1<<w;
        const family=[];
        for(let s=1;s<N;s++) if(ways[s]) {
            if(pop[s]===1) fixed+=ways[s]; else family.push(s);
        }
        // A graph edge can only delete entire contributions. Test the
        // binary subset sum of contributions that could be deleted.
        const loss=upper-goal;
        if(fixed>goal)return;
        let can=1n;
        for(const s of family) if(ways[s]<=loss)
            can |= can << BigInt(ways[s]);
        if((can>>BigInt(loss))&1n) decide(family,upper,0);
    }
    // Pick a multiset of neighbor sets with least element i.
    // Every row used to handle i contains i plus a suffix of optional bits.
    function group(i,available,excess) {
        if(i===t) {
            if(available===0 && excess===0) inspect();
            return;
        }
        if(need[i]>available)return;
        const flag=1<<i, after=available-need[i];
        const req=need[i];
        function add(count,low,budget) {
            if(count===0) {
                group(i+1,after,budget);
                return;
            }
            // Repeated choices are sorted. A zero suffix is a singleton.
            for(let ext=low;ext<N;ext+=2*flag) {
                if(pop[ext]>budget)continue;
                let works=true;
                for(let j=i+1;j<t;j++) {
                    const next=need[j]-((ext>>j)&1);
                    if(next<0 || next>after+count-1) {works=false;break;}
                }
                if(!works)continue;
                for(let j=i+1;j<t;j++) need[j]-=(ext>>j)&1;
                mult[ext+flag]++;
                add(count-1,ext,budget-pop[ext]);
                mult[ext+flag]--;
                for(let j=i+1;j<t;j++) need[j]+=(ext>>j)&1;
            }
        }
        add(req,0,excess);
    }
    function admissible(sum,base) {
        if(sum<w || base>goal)return false;
        const left=goal-base;
        let max=0;
        const terms=[];
        for(let s=1;s<N;s++) if(pop[s]>=2) {
            let d=0, big=0;
            for(let j=0;j<t;j++) if((s>>j)&1){ d+=deg[j]; big=deg[j]; }
            // Each row in X has a neighbor. A row free of S must meet Y minus S.
            const lo=Math.max(0,w-d), hi=Math.min(w-big, w-pop[s], sum-d);
            if(lo<=hi){ max+=1<<hi; terms.push([lo,hi]); }
        }
        if(max<left)return false;
        // Any contribution is one of these powers or zero. Use a set of
        // possible sums, represented by a big integer indexed by sum value.
        let reach=1n;
        const bit=1n<<BigInt(left);
        for(const [lo,hi] of terms){
            const old=reach;
            for(let j=lo;j<=hi;j++) reach |= old * powers[j];
            if(reach&bit)return true;
            reach &= bit-1n;
        }
        return left===0;
    }
    const valid=[];
    function degrees(j,first,sum,base) {
        if(base>goal)return;
        if(j===t){
            if(admissible(sum,base))valid.push([[...deg],sum-w]);
            return;
        }
        for(let k=first;k<=w;k++){
            deg[j]=k;
            degrees(j+1,k,sum+k,base+(1<<(w-k)));
        }
    }
    degrees(0,1,0,1<<w);
    stats.profiles=valid.length;
    for(const [v,e] of valid) {
        need.set(v);
        group(0,w,e);
        if(t>=5) await rest(12);
    }
    equal(stats.solutions,0);
    console.log(JSON.stringify(stats));
}
async function main() {
    for(const [goal,cap] of [[6911,16]]) {
        ok((goal&1) && pop[goal]>1);
        console.log('Target',goal);
        for(let n=0;n<=cap;n++)for(let t=1;t<=n;t++) {
            if((1<<(n-t))>=goal || (1<<t)<pop[goal] ||
               goal*(1<<t)>(1<<(n-t))*3**t) continue;
            await exclude(n,t,goal);
        }
    }
    console.log('PASS. No graph of order at most 16 has exactly 6,911 independent sets.');
}
main().catch(e=>{console.error(e);process.exitCode=1;});
