"""Construct an explicit bipartite graph with a prescribed number of maximal
independent sets using the square array in DCBase.lean. Python 3.10+, stdlib.

  python -B build_graph.py 1000003 --check --output example.json
  python -B build_graph.py --test

Rows index the left part and columns the right part. An edge (i,j) means
i belongs to down[j]. The construction is mathematical for all k. The
example code uses O(W*2^W) arithmetic operations for an exact core count.
"""
import argparse
import json
from functools import lru_cache
from math import isqrt
from pathlib import Path
from random import Random

def check(ok, why):
    if not ok:
        raise ArithmeticError(why)

def controls(w, ones, zeros):
    """Sum over control subsets compatible with all selected data rows."""
    total = 1 << (2*w)  # no controls, any prefix and any private points
    later = 0
    for j in reversed(range(w)):
        yes = (ones >> j) & 1
        available = yes + ((zeros >> j) & 1)
        # Least selected index is j. Only singleton {u[j,1]} admits a private point.
        total += ((((1 << available) - 1) << later) + yes) << j
        later += available
    return total

def core(rows):
    """Partition by the exact selected data subset, without enumerating labels."""
    w = len(rows)
    r = w*w
    mask = (1 << w)-1
    all_base = 1 << r
    any_labels = all_base + sum(1 << (w*t+w-1-t) for t in range(w))
    c = controls(w, mask, mask) * any_labels
    def visit(t, ones, zeros, single):
        nonlocal c
        for i in range(t,w):
            new1, new0 = ones & rows[i], zeros & (mask ^ rows[i])
            labels = all_base + ((1 << (w*i)) if single else 0)
            c += labels * controls(w,new1,new0)
            visit(i+1,new1,new0,False)
    visit(0,mask,mask,True)
    return c

def construct(k, width=None):
    if k < 1:
        raise ValueError("The target must be a positive integer.")
    y = k.bit_length()-1
    w = isqrt(y+9)-3 if width is None else width
    r = w*w
    if w < 0 or r+6*w > y:
        raise ValueError("Choose a width with W*W + 6*W <= floor(log2 k).")
    baseline = core([0]*w)
    value = (k-baseline) % (1 << r)
    mask = (1 << w)-1
    rows = [(value >> (w*t)) & mask for t in range(w)]
    count = core(rows)
    d, rem = divmod(k-count,1 << r)
    check(not rem and d>=0,"incorrect binary residue")
    names, down = [], []
    def add(name, predecessors):
        i = len(down)
        names.append(name)
        down.append(predecessors | (1 << i))
        return i
    for h,b in enumerate(bin(d+1)[3:]):
        add('isolated'+str(h),0)
        if b=='1':
            add('greatest'+str(h),(1<<len(down))-1)
    ysize = len(down)
    allY = (1 << ysize)-1
    def layer(name,n,below):
        return [add(name+str(j),below) for j in range(n)]
    base = layer('b',r,0)
    pref = layer('p',w,allY)
    priv = layer('v',w,allY)
    data = layer('D',w,allY)
    def upp(name,lower):
        add(name, allY | sum(1<<i for i in lower))
    for t in range(w):
        upp('f'+str(t), base[w*t:] + [i for i in data if i!=data[t]])
    for j in range(w):
        for b in (0,1):
            lower = pref[j:] + [i for i in priv if b==0 or i!=priv[j]]
            lower += [i for t,i in enumerate(data) if (rows[t]>>j)&1 != b]
            upp('u'+str(j)+'_'+str(b),lower)
    n = len(down)
    check(n==r+6*w+ysize,"incorrect size")
    if width is None:
        check(n<=y+16*isqrt(y)+14,"exceeded proved bound")
    stats = dict(k=k,y=y,W=w,r=r,baseline=baseline,residue=value,rows=rows,
                 core=count,d=d,correction_points=ysize,order=n,vertices=2*n,
                 edges=sum(x.bit_count() for x in down))
    return stats, names, down

def ideals_direct(down):
    """Count by branching on inclusion of a point and removing its forced neighbors."""
    n = len(down)
    up = [sum(1<<j for j,d in enumerate(down) if d>>i&1) for i in range(n)]
    for i,d in enumerate(down):
        check((d>>i)==1, "reflexivity or order of vertices failed")
        check(all(down[j]&~d==0 for j in range(i) if d>>j&1),"transitivity failed")
    @lru_cache(None)
    def rec(A):
        if not A:
            return 1
        i = max((j for j in range(n) if A>>j&1),
                key=lambda j: ((up[j]|down[j])&A).bit_count())
        if ((up[i]|down[i])&A)==(1<<i):
            return 1<<A.bit_count()
        return rec(A&~down[i]) + rec(A&~up[i])
    return rec((1<<n)-1)

def mis_direct(down):
    """Independent check using maximal cliques of the graph complement."""
    n = len(down)
    full = (1<<(2*n))-1
    adj = [full^(1<<i) for i in range(2*n)]
    for j,mask in enumerate(down):
        for i in range(n):
            if mask>>i&1:
                adj[i] &= ~(1<<(j+n))
                adj[j+n] &= ~(1<<i)
    def bk(p,x):
        if p==0:
            return int(x==0)
        u = (p|x).bit_length()-1
        candidates = p&~adj[u]
        result = 0
        while candidates:
            b = candidates & -candidates
            v = b.bit_length()-1
            result += bk(p&adj[v],x&adj[v])
            p ^= b
            x |= b
            candidates ^= b
        return result
    return bk(full,0)

def core_direct(rows):
    """Slow independent count by enumerating every subset of upper points."""
    w=len(rows)
    r=w*w
    tot=0
    for S in range(1<<(3*w)):
        labels=[i for i in range(w) if S>>i&1]
        ctrl=[(j,b) for j in range(w) for b in (0,1) if S>>(w+2*j+b)&1]
        eligible=min([w*t for t in labels]+[r])
        eligible+=min([j for j,b in ctrl]+[w])
        eligible+=sum(all(u==(i,1) for u in ctrl) for i in range(w))
        eligible+=sum(all(t==x for x in labels) and
                         all(rows[t]>>j&1==b for j,b in ctrl) for t in range(w))
        tot+=1<<eligible
    return tot

def tests():
    rng=Random(614)
    cases = 0
    for w in range(5):
        for t in (range(1<<(w*w)) if w<=3 else [rng.getrandbits(w*w) for _ in range(15)]):
            rows=[t>>(i*w)&((1<<w)-1) for i in range(w)]
            a,b=core(rows),core([0]*w)
            check(a==core_direct(rows),"control count failed")
            check((a-b-t)%(1<<(w*w))==0,"binary identity failed")
            cases+=1
    print("All upper subsets and binary identity checked on",cases,"arrays.")
    targets=list(range(1,257))+[317,1021,2047,2048,65535,65536,1000003,
                                 (1<<40)+7919,(1<<63)-25,(1<<120)+32769]
    for k in targets:
        stats,names,down=construct(k)
        check(ideals_direct(down)==k,"ideal count failed for "+str(k))
        if k<=2048:
            check(mis_direct(down)==k,"maximal independent set count failed for "+str(k))
    print("Order and ideal counts checked for",len(targets),"targets.")
    print("Direct maximal independent set counts checked for",sum(k<=2048 for k in targets),"graphs.")
    print("PASS")

def main():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('k',nargs='?',type=int)
    arg.add_argument('--output',type=Path,help='write a new graph file, leaving any existing file untouched')
    arg.add_argument('--check',action='store_true',help='also count directly from the generated order')
    arg.add_argument('--test',action='store_true')
    arg.add_argument('--width',type=int,help='choose a smaller square if desired for a very large target')
    args=arg.parse_args()
    if args.test:
        tests()
        return
    if args.k is None or args.k<1:
        arg.error("give a positive target, or --test")
    stats,names,down=construct(args.k,args.width)
    print(json.dumps(stats,indent=2))
    if args.check:
        check(ideals_direct(down)==args.k,"ideal count failed")
        print('Independent count from the order passed.')
    if args.output:
        obj=dict(stats=stats,point_names=names,
                 convention='Two disjoint copies of point_names. For each right vertex j, left_neighbors[j] gives its left neighbors by zero-based index.',
                 left_neighbors=[[i for i in range(len(down)) if mask>>i&1] for mask in down])
        with args.output.open('x',encoding='utf8') as f:
            json.dump(obj,f,indent=2)
            f.write('\n')
if __name__=='__main__':
    main()

