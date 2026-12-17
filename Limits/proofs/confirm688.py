"""Independent rational replay of the certificate using binomial counts."""

from collections import Counter
from fractions import Fraction
from itertools import product, combinations_with_replacement as multisets
from math import comb
from pathlib import Path
import json
import sys

if not __debug__:
    raise SystemExit("Run without optimizations.")

D = (2, 4, 6, 8, 10)
shells = (6, 8, 10, 12, 14)
pairs = list(multisets(D, 2))


def overlap(a, r):
    """Number of r-subsets at distance <=4 from a fixed a-subset."""
    return sum(comb(a, j) * comb(15-a, r-j)
               for j in range(max(0, r+a-15), min(a, r)+1) if a+r-2*j <= 4)


def triple(a, b, c):
    """Partition coordinates by which center disagrees with the majority."""
    x, y, z = ((a+b-c)//2, (a-b+c)//2, (b+c-a)//2)
    w = 15-x-y-z
    if min(x, y, z, w)<0:
        return None
    total = 0
    for h, j, k, l in product(*(range(t+1) for t in (x,y,z,w))):
        s = h+j+k+l
        if (s+x)%2 == 0 and s+max(x-2*h, y-2*j, z-2*k) <= 4:
            total += comb(x,h)*comb(y,j)*comb(z,k)*comb(w,l)
    return total


def profiles(k, s):
    if k == 1:
        yield (s,)
    else:
        for i in range(s+1):
            for rest in profiles(k-1, s-i):
                yield (i,)+rest


def test_set(radii, cap=688):
    target = sum(comb(15, t) for t in radii)-cap
    coeff = [sum(overlap(a,t) for t in radii) for a in range(2,16,2)]
    return target, coeff[:4]+[max(coeff[4:])]


def replay(path):
    obj = json.loads(Path(path).read_text(encoding='utf8'))
    s = obj['scale']
    f = obj['factor']
    t = obj['slope']
    assert all(type(v) == int and v > 0 for v in [s,f,t])
    L = {(a,b,c):obj['L'][f'{a},{b}'][i] for a,b in pairs for i,c in enumerate(D)}
    T = {k:triple(*k) for k in L}
    for k in L:
        if T[k] is None:
            assert L[k] is None
        else:
            assert type(L[k]) == int
            if 10 in k:
                assert T[k] == 0
    for a,b,c in multisets(D,3):
        if T[a,b,c] is not None:
            assert L[a,b,c]+L[a,c,b]+L[b,c,a] == 0
    P = {a:sum(overlap(a,r) for r in (0,2,4)) for a in D}
    assert list(P.values()) == [756,426,210,70,0]
    Q = {d:4-d//2 for d in D}
    table = {}
    for row, vals in obj['B'].items():
        g = int(row)
        assert len(vals) == 4 and all(type(v) == int for v in vals)
        B = dict(zip(D, vals+[0]))
        edge = {a:int(min(P[a]*(Fraction(2*s,m)+(m-2)*B[a]) for m in range(2,17))//1) for a in D}
        h = {a:Fraction(f*s*(t-g),t)*(Fraction(1,15)-Fraction(Q[a],t)) for a in D}
        cost = {(a,b):min(L[a,b,c]-(B[a]+B[b])*T[a,b,c]-(Q[a]+Q[b])*h[c]
                          for c in D if T[a,b,c] is not None) for a,b in pairs}
        table[g] = ([edge[a]-Q[a]*h[a] for a in D],cost)
    cuts = {}
    for flags in product([0,1],repeat=5):
        radii = tuple(r for r,x in zip(shells,flags) if x)
        if radii and (f != 52 or radii in ((6,),(8,10))):
            cuts[radii] = test_set(radii)
    minima = {}
    holes = Counter()
    admission = 0
    strict = []
    exclusions = []
    for n in profiles(5,15):
        g = sum(v*q for v,q in zip(n,Q.values()))
        fail = tuple(r for r,(b,weights) in cuts.items() if sum(v*j for v,j in zip(n,weights))<b)
        if not fail:
            assert g <= t and g in table
            admission += 1
        if g not in table:
            exclusions.append(fail)
            continue
        z = dict(zip(D,n))
        edge, cost = table[g]
        value = sum(i*j for i,j in zip(n,edge))-4*f*s*Fraction(g*g,t*t)-980*s
        for (a,b),v in cost.items():
            m = comb(z[a],2) if a==b else z[a]*z[b]
            value += m*v
        if not fail:
            if z[8] == 15:
                assert value == 0
            else:
                assert value>0
                strict.append((value,n))
            minima[g] = min(value, minima.get(g,value))
            holes[g] += 1
        elif value <= 0:
            exclusions.append(fail)
    print('Number admitted:',admission)
    print('Minimum strict slack:',min(strict),'in units of 1/',s)
    print('Minimum by delta, scaled units:',[(g,str(v)) for g,v in sorted(minima.items())])
    selected = []
    while exclusions:
        counts = Counter(k for pattern in exclusions for k in pattern)
        test, _ = counts.most_common(1)[0]
        exclusions = [e for e in exclusions if test not in e]
        selected.append((test,cuts[test]))
    print('Sufficient shell tests:',selected)


if __name__ == '__main__':
    replay(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('dual2.json'))
