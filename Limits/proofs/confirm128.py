"""Exact replay of the 128-hole certificate for 17 centers. Python 3.10+."""
from collections import Counter
from itertools import product
import sys
from itertools import combinations_with_replacement as multisets
from math import comb
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def profiles(parts,total):
    if parts == 1:
        yield (total,)
    else:
        for k in range(total+1):
            for r in profiles(parts-1,total-k):
                yield (k,)+r


def lowbits(n):
    return (1 << n)-1


def representative(a,b,c):
    k = (a+b-c)//2
    if not 0 <= k <= min(a,b) or a+b-k > 15:
        return None
    u = lowbits(a)
    v = lowbits(k) | (lowbits(b-k) << a)
    assert u.bit_count() == a and v.bit_count() == b and (u ^ v).bit_count() == c
    return u,v


def intersection(a,b,c,domain):
    w = representative(a,b,c)
    if w is None:
        return None
    u,v = w
    return sum((x ^ u).bit_count() <= 4 and (x ^ v).bit_count() <= 4 for x in domain)


def energy(g,surplus):
    need = abs(4*(g-surplus)-1)
    b,t = divmod(max(0,need-15)//2,15)
    norm = (15-t)*(2*b+1)**2 + t*(2*b+3)**2
    assert (norm+17)%8 == 0
    return surplus+(norm+17)//8


def eligible():
    E = {}
    count = 0
    admitted = 0
    for n in profiles(7,16):
        count += 1
        lower = sum(max(0,comb(15,r)-sum(k*shells[d][r] for d,k in zip(actual,n)))
                    for r in (6,8,10,12,14))
        if lower > 127:
            continue
        r = n[:4]+(sum(n[4:]),)
        upper8 = sum(k*shells[d][8] for k,d in zip(r,D))-36*max(0,r[3]-3)
        if upper8 < comb(15,8)-127:
            continue
        admitted += 1
        g = sum(q[d]*k for d,k in zip(D,r))
        b = energy(g,n[5]+2*n[6])
        E[r] = min(b,E.get(r,b))
    assert count == comb(22,6) == 74613
    print("Actual profiles:",count,"Actual admitted:",admitted,"Admissible clipped profiles:",len(E))
    return E


actual = tuple(range(2,16,2))
D = actual[:5]
q = {a:4-a//2 for a in D}
pairs = list(multisets(D,2))
ball = [x for x in range(1 << 15) if x.bit_count() in (0,2,4)]
layer8 = [x for x in range(1 << 15) if x.bit_count() == 8]
assert len(ball) == 1471 and len(layer8) == 6435
shells = {a:Counter((x ^ lowbits(a)).bit_count() for x in ball) for a in actual}
assert [shells[a][8] for a in actual] == [0,330,540,645,645,495,0]
assert [intersection(8,8,a,layer8) for a in D[:4]] == [330,195,99,36]
P = {a:sum(shells[a][k] for k in (0,2,4)) for a in D}
assert tuple(P.values()) == (756,426,210,70,0)
T = {(a,b,c):intersection(a,b,c,ball) for a,b in pairs for c in D}
path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("cert128.json")
cert = json.loads(path.read_text(encoding="utf8"))
assert [cert[k] for k in ("centers","hypothesis","slope","tangent","lambdaGram")] == [17,127,22,15,1616000]
M = cert["scale"]
assert type(M) == int and M == 15488000 and M % (32*22**2) == 0
assert 2*cert["lambdaGram"]*22**2 == 101*M
layer6 = [x for x in range(1 << 15) if x.bit_count() == 6]
assert [shells[a][6] for a in actual] == [715,715,595,420,210,0,0]
F = {}
for a,b,c in product(actual,repeat=3):
    if a>b:
        continue
    e = min(10,a),min(10,b),min(10,c)
    u = intersection(a,b,c,layer6)
    if u is None:
        continue
    assert intersection(a,b,c,ball) == T[e]
    F[e] = min(F.get(e,u),u)
assert len(F) == 58
L = {(a,b,c):cert["L"][f"{a},{b}"][j] for a,b in pairs for j,c in enumerate(D)}
for k in T:
    if T[k] is None:
        assert L[k] is None
    else:
        assert type(L[k]) == int
        if 10 in k:
            assert T[k] == 0
for a,b,c in multisets(D,3):
    if T[a,b,c] is not None:
        assert L[a,b,c]+L[a,c,b]+L[b,c,a] == 0
        assert T[a,b,c] == T[a,c,b] == T[b,c,a]

rows = {}
for g in range(-8,20):
    vals = cert["B"][str(g)]
    assert len(vals) == 4 and all(type(v) == int for v in vals)
    B = dict(zip(D,vals+[0]))
    J = cert["J"][str(g)]
    assert type(J) == int and J >= 0
    U = dict(zip(D,cert["U"][str(g)]))
    assert all(type(U[d])==int and U[d]>=0 for d in D)
    A = {a:min(P[a]*(2*M+m*(m-2)*B[a])//m for m in range(2,18)) for a in D}
    K = {a:101*(M//(32*22**2))*(22-g)*(22-16*q[a]) for a in D}
    W = {(a,b):min(L[a,b,c]-(B[a]+B[b])*T[a,b,c]-(q[a]+q[b])*K[c]-J*q[c]+(U[a]+U[b])*F[a,b,c]
                   for c in D if T[a,b,c] is not None) for a,b in pairs}
    rows[g] = A,K,W,J,U

threshold = 2*(17*len(ball)-(1 << 14)+127)
assert threshold == 17500
checks = []
for r,E in eligible().items():
    n = dict(zip(D,r))
    g = sum(q[a]*n[a] for a in D)
    assert -8 <= g <= 19
    A,K,W,J,U = rows[g]
    max6 = sum(n[a]*shells[a][6] for a in D) - comb(15,6) + 127
    assert max6 >= 0
    value = sum(n[a]*(A[a]-q[a]*K[a]-U[a]*max6) for a in D) + J*(E-g)
    value += sum((comb(n[a],2) if a == b else n[a]*n[b])*W[a,b] for a,b in pairs)
    u = 22-g
    correction = 101*(M//968)*(68*u*u-2805*u+27225)
    gap = 17*value-correction-threshold*M
    assert gap > 0,(r,gap,E)
    checks.append((gap,r))
assert len(checks) == 2426
print("Minimum scaled margin, with profile:",min(checks))
print("PASS. Any seventeen guesses miss at least 128 words at radius four.")
