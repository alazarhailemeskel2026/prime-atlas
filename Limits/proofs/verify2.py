"""Validate every inequality of the fourteen-bit lower bound with integers.
Run with Python 3.10 or later. No numerical optimizer or third-party package.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import json

if not __debug__: raise SystemExit("Use Python without -O.")
D=(2,4,6,8,10)
pairs=tuple(combinations_with_replacement(D,2))
q={a:(8-a)//2 for a in D}
words=[x for x in range(1<<15) if x.bit_count()%2==0]
cap=[x for x in words if x.bit_count()<=4]
assert len(words)==16384 and len(cap)==1471

def feasible(a,b,c):
    return 2*max(a,b,c)<=a+b+c<=30

def shells(d):
    y=(1<<d)-1
    return Counter((x^y).bit_count() for x in cap)

def triple(a,b,c):
    common=(a+b-c)//2
    y=(1<<a)-1
    z=((1<<common)-1)|(((1<<(b-common))-1)<<a)
    assert y.bit_count()==a and z.bit_count()==b and (y^z).bit_count()==c
    return sum((x^y).bit_count()<=4 and (x^z).bit_count()<=4 for x in cap)

S={a:shells(a) for a in range(2,15,2)}
P={a:sum(S[a][i] for i in (0,2,4)) for a in D}
assert tuple(P.values())==(756,426,210,70,0)
T={(a,b,c):triple(a,b,c) for a,b in pairs for c in D if feasible(a,b,c)}

# For a union of distant shells, bound one center's contribution
# using its distance type. Type 10 represents all of 10, 12 and 14.
weights=Counter(x.bit_count() for x in words)
tests=[]
for k in range(1,6):
    for J in combinations((6,8,10,12,14),k):
        capacities={a:sum(S[a][j] for j in J) for a in S}
        capacities[10]=max(capacities[a] for a in (10,12,14))
        if J not in ((6,), (8,10)):continue
        tests.append((sum(weights[j] for j in J)-688,capacities))

def profiles():
    for u,v,w,r in combinations(range(19),4):
        n=dict(zip(D,(u,v-u-1,w-v-1,r-w-1,18-r)))
        assert sum(n.values())==15 and min(n.values())>=0
        yield n

def check(cert,show=True):
    M=cert['scale']
    assert type(M)==int and M>0 and M%1200==0
    assert cert['slope']==20 and cert['factor']==52
    L={(a,b,c):cert['L'][f'{a},{b}'][i] for a,b in pairs for i,c in enumerate(D)}
    for e,v in L.items():
        assert (type(v)==int) if feasible(*e) else (v is None)
    for a,b,c in combinations_with_replacement(D,3):
        if not feasible(a,b,c):continue
        assert L[a,b,c]+L[a,c,b]+L[b,c,a]==0
        assert T[a,b,c]==T[a,c,b]==T[b,c,a]

    # With z=1-delta/20 and h_c=1/15-q_c/20, K[c] = 52 M z h_c.
    table={}
    for delta in range(-9,19):
        B=dict(zip(D,cert['B'][str(delta)]+[0]))
        assert len(B)==5 and B[10]==0 and all(type(x)==int for x in B.values())
        A={a:min(P[a]*(2*M+m*(m-2)*B[a])//m for m in range(2,17)) for a in D}
        K={a:52*(M//1200)*(20-delta)*(4-3*q[a]) for a in D}
        W={(a,b):min(L[a,b,c]-(B[a]+B[b])*T[a,b,c]-(q[a]+q[b])*K[c]
                     for c in D if (a,b,c) in T) for a,b in pairs}
        table[delta]=(A,K,W)

    total=0;admitted=0;gaps=[]
    for n in profiles():
        total+=1
        if any(sum(n[a]*v[a] for a in D)<b for b,v in tests):continue
        admitted+=1
        delta=sum(n[a]*q[a] for a in D)
        assert -9<=delta<=18
        A,K,W=table[delta]
        value=sum(n[a]*(A[a]-q[a]*K[a]) for a in D)
        value+=sum((n[a]*(n[b]-(a==b))//(1+(a==b)))*W[a,b] for a,b in pairs)
        value-=52*(M//100)*delta**2
        gap=value-980*M
        if n[8]==15:assert gap==0
        else:
            assert gap>0,(n,gap)
            gaps.append((gap,tuple(n.values())))
    print(total,admitted,len(gaps))
    if show:
        print(f"Verified {len(T)} triangle entries and {total} profiles.")
        print(f"Shell test admits {admitted}. Equality only at (0,0,0,15,0).")
        print(f"Minimum strict margin {min(gaps)[0]}/{M} at {min(gaps)[1]}.")
        print("At least 688 holes. Equality requires every distance to equal eight.")
    return min(gaps)

if __name__=='__main__':
    check(json.loads(Path(__file__).with_name('dual2.json').read_text()))

