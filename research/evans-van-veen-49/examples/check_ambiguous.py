"""Test Evans and Van Veen's Conjecture 4.9 from its definition at a
represented prime. Also test the ramified-prime formula without the B rule.
Standard Python 3.10+ with assertions enabled. No external data.
"""
from math import isqrt,gcd
from itertools import product
import sys,json
if not __debug__: raise RuntimeError("Run with assertions enabled")

def jacobi(a,n):
    n=abs(n)
    assert n%2
    z=1
    while True:
        a%=n
        if not a:return z if n==1 else 0
        while not (a&1):
            if n%8 in (3,5):z=-z
            a//=2
        if n%4==a%4==3:z=-z
        a,n=n,a

def sieve(limit):
    table=bytearray([1])*(limit+1)
    table[:2]=bytes(2)
    for p in range(2,isqrt(limit)+1):
        if table[p]:table[p*p::p]=bytes((limit-p*p)//p+1)
    return table

def primefactor(n):
    i=3
    while i*i<=n:
        if n%i==0:
            yield i;n//=i
        else:i+=2
    if n>1:yield n

def rep(q):
    for b in range(2,isqrt(q//2)+1,2):
        a=isqrt(q-2*b*b)
        if a*a+2*b*b!=q:continue
        if (a+b)%4!=1:a=-a
        assert (a+b)%4==1 and gcd(a,b)==1
        yield a,b

def witness(a,c,sieve):
    # Test diagonal form representatives. x is odd so p is odd.
    # Only one witness is needed for each q and unordered pair.
    for r in range(1,250,2):
        for y in range(1,1+r//2+1):
            for u,v in ((r,y),(2*y-1,(r+1)//2)):
                n=a*u*u+c*v*v
                if n>=len(sieve) or not sieve[n] or gcd(n,a*c)>1:continue
                assert n%8 in (1,3) and pow((a*c)//2,(n-1)//2,n)==1
                return u,v,n
    raise ValueError(('Larger sieve required',a,c))

def root_minus_two(p):
    # Find a square root via a Sylow-2 correction, not the integers A,B.
    assert p%8 in (1,3)
    t=p-1;e=0
    while t%2==0:t//=2;e+=1
    if e==1:return pow(-2,(p+1)//4,p)
    z=2
    while pow(z,p//2,p)!=p-1:z+=1
    b=pow(-2,t,p);a=pow(-2,(t+1)//2,p);c=pow(z,t,p)
    while b!=1:
        j=1;w=b*b%p
        while w!=1:w=w*w%p;j+=1
        assert j<e
        v=pow(c,1<<(e-j-1),p)
        a=a*v%p;c=v*v%p;b=b*c%p;e=j
    return a

def direct(A,B,p,s):
    assert (s*s+2)%p==0
    l,r=pow(A+B*s,p//2,p),pow(A-B*s,p//2,p)
    assert l==r and l in (1,p-1)
    return 1 if l==1 else -1

def run(limit):
    assert 33<=limit<=1000000
    pr=sieve(max(5000000,limit*220))
    n=nr=nt=ne=nm=fail=minus=0
    example=None;top=0
    for q in range(9,limit+1,8):
        f=list(primefactor(q))
        if len(set(f))<len(f) or any(l%8 not in (1,3) for l in f):continue
        assert all(pr[l]for l in f)
        n+=1
        choices=list(rep(q))
        assert len(choices)==1<<(len(f)-1)
        nr+=len(choices)
        mixed=any(l%8==3 for l in f)
        assert not mixed or any(B%4==2 for A,B in choices)
        for mask in range(1<<len(f)):
            a=1
            for j,l in enumerate(f):
                if mask>>j&1:a*=l
            c=2*q//a
            x,y,p=witness(a,c,pr);top=max(p,top)
            s=root_minus_two(p)
            nt+=1
            for A,B in choices:
                l=direct(A,B,p,s)
                r=jacobi(2*A,a)
                assert l==r
                ne+=1
                if not mixed or B%4==2:
                    assert l==jacobi(a,A)==jacobi(c,A)
                    nm+=1
                    if l<0:minus+=1
                elif l!=jacobi(a,A):
                    fail+=1
                    if example is None:example=dict(q=q,A=A,B=B,a=a,c=c,x=x,y=y,p=p,J=l,shortcut=jacobi(a,A))
    print(json.dumps(dict(limit=limit,q_values=n,representations=nr,diagonal_forms=nt,
          all_tests=ne,normalized_tests=nm,normalized_negative=minus,uncorrected_failures=fail,
          largest_prime_test=top,first_extra_case=example)))
    assert direct(-5,2,83,root_minus_two(83))==-1
    assert direct(1,4,97,17)==-1 and jacobi(3,1)==1
    print("PASS. Formula matched both roots at every tested prime.")
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 50000)
