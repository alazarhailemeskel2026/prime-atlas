"""Constructive and direct elementary checks for the two Jacobi formulas.
Use beside check_ambiguous.py. Standard library only.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from check_ambiguous import jacobi as J, primefactor,rep,isqrt,gcd,witness,sieve
from functools import lru_cache
from collections import Counter
if not __debug__:raise RuntimeError('Run with assertions')
def norm(x,y):return x*x+2*y*y
def prod(C,D,E,F):return C*E-2*D*F,C*F+D*E
@lru_cache(maxsize=262144)
def pair(a,s):
    if a==1:return (1,0)
    for D in range(1,isqrt(a//2)+1):
        c=isqrt(a-2*D*D)
        if norm(c,D)!=a:continue
        if s is None or (c-D*s)%a==0:return c,D
        if (c+D*s)%a==0:return -c,D
    raise ValueError((a,s))
def fe(q,a,A,B,s):
    C,D=pair(a,s%a);b=q//a
    assert (A*C+2*B*D)%a==0 and (B*C-A*D)%a==0
    R,S=(A*C+2*B*D)//a,(B*C-A*D)//a
    assert (A,B)==prod(C,D,R,S) and norm(R,S)==b
    T=J(C+D*s,q)
    assert T==J(2*C,a)*J(C+D*s,b)
    if min(a,b)>1:
        assert J(D,a)*J(S,b)==1
        assert J(B,q)==1 and (A*D-B*C)%a==0 and (C*S+D*R)==B
        assert (S*(C+D*s)-B)%b==0
    assert T==J(2*A,a)
    return C,D,T
def explicit(q,a,A,B,s,C,D):
    b=q//a
    y=C*D if D else 1
    x=2*b*y*y-1;z=2*C*y
    E=C*(1+2*b*y*y);F=-D*x
    if a==1:
        assert C==1 and D==0
        x,z=2*q-1-2*q*q,2
        E,F=x+2,2*q
    u=a*x*x+2*b*z*z
    assert g_any(x,z,E,F,q,u) and norm(E,F)==u and u>1
    assert (E+F*s-C-D*s)%q==0
    assert J(A+B*E*pow(F,-1,u),u)==J(E+F*s,q)
    return u
def g_any(x,z,E,F,q,u):
    return gcd(E,F)==gcd(x,z)==gcd(u,2*q)==1
def rotation(q,s,a,u,M,N,X,Y,stats):
    assert norm(M,N)==X*X+2*q*Y*Y==a*u and gcd(X,Y)==1
    assert gcd(M+N*s,q)==1
    # r contains the full prime powers of q supported on gcd(M+X,q).
    r=gcd(M+X,q)
    if r>1:stats['common divisor']+=1
    if r%3==0:stats['common factor 3']+=1
    if r==q:stats['full modulus in common']+=1
    while gcd(r,q//r)>1:
        r*=gcd(r,q//r)
        stats['prime power enlargement']+=1
    v=(q//r)*u
    L=norm(r,v)
    assert gcd(r,v)==gcd(L,q*u)==1
    P,Q=prod(r,v,r,v)
    m,n=prod(M,N,P,Q);x=X*L;y=Y*L
    assert M*m+2*N*n==a*u*P
    assert norm(m,n)==x*x+2*q*y*y
    assert gcd(m+x,q)==1 and gcd(m,n,x,y)==1
    assert ((m+n*s+x)**2-2*(m+x)*(m+n*s))%q==0
    assert J(M+N*s,q)==J(m+n*s,q)==J(m+x,q)==1
def run(lim):
    st=Counter();ps=sieve(max(5000000,lim*220))
    for q in range(9,lim+1,8):
        fs=list(primefactor(q))
        if len(fs)!=len(set(fs))or any(p%8 not in (1,3)for p in fs):continue
        for A,B in rep(q):
            s=(A*pow(B,-1,q))%q
            assert (s*s+2)%q==0
            for mask in range(1<<len(fs)):
                a=1
                for j,r in enumerate(fs):
                    if mask>>j&1:a*=r
                b=q//a
                C,D,T=fe(q,a,A,B,s)
                U=explicit(q,a,A,B,s,C,D)
                st['largest auxiliary']=max(st['largest auxiliary'],U)
                x,y,p=witness(a,2*b,ps)
                E,F0=pair(p,None)
                for F in (F0,-F0):
                    assert p==norm(E,F)
                    M,N=prod(C,D,E,F)
                    rotation(q,s,a,p,M,N,a*x,y,st)
                    assert J(A+B*E*pow(F,-1,p),p)==J(E+F*s,q)==T
                    st['prime tests']+=1
                st['auxiliary tests']+=1
    print('Through',lim,dict(st))
    print('PASS. Both norms, primitivity, both signs, the rotation and the predicted values agree.')
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 50000)
