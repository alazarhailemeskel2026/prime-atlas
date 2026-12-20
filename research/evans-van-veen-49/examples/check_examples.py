"""The numerical examples in the note. Python >=3.10, standard library only.
For these small inputs, literally list the nonzero squares at each prime.
"""
from math import gcd, isqrt
if not __debug__:raise RuntimeError('Do not use -O')
def primes(n):
    assert n>0 and n%2==1
    for x in range(3,isqrt(n)+1,2):
        while n%x==0:
            yield x
            n//=x
    if n>1:yield n
def sym(x,n):
    v=1
    for p in primes(n):
        if x%p==0:return 0
        if not any((t*t-x)%p==0 for t in range(1,p)):v=-v
    return v
def verify(r,c,A,B,x,y,E,F,expected):
    q=A*A+2*B*B
    assert q==r*c//2 and r*c==2*q and q>1 and q%8==1
    assert gcd(A,B)==gcd(x,y)==gcd(E,F)==1
    assert all(p%8 in (1,3) for p in primes(q))
    assert len(set(primes(q)))==len(list(primes(q)))
    u=r*x*x+c*y*y
    assert u>1 and u==E*E+2*F*F and u%2 and gcd(q,u)==1
    for p in primes(u):assert sym(p,q)==sym(-2,p)==1
    z=(E*pow(F,-1,u))%u
    assert (z**2+2)%u==0
    n=(A+B*z)%u
    assert sym(n,u)==expected
    adj=sym(r,abs(A))
    assert adj==sym(c,abs(A))
    print(f'q={q:2d} form=({r},0,{c}) (A,B)=({A},{B}) u={u:4d} z={z:3d} symbol=({n}/{u})={expected:+d} coefficient={adj:+d}')
    return u,adj
assert verify(2,33,-5,2,5,1,9,1,-1)==(83,-1)
assert verify(3,22,-5,2,21,2,-23,-21,-1)==(1411,-1)
assert 1411==17*83 and (-23-21*14)%33==13 and sym(13,33)==-1
assert verify(1,66,-5,2,-1,1,7,3,1)==(67,1)
q,u,M,N,X,Y,s=33,67,7,3,-1,1,14
assert (s*s+2)%q==0 and M*M+2*N*N==X*X+2*q*Y*Y==u
d=gcd(q,M+X)
v=q//d*u
T=d*d+2*v*v
m=M*(d*d-2*v*v)-4*N*d*v
n=N*(d*d-2*v*v)+2*M*d*v
assert d==3 and v==737 and gcd(T,q*u)==1
assert m*m+2*n*n==(T*X)**2+2*q*(T*Y)**2
assert (m+T*X)%q==32 and sym(M+X,q)==0
assert sym(M+N*s,q)==sym(m+n*s,q)==sym(m+T*X,q)==1
print('Example 4.1 before and after the change',M+X,(m+T*X)%q,'modulo',q)
assert verify(1,34,-3,-2,3,1,5,3,-1)==(43,1)
assert verify(1,34,-3,-2,1,2,3,8,1)==(137,1)
assert verify(3,22,1,4,5,1,5,6,-1)==(97,1)
assert verify(3,22,-5,2,5,1,5,6,-1)==(97,-1)
print('PASS. The three examples and both failures of normalization agree.')
