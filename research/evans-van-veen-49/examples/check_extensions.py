"""Elementary checks beyond the assumptions of Conjecture 4.9.
Standard library only. Run with check_elementary.py and check_ambiguous.py.
Signs use signed A,B. Check both parities of y on the same form.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from check_elementary import prod,norm,rotation,J,primefactor,fe,g_any,isqrt,gcd,Counter
if not __debug__:raise RuntimeError("Turn on assertions.")

def witness(a,b,s,C,D,e):
    """Produce y of parity e, with b|y and y=s mod a."""
    q=a*b
    y=b*((s*pow(b,-1,a))%a)
    y+=q*((e-y)%2)
    if y==0:y=2*q
    assert y%2==e and y%b==0 and (s-y)%a==0 and gcd(y,a)==1
    X=((q-1)//2)*y*y-1
    assert X%a==0 and X%4==3
    x=X//a
    P,Q=prod(C,D,X+2,y)
    assert P%a==Q%a==0
    E,F=P//a,Q//a
    u=a*x*x+2*b*y*y
    assert prod(C,-D,E,F)==(X+2,y) and norm(E,F)==u
    assert u>1 and g_any(x,y,E,F,q,u)
    return u,x,y,E,F
def run(limit=50000):
    st=Counter()
    for q in range(9,limit+1,8):
        factors=Counter(primefactor(q))
        if any(p%8 not in (1,3) for p in factors):continue
        sf=all(k==1 for k in factors.values())
        if sf:continue
        ds=[1]
        for p,k in factors.items():ds+=[a*p**k for a in ds]
        for B0 in range(2,isqrt(q//2)+1,2):
            A0=isqrt(q-2*B0*B0)
            if norm(A0,B0)!=q or gcd(A0,B0)!=1:continue
            for B in (B0,-B0):
                A=A0 if (A0+B)%4==1 else -A0
                s=(A*pow(B,-1,q))%q
                assert (s*s+2)%q==0
                for a in ds:
                    b=q//a
                    C,D,T=fe(q,a,A,B,s)
                    signs=[]
                    for e in (0,1):
                        u,x,y,E,F=witness(a,b,s,C,D,e)
                        assert J(-1,u)==J(-1,a)*(-1)**e
                        for f in (F,-F):
                            M,N=prod(C,D,E,f)
                            rotation(q,s,a,u,M,N,a*x,y,st)
                            z=E*pow(f,-1,u)%u
                            assert J(A+B*z,u)==J(E+f*s,q)==T
                            assert J(-A-B*z,u)==J(-1,u)*T==J(-2*A,a)*(-1)**e
                            st['evaluations']+=2
                        signs.append(J(-A-B*z,u))
                        st['witnesses']+=1
                    assert sorted(signs)==[-1,1]
                    st['pairs']+=1
                    if isqrt(q)**2==q:st['square modulus pairs']+=1
                    if st['pairs']<=2:
                        print('Example',q,A,B,a,b,C,D,'predicted',T)
                        for e in (0,1):print(' parity',e,'u,x,y,E,F',*witness(a,b,s,C,D,e),'unnormalized',signs[e])
    print('Repeated prime moduli through',limit,dict(st))
    print('PASS. Without A+B=1 mod 4 the sign differs from (2A/a) exactly at odd y.')
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 50000)
