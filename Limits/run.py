"""Recheck the finite numerical claims in The limit of four bits. Python >= 3.10."""
from pathlib import Path
from math import comb
import subprocess
import sys
from collections import Counter
if not __debug__: raise RuntimeError('Run Python without -O')
here=Path(__file__).resolve().parent

def check(folder,*argv):
    runner=[sys.executable, '-B'] if argv[0].endswith('.py') else ['node']
    print('\nChecking',*argv,flush=True)
    subprocess.run(runner+list(argv),cwd=here/folder,check=True)

def histogram(code):
    return Counter(min((x^y).bit_count() for y in code) for x in range(16384))

def examples():
    C=[sum(((m&v).bit_count()&1)<<(v-1) for v in range(1,15)) for m in range(16)]
    H=histogram(C)
    assert H==Counter(dict(enumerate((16,224,1456,5824,8176,672,16))))
    assert sum(d*k for d,k in H.items())==56_768
    assert H[5]+H[6]==688 and sum(H.values())==16384
    print('Simplex',sorted(H.items()))
    rows=[1409,2818,5636,11272,6288,12576,8896,174,348,569,1138,2149,4171,8215]
    u=lambda i,j: int((j-i)%7==0)
    v=lambda i,j: int((j-i)%7 in (0,1,3))
    design=[[u(i,j) for j in range(7)]+[v(i,j) for j in range(7)] for i in range(7)]
    design+=[[1-v(j,i) for j in range(7)]+[u(j,i) for j in range(7)] for i in range(7)]
    assert [sum(x<<j for j,x in enumerate(row)) for row in design]==rows
    H=histogram(rows+[16383-v for v in rows])
    assert H==Counter(dict(enumerate((28,392,2548,8652,4764))))
    print('Cover',sorted(H.items()))
    assert sum((i-4)*comb(14,i) for i in range(4))+1==-591
    assert 14*256-887==2697 and 14*256==3584
    for n,size in ((14,1471),(13,1093),(12,794)):
        assert sum(comb(n,j) for j in range(5))==size
    for size,B,goal in ((1471,13,110),(1093,101,725)):
        assert size**B > goal*1024**B > 7*B*1024**B
        assert size*B > 1024*(B+1)
    print('Batch thresholds and parity sum checked.')

if __name__=='__main__':
    examples()
    for argv in [('verify2.py',),('confirm688.py','dual2.json'),('check128.cjs',),
                 ('confirm128.py','cert128.json'),('S128Compare.py','cert128.json')]:
        check('proofs',*argv)
    for script in ('access-check.cjs','round-check.cjs'):
        check('protocols',script,*(['--all'] if '--all' in sys.argv else []))
    print('All independent checks passed. Run sieve.py and build.py separately.')
