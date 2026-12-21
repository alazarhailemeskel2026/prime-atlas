"""Reproduce the public finite examples with Python 3.10+ and no third-party packages."""
from pathlib import Path
from math import isqrt
import csv, json, re, hashlib, sys
ROOT = Path(__file__).resolve().parent
OFFSETS = (4,12,22,28,34,42,48,60,64,70,72,78,82,88,90,100)
BASES = (2,3,5,7,11,13,17,19,23,29,31,37)

def require(ok, message):
    if not ok:
        raise ValueError(message)

def prime(n):
    # Sorenson and Webster, Strong pseudoprimes to twelve prime bases, Theorem 1.1.
    # Every composite below the bound fails at least one of the following tests.
    require(0 <= n < 318665857834031151167461, 'Outside the certified range')
    if n < 2:
        return False
    for a in BASES:
        if n % a == 0:
            return n == a
    d, s = n-1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in BASES:
        x = pow(a, d, n)
        if x in (1, n-1):
            continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1:
                break
        else:
            return False
    return True

def check_windows(snapshot):
    ends = [0]*16384
    parents = [0]*32768
    seen = set()
    count = 0
    with (ROOT/'windows.tsv').open(encoding='utf8', newline='') as f:
        rows = csv.reader(f,delimiter='\t')
        require(next(rows) == ['pattern','starting_prime'],'Header')
        for word, raw in rows:
            require(re.fullmatch('[01]{16}',word),'Invalid pattern')
            index = int(word[::-1], 2)
            p = int(raw)
            require(index not in seen and p%210==109 and prime(p),'Start or uniqueness '+word)
            marked = {o for o,b in zip(OFFSETS,word) if b=='1'}
            for k in range(1,101):
                require(prime(p+k) == (k in marked), f'Wrong offset at {p}+{k}')
            seen.add(index)
            ends[index%16384]+=1
            parents[index%32768]+=1
            count+=1
    report = snapshot['windows']
    require(report['offsets']==list(OFFSETS),'Offsets')
    require(count==report['total'] and min(parents)>0,'Missing 15-bit pattern or total')
    require([ends.count(i) for i in (2,3,4)]==report['classes'],'Distribution')
    print(f'{count:,} distinct patterns. {101*count:,} integer positions checked.')
    print(f'{parents.count(2):,} histories of length 15 have both endings.')
    print(f'{ends.count(4):,} histories of length 14 have all four endings.')

def check_graph(g):
    # Distinct unions of neighborhoods of right-side subsets are in bijection
    # with maximal independent sets. Each union fixes the left side as its
    # complement. Take all compatible right vertices to obtain the unique closure.
    require((g['left'],g['right'],g['vertices'])==(22,23,45),'Graph size')
    cols=g['neighbors_of_right']
    require(len(cols)==23 and sum(map(len,cols))==g['edges']==54,'Graph edges')
    require(all(len(set(c))==len(c) and all(0<=j<22 for j in c) for c in cols),'Labels')
    masks=[sum(1<<j for j in c) for c in cols]
    source=(ROOT/'GraphSparse45.lean').read_text(encoding='utf8')
    archived=re.search(r'def archived : List Nat :=\s*(\[[\d,\s]+\])',source)
    require(archived and masks==json.loads(archived[1]),'Lean adjacency')
    seen=bytearray(1<<22)
    def unions(i,mask):
        if i==23:
            seen[mask]=1
            return
        unions(i+1,mask)
        unions(i+1,mask|masks[i])
    unions(0,0)
    require(sum(seen)==g['maximal_independent_sets']==1000003,'Union count')
    print('45 vertices, 54 edges, 1,000,003 maximal independent sets.')

def check_forms():
    def direct(n):
        return n>1 and all(n%d!=0 for d in range(2,isqrt(n)+1))
    require(direct(17737),'q')
    # Enumerate all positive coordinates below or at the proposed minimum.
    matches=[]
    for a,b in [(1,17737),(17737,1)]:
        for x in range(1,isqrt(21787//a)+1):
            for y in range(1,isqrt((21787-a*x*x)//(2*b))+1):
                p=a*x*x+2*b*y*y
                if direct(p):matches.append((p,a,b,x,y))
    require(matches==[(21787,17737,1,1,45)],'Minimum prime')
    print('The least represented prime is 21,787, attained at (17737, 1, 1, 45).')

def main():
    if (ROOT/'SHA256SUMS.txt').exists():
        for line in (ROOT/'SHA256SUMS.txt').read_text(encoding='utf8').splitlines():
            digest, name = line.split('  ',1)
            require(Path(name).name==name and hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest, name)
    report=json.loads((ROOT/'snapshot.json').read_text(encoding='utf8'))
    for metric in ('n','checks'):
        require(sum(s[metric] for s in report['labs'])==report['totals'][metric],'Totals')
    check_forms()
    check_graph(report['graph'])
    check_windows(report)
    print('PASS. Finite examples and aggregate bookkeeping checked.')
    print('The experiment logs and forecasting scores are descriptive snapshot data.')

if __name__=='__main__':
    main()
