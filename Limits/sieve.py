"""Exact prime witnesses. Python 3.10+, standard library only.

Every composite in an interval [p,p+88] has a prime divisor at most
isqrt(p+88). Mark all multiples in the interval, starting at q*q.
The divisor primes themselves come from a segmented Eratosthenes sieve.
"""
from math import isqrt
from pathlib import Path
import sys

SITES = (4,12,22,28,34,42,48,60,64,70,72,78,82,88)
K = 1 << len(SITES)


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def segment(lo, hi, divisors):
    """Flags of primes between lo and hi, inclusive. Requires lo >=2."""
    good = bytearray(b'\1') * (hi-lo+1)
    for q in divisors:
        if q*q > hi:
            break
        first=max(q*q,lo+(-lo)%q)
        if first<=hi:
            good[first-lo::q]=bytes(1+(hi-first)//q)
    return good


def simple(limit):
    flags = bytearray(b'\1') * (limit+1)
    for q in range(2, isqrt(limit)+1):
        if flags[q]:
            flags[q*q::q]=bytes(1+(limit-q*q)//q)
    return [q for q in range(2,limit+1) if flags[q]]


def prove(data):
    check(len(set(data))==len(data)==K, "need 16,384 distinct anchors")
    check(all(1000<p<2**56-88 and p%210==109 for p in data), "range or residue")
    limits=[isqrt(p+88) for p in data]
    order=sorted(range(K),key=limits.__getitem__,reverse=True)
    stop=max(limits)
    step=1<<18
    base=simple(isqrt(stop))
    rows=[bytearray(b'\1')*89 for _ in data]
    divisor_count=0
    for lo in range(2,stop+1,step):
        hi=min(stop,lo+step-1)
        flags=segment(lo,hi,base)
        primes=[lo+j for j,b in enumerate(flags) if b]
        divisor_count+=len(primes)
        for i in order:
            limit=limits[i]
            if limit < lo:
                break
            row, p = rows[i],data[i]
            if lo==2:
                row[:] = segment(p,p+88,primes)
            else:
                # q > 88, and all p in this file have p+88 < (p+1)^2.
                # For the chosen large q, p >= q^2 - 88 > q, so a
                # multiple here is necessarily composite, even below q^2.
                for q in primes:
                    if q>limit:
                        break
                    s=(-p)%q
                    if s<=88:
                        row[s]=0
    total=0
    for mask,row in enumerate(rows):
        hits=[i for i,b in enumerate(row) if b]
        want=[0]+[s for j,s in enumerate(SITES) if mask>>j&1]
        check(hits==want, (mask,data[mask],hits,want))
        total+=len(hits)
    check(total==131072, "unexpected sum")
    print(f"PASS. {K:,} disjoint intervals. {89*K:,} sites. {total:,} primes.")
    print(f"All {divisor_count:,} divisor primes up to {stop:,} considered as needed.")
    print("Smallest and largest anchor:",min(data),max(data))


if __name__=="__main__":
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("anchors.txt")
    prove([int(s) for s in path.read_text(encoding="ascii").splitlines()])
