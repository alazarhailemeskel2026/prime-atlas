"""Optional, independent comparison of the two profile tests for seventeen centers.

Usage: python -B S128Compare.py path/to/cert128.json
This checks descriptive counts in S128Notes.md. The Lean proof imports no files from Python.
"""
import json
import sys
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without disabling assertions.")
if len(sys.argv) != 2:
    raise SystemExit("Please supply the path to cert128.json.")
cert = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
assert [cert[k] for k in ("centers", "hypothesis", "scale", "slope", "tangent", "lambdaGram")] == [
    17, 127, 15_488_000, 22, 15, 1_616_000
]


def compositions(total, parts):
    if parts == 1:
        yield (total,)
    else:
        for i in range(total + 1):
            for rest in compositions(total - i, parts - 1):
                yield (i,) + rest


def mask(n):
    return (1 << n) - 1


full = tuple(range(2, 16, 2))
types = full[:5]
pairs = tuple(combinations_with_replacement(types, 2))
ball = [w for w in range(1 << 15) if w.bit_count() in (0, 2, 4)]
six = [w for w in range(1 << 15) if w.bit_count() == 6]
shell = {d: Counter((mask(d) ^ w).bit_count() for w in ball) for d in full}
P = {d: sum(shell[d][r] for r in (0, 2, 4)) for d in types}
assert tuple(P.values()) == (756, 426, 210, 70, 0)
T, F, L = {}, {}, {}
for a, b, c in product(full, repeat=3):
    k = (a + b - c) // 2
    if a > b or not 0 <= k <= a or a + b - k > 15:
        continue
    u, v = mask(a), mask(k) | (mask(b - k) << a)
    assert u.bit_count() == a and v.bit_count() == b and (u ^ v).bit_count() == c
    key = tuple(min(10, d) for d in (a, b, c))
    triple = sum((u ^ x).bit_count() <= 4 and (v ^ x).bit_count() <= 4 for x in ball)
    assert T.setdefault(key, triple) == triple
    count = sum((u ^ x).bit_count() <= 4 and (v ^ x).bit_count() <= 4 for x in six)
    F[key] = min(F.get(key, count), count)
for a, b, c in T:
    L[a, b, c] = cert["L"][f"{a},{b}"][c // 2 - 1]
assert len(T) == len(F) == 58
M = cert["scale"]
q = {a: 4 - a // 2 for a in types}


def degree(r):
    a, b, c, d, e = r
    return 3*a + 2*b + c - e


def slack6(r):
    a, b, c, d, e = r
    return 715*(a + b) + 595*c + 420*d + 210*e - 4878


def slack8(r):
    _, b, c, d, e = r
    return 330*b + 540*c + 645*(d + e) - 6308


def formal_test(r):
    _, b, c, d, e = r
    x = slack8(r)
    y = 126*c + 301*d + 1001*e - 2876
    z = 9311 - 330*b - 666*c - 946*d - 1146*e
    return (slack6(r) >= 0 and 35*d + 455*e >= 328 and x >= 0 and y >= 0
            and z <= 75 * (x // 150) and z <= 75 * (y // 275) and x >= 36*(d - 3))


def formal_energy(r):
    x, e, g = slack8(r), r[-1], degree(r)
    p = min(2*e, x // 150, (x + 345*e) // 495)
    return max(-3 - 2*g, 4, g, 2*g - 4 - p, 4*g - 27 - 3*p)


@cache
def row(g):
    B = dict(zip(types, cert["B"][str(g)] + [0]))
    U = dict(zip(types, cert["U"][str(g)]))
    J = cert["J"][str(g)]
    K = {a: 101_000 * (22 - g) * (22 - 16*q[a]) for a in types}
    A = {a: min(P[a] * (2*M + m*(m - 2)*B[a]) // m for m in range(2, 18)) for a in types}
    W = {(a, b): min(L[a, b, c] - (B[a] + B[b])*T[a, b, c] - (q[a] + q[b])*K[c]
                     - J*q[c] + (U[a] + U[b])*F[a, b, c]
                     for c in types if (a, b, c) in T) for a, b in pairs}
    return A, B, J, U, K, W


def margin(r, energy):
    g, n = degree(r), dict(zip(types, r))
    A, _, J, U, K, W = row(g)
    single = sum(n[a]*(A[a] - q[a]*K[a] - U[a]*slack6(r)) for a in types)
    pair = sum((comb(n[a], 2) if a == b else n[a]*n[b])*W[a, b] for a, b in pairs)
    h = 22 - g
    return (17*(single + pair + J*(energy - g))
            - 1_616_000*(68*h*h - 2805*h + 27225) - 17500*M)


# Exhaustive seven-distance test. Maximize total distance column by column.
dist = {0: 0}
for _ in range(15):
    nxt = {}
    for n, d in dist.items():
        for t in range(17):
            nxt[n + t] = max(nxt.get(n + t, -1), d + t*(17 - t))
    dist = nxt
paper = {}
total = passed = 0
for v in compositions(16, 7):
    total += 1
    r = v[:4] + (sum(v[4:]),)
    if slack8(r) < 36*(r[3] - 3):
        continue
    deficit = sum(max(0, comb(15, k) - sum(f*shell[d][k] for f, d in zip(v, full)))
                  for k in (6, 8, 10, 12, 14))
    if deficit > 127:
        continue
    passed += 1
    N = sum(f*d for f, d in zip(v, full))
    E = 544 - dist[N] // 2 + v[5] + 2*v[6]
    paper[r] = min(E, paper.get(r, E))
profiles = list(compositions(16, 5))
formal = {r: formal_energy(r) for r in profiles if formal_test(r)}
assert (total, passed, len(paper), len(profiles), len(formal)) == (74613, 23813, 2426, 4845, 2439)
assert all(formal[r] == value for r, value in paper.items())
print(f"Seven distances: {total} tested, {passed} retained, {len(paper)} after clipping.")
print(f"Five counts: {len(profiles)} tested, {len(formal)} retained, {len(formal)-len(paper)} additional.")
print("All common profiles have identical energy values.")
for name, table in (("Seven distances", paper), ("Five counts", formal)):
    assert (min(map(degree, table)), max(map(degree, table))) == (-8, 19)
    minimum = min((margin(r, E), r) for r, E in table.items())
    assert minimum == (19_474_480, (0, 0, 14, 0, 2))
    print(f"{name}: minimum {minimum[0]} at {minimum[1]}.")

