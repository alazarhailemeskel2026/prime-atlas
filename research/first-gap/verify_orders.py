"""Independent test of the 6,911 explicit orders in orders.json, Python 3.10+.

Each order is counted twice using different bijective descriptions.
Only the JSON file is required. No construction or search code is imported.
"""
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json
import sys


def require(value, why):
    if not value:
        raise ValueError(why)


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b


def columns():
    # Position s of column i is one exactly if s contains element i.
    # First three columns have an 8-bit period. Higher columns alternate
    # equal-sized runs of all-zero bytes and all-one bytes.
    result = []
    for i in range(17):
        if i < 3:
            pattern = bytes([(0xaa, 0xcc, 0xf0)[i]])
        else:
            width = 1 << (i-3)
            pattern = bytes(width) + bytes([255])*width
        result.append(int.from_bytes(pattern*(16384//len(pattern)), 'little'))
    return result


def verify(path):
    raw = path.read_bytes()
    obj = json.loads(raw)
    require(obj['format'] == 'prime-atlas-ideals-v1' and obj['through'] == 6910,
            'Unexpected metadata')
    require(len(obj['orders']) == 6911, 'Incomplete list')
    col = columns()
    implies = {(i,j):~(col[i] & ~col[j]) for i in range(17) for j in range(i)}
    sizes = 0
    for k, down in enumerate(obj['orders'], 1):
        n = len(down)
        require(n <= 16 if k <= 6910 else n == 17, f'Wrong dimension at {k}')
        require(all(type(d) is int and d >> i == 1 for i,d in enumerate(down)),
                f'Bad reflexivity or labeling at {k}')
        # Check transitivity and impose every downward implication on all
        # 2^n subsets simultaneously. The diagonal is automatic.
        keep = (1 << (1 << n))-1
        sizes += 1 << n
        graph = down.copy()
        for i,d in enumerate(down):
            for j in bits(d ^ (1 << i)):
                require(down[j] & d == down[j], f'Transitivity failure at {k}')
                keep &= implies[i,j]
                graph[j] |= 1 << i
        require(keep.bit_count() == k, f'Ideal count failed at {k}')

        # Count antichains by deletion in the comparability graph.
        # graph[v] is the closed neighborhood, including v itself.
        @lru_cache(None)
        def count(remaining):
            if remaining == 0:
                return 1
            v = max(bits(remaining), key=lambda j:(graph[j] & remaining).bit_count())
            if graph[v] & remaining == 1 << v:
                return 1 << remaining.bit_count()
            return count(remaining ^ (1 << v)) + count(remaining & ~graph[v])

        require(count((1 << n)-1) == k, f'Antichain count failed at {k}')
        count.cache_clear()
    print(f'PASS. 6,911 partial orders. {sizes:,} subsets checked.')
    print('All counts 1 through 6,910 on at most 16 points, and 6,911 on 17.')
    print('Both ideal and antichain counts passed. These are upper witnesses.')
    print('SHA-256', sha256(raw).hexdigest())


if __name__ == '__main__':
    if sys.platform == "win32":
        import ctypes
        kernel = ctypes.windll.kernel32
        kernel.SetPriorityClass(kernel.GetCurrentProcess(),0x40)
    verify(Path(sys.argv[1]) if sys.argv[1:] else Path(__file__).with_name('orders.json'))
