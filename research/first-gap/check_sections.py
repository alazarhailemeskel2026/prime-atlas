"""Check a whole cube-section certificate by evaluating all 2^16 inputs.

No dependence on the graph generator, the local engine, or the network.
Run with Python 3.10+ and optionally pass a different certificate path.
"""
from hashlib import sha256
from pathlib import Path
import json
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def bits(n):
    return (i for i in range(n.bit_length()) if n & (1 << i))


def check(path):
    raw = path.read_bytes()
    obj = json.loads(raw)
    require(obj["format"] == "prime-atlas-independent-sets-1", "format")
    cap = obj["outputs"]
    require(obj["dimension"] == 16 and type(cap) is int and 1 <= cap <= 20, "dimensions")
    graphs = obj["graphs"]
    require(type(graphs) is list and len(graphs) == obj["through"] and
            1 <= len(graphs) <= 65536, "range")

    # Bit i in a truth table describes the input with binary expansion i.
    # Construct each coordinate by repeating 2^j zeros followed by 2^j ones.
    universe = (1 << 65536) - 1
    x = []
    for j in range(16):
        half = 1 << j
        block = ((1 << half) - 1) << half
        period = 2 * half
        while period < 65536:
            block |= block << period
            period *= 2
        x.append(block)
    require(all(v.bit_count() == 32768 for v in x), "truth tables")
    # Boolean output x_i + x_j rules out exactly the inputs with both bits on.
    acceptable = {(i,j): universe ^ (x[i] & x[j])
                  for j in range(16) for i in range(j)}
    worst = 0
    for t, (w, y, g) in enumerate(graphs, 1):
        require(type(w) is int and 0 <= w <= 16 and
                type(y) is list and type(g) is list and len(y)==len(g),
                f"malformed graph {t}")
        n = w + len(y)
        require(n <= 16, f"too many inputs {t}")
        require(all(type(v) is int and 0 <= v < (1 << w) for v in y)
                and all(type(v) is int and 0 <= v < (1 << len(g)) for v in g),
                f"neighbor masks outside graph {t}")

        # When n<16, one output 2*(x_n+...+x_15) forces all unused inputs off.
        ok = (1 << (1 << n)) - 1
        rows = int(n < 16)
        for j, neighbors in enumerate(y):
            for i in bits(neighbors):
                ok &= acceptable[i,w+j]
                rows += 1
            for i in bits(g[j]):
                require(i != j and (g[i] >> j) & 1, f"loop or asymmetry {t}")
                if i < j:
                    ok &= acceptable[w+i,w+j]
                    rows += 1
        require(rows <= cap, f"too many output rows at {t}")
        require(ok.bit_count() == t, f"count at {t} is {ok.bit_count()}")
        worst = max(worst, rows)
    print(f"PASS. Sizes 1 through {len(graphs):,}, each with 16 input coordinates.")
    print(f"At most {worst} nonzero outputs. Zero padding gives {16+worst} coordinates.")
    print(f"Tested {65536 * len(graphs):,} size/input pairs.")
    print("Certificate SHA-256", sha256(raw).hexdigest())
    print("Existence only. This check establishes a lower bound for subspace intersection sizes.")


if __name__ == "__main__":
    if sys.platform == "win32":
        import ctypes
        k32 = ctypes.windll.kernel32
        k32.SetPriorityClass(k32.GetCurrentProcess(), 0x40)
    check(Path(sys.argv[1]) if sys.argv[1:] else
          Path(__file__).resolve().parent / "cube" / "graphs.json")
