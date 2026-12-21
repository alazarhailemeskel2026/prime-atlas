# Bipartite graphs with a prescribed number of maximal independent sets

**Alazar Hailemeskel** · 21 December 2026

[Paper](Graphs.pdf) · [Companion](Scope.pdf) · [Lean proof](lean/README.md) · [Example](example/README.md) · [Project page](https://allprimes.com/dainiak/)

For a positive integer $k$, let $B(k)$ be the fewest vertices in a bipartite graph with exactly $k$ inclusion-maximal independent sets. I prove [Dainiak's conjecture](https://arxiv.org/pdf/1111.4442#page=4) that $B(k)\sim 2\log_2 k$. With $y=\lfloor\log_2 k\rfloor$, I obtain

$$
2\lceil\log_2 k\rceil \le B(k) \le 2y+32\lfloor\sqrt{y}\rfloor+28.
$$

I encode the low binary digits of $k$ in a square array and use a smaller partial order to correct the higher digits. The resulting order has exactly $k$ ideals. Two copies of the order give the graph. The ideals themselves form a topology, so the same construction gives $M(k)\sim\log_2 k$, where $M(k)$ is the fewest points in a space with exactly $k$ open sets.

## What Lean checks

The [definitions](lean/DCBase.lean), [graph bounds](lean/DCDainiak.lean) and [topology bounds](lean/DCTopology.lean) lead to the two [limit theorems](lean/DCLimit.lean), `DC.dainiak_limit` and `DC.topology_limit`. The [companion](Scope.pdf) compares earlier bounds on page 1. On page 2 I give a separate written proof of the graph limit using set families. That argument is outside the Lean formalization.

To [replay the proof](lean/README.md#replay), use Python 3.10 or later, the Lean 4.24.0 executable and a built checkout of [mathlib at `f897ebc`](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) with its dependencies. From the package root, substitute your local paths in this command.

```sh
python -I -B -X utf8 lean/verify.py --lean /path/to/lean --mathlib /path/to/mathlib4
```

The [recorded run](lean/replay.txt) replayed 229 declarations across 11 modules. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`.

## Check the example

[Explore the graph](https://allprimes.com/dainiak/#explore) or inspect its [neighborhoods](example/million.json). It has 80 vertices and 451 edges. The command below counts the order ideals and independently enumerates the maximal independent sets. Both counts are $1{,}000{,}003$. Only the Python standard library is needed.

```sh
python -I -B -X utf8 example/check_example.py
```

## Rebuild the PDFs

The [build script](source/build_papers.py) typesets the [paper](source/Graph.tex) and [companion](source/Scope.tex) with Tectonic and adds the running heads and page numbers. With `tectonic` on your path, ReportLab 4 and pypdf 6 installed, run `python -B source/build_papers.py`. The new PDFs go in `source/build/`. Add `--cached` to use an existing Tectonic cache offline.

[SHA256SUMS.txt](SHA256SUMS.txt) lists the checksums of the distributed files.
