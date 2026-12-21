# The first gap in clique counts and finite topologies on 16 points

**Alazar Hailemeskel · 21 December 2026**

[Read the paper](FirstGap.pdf) · [Explore the orders](https://allprimes.com/first-gap/#explore) · [Download the files](https://allprimes.com/first-gap/FirstGap-proofs.zip) · [Recorded checks](verified-run.txt)

For graphs on exactly 16 vertices, every integer from **17 to 6,910** occurs as the total number of cliques, including the empty clique and all singletons. For topologies on exactly 16 points, every integer from **2 to 6,910** occurs as the number of open sets. In both problems **6,911 is missing**, and 17 vertices or points suffice to attain it.

$$c(16)=f(16)=6{,}911,\qquad m(6{,}911)=17.$$

The first gap measures the initial interval of attainable counts. Larger counts occur. A complete graph on 16 vertices has 65,536 cliques.

## Reproduce the theorem

Open a terminal in this folder. The three central checks use Python 3.10 or later and Node.js 18 or later, with their standard libraries. They run offline.

~~~text
python -I -B verify_orders.py
node --max-old-space-size=96 cube/exclude.cjs
node --max-old-space-size=96 row_check.cjs
~~~

| File | What it checks | Reproduction target |
| --- | --- | --- |
| [verify_orders.py](verify_orders.py) | The partial order axioms, the downward-closed subsets and a separate antichain count for each record | 6,911 orders and 208,173,651 subsets |
| [cube/exclude.cjs](cube/exclude.cjs) | The exhaustive exclusion using column partitions | 1,919,646 incidence matrices and 9,785,792 final pairs, zero hits |
| [row_check.cjs](row_check.cjs) | A separate implementation of the same reduction, grouping rows by first neighbor | 1,694,153 incidence matrices, zero hits |

Both exclusions count independent sets in the complement of the clique graph. Neither reads the witness files. The proof on pages 1–2 explains why smaller examples can be extended to exactly 16 points or vertices. Pages 3–4 justify the enumeration and give intermediate totals.

### Read a witness

The array named **orders** in [orders.json](orders.json) uses index $k-1$ for the example with $k$ ideals. Its list of integers gives the principal lower sets. Bit $i$ of entry $j$ records $i\le j$ with labels starting at zero. Record 1 is the empty order. Each record through 6,910 uses at most 16 points. A recorded order need not have minimum size.

For 6,910 take eleven lower points and add five points with strict lower masks 1543, 1592, 192, 1280 and 0. For each of the 32 choices of upper points, take the union of their lower masks. Every lower point outside the union can be chosen freely. The following Python fragment reproduces the sum.

~~~python
from functools import reduce
from operator import or_

masks = (1543, 1592, 192, 1280, 0)
def count(s):
    forced = reduce(or_, (m for i, m in enumerate(masks) if (s >> i) & 1), 0)
    return 2 ** (11 - forced.bit_count())

assert sum(count(s) for s in range(32)) == 6910
~~~

A greatest point adds just one ideal, the whole order. Taking maximal elements pairs each ideal with one clique of the incomparability graph.

### What Lean verifies

[Order6911.lean](Order6911.lean) imports only Init. With Lean 4.24.0 installed, run

~~~text
lean --version
lean -j1 -M384 Order6911.lean
~~~

The declaration **AtlasFinite.witness** proves that the explicit masks pass the partial order test, the list has length 17 and exactly 6,911 Boolean words of length 17 satisfy the ideal predicate. [Order6911.json](Order6911.json) gives the same order. The [axiom output](Order6911.txt) lists propext, Classical.choice and Quot.sound. The exhaustive exclusion and the interval of smaller examples are computer-assisted proofs using the separate programs above.

### How the exclusion works

For a hypothetical graph with 6,911 independent sets choose a maximum independent set $X$ of size $w$ and write $Y=V\setminus X$ with $t=|Y|$. An independent subset $S$ of $Y$ contributes $2^{w-u(S)}$, where $u(S)$ is the size of its neighborhood in $X$. Maximality of the size gives $u(S)\ge |S|$. The count is odd, so every vertex has a neighbor. Its binary expansion has 11 ones. The bounds $2^w\le 6911$, $11\le 2^t$ and $6911\le 2^w(3/2)^t$ leave $t=4,5,6,7$ on 16 vertices.

1. Sort the degrees from $Y$ into $X$. Subtract the contributions of the empty set and singletons. For each larger subset allow zero or any power of two consistent with the union bounds on page 3. Keep the residual if it can be expressed by these choices.
2. Add one incidence column at a time. Rows with the same prefix can be permuted. Trying every possible number of ones in each class preserves all row multisets. The remaining columns must be able to cover all untouched rows.
3. Repeat the residual test with the actual neighborhood sizes. For each surviving matrix enumerate every edge set within $Y$ and count the independent subsets for those edges.

| $t$ | Coarse profiles | Profiles after sums | Matrices | After upper bound | After exact sums | Final pairs | Hits |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 171 | 71 | 7,389 | 2,851 | 215 | 13,760 | 0 |
| 5 | 181 | 137 | 44,360 | 3,362 | 711 | 728,064 | 0 |
| 6 | 87 | 84 | 878,680 | 416 | 276 | 9,043,968 | 0 |
| 7 | 28 | 28 | 989,217 | 0 | 0 | 0 | 0 |

The row check also bounds the number of free rows by the sum of the degrees outside $S$. It groups each row by its first neighbor and recursively adds forbidden pairs inside $Y$. The resulting search counts fewer matrices. Both programs use the same mathematical reduction.

## Supplementary calculations

### Minimum number of points

[minimum-points.csv](minimum-points.csv) combines the witnesses with the first appearance of each count in [Rafael Ayala’s histograms of ideal counts](https://github.com/Rafael-Ayala/posets-and-topologies-19/blob/main/data/d_histograms.txt). Download the [data file](https://raw.githubusercontent.com/Rafael-Ayala/posets-and-topologies-19/main/data/d_histograms.txt) separately and run

~~~text
python -I -B check_table.py d_histograms.txt
~~~

The checked data file has SHA-256 digest **f27de5b782a2dd9a2c230359f38f52d1e32712768962b8936edeb2f6179503f6**. Assuming completeness through 15 points, 1,185 counts require exactly 16 points. Count 1 uses the convention of the empty space. The graph exclusion supplies the lower bound for the final row. The first-gap theorem is independent of the histograms.

### A construction in the Boolean cube

~~~text
node --max-old-space-size=96 cube/enumerate.cjs --replay
python -I -B check_sections.py
~~~

Each entry in [cube/graphs.json](cube/graphs.json) is a triple with the size of an independent part $X$, a list of neighbor masks in $X$ for vertices of $Y$, and symmetric neighbor masks within $Y$. [The generator](cube/enumerate.cjs) rebuilds the catalogue in memory with **--replay**. Omitting the flag checks the saved catalogue by the vertex-deletion recurrence.

Take 16 real coordinates and append $x_i+x_j$ for each graph edge. When unused inputs remain, append twice their sum. For a Boolean input these outputs are Boolean exactly when the selected vertices are independent and all unused inputs vanish. Pad with zeros to 19 outputs. The graph of the resulting linear map has dimension 16 in $\mathbb R^{35}$. [The checker](check_sections.py) verifies every intersection size from 1 through 6,910 across 452,853,760 input and target pairs. The graph exclusion gives no upper bound for arbitrary subspaces.

## Paper and data sources

- [Erdős and Erné, *Clique numbers of graphs*](https://www.renyi.hu/~p_erdos/1986-02.pdf#page=1), pp. 235–236, define the first gap for clique counts and give the edge replacement used for padding.
- [Ragnarsson and Tenner, *Obtainable sizes of topologies on finite sets*](https://arxiv.org/pdf/0802.2550#page=2), Definitions 1.1 and 1.4, define the first missing size and the minimum number of points.
- [Ayala, *The number of labeled partial orders and topologies on 19 points*](https://arxiv.org/abs/2606.31526), with the linked histograms used in the supplementary CSV.

The [paper source](source/FirstGap.tex), [style](source/common.tex) and [build script](source/build_paper.py) reproduce the four-page paper with Tectonic, Python, ReportLab 4 and pypdf 6. Run **python source/build_paper.py**. The PDF is written to **source/build/FirstGap.pdf**. The [manifest](SHA256SUMS.txt) covers every distributed file except itself.
