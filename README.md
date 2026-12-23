# Prime Atlas

**Alazar Hailemeskel** · [allprimes.com](https://allprimes.com/) · [Research Engine](https://allprimes.com/engine/) · [Explore 939 prime patterns](https://allprimes.com/views/) · [Open the 3D atlas](https://allprimes.com/atlas/#view=54)

I started Prime Atlas to see whether primes far apart on the number line could become neighbors on a map. This repository contains my research papers, proof files and interactive examples.

| Research | Paper | Check the result |
| --- | --- | --- |
| [Erdős–Ulam problem 1183 · Part I](https://allprimes.com/erdos-1183/) | [Monochromatic sublattices · 106 pages](research/erdos-1183/Erdos1183Linear.pdf) | [Lean source and verification](research/erdos-1183/) |
| [Dainiak’s conjecture](https://allprimes.com/dainiak/) | [Bipartite graphs · 4 pages](research/dainiak/Graphs.pdf) | [Lean proof and instructions](research/dainiak/) |
| [Conjecture C on the hypercube](https://allprimes.com/conjecture-c/) | [Density zero for intersection sizes · 4 pages](research/conjecture-c/Density.pdf) | [Lean proof and instructions](research/conjecture-c/) |
| [The 14-bit covering problem](https://allprimes.com/covering.html) | [The limit of four bits · 14 pages](Limits/Limits.pdf) | [Lean proof and checks](Limits/README.txt) |
| [Evans and Van Veen’s Conjecture 4.9](https://allprimes.com/conjecture-4-9/) | [Preprint v1 · 6 pages](research/evans-van-veen-49/paper/Conjecture49.pdf) | [Lean proof and review guide](research/evans-van-veen-49/) |
| [Cube roots in ring class fields](https://allprimes.com/cube-roots/) | [Conjectures 7.4 and 7.7](web/cube-roots/CubicRoots.pdf) | [Verification package](web/cube-roots/CubicRoots-proof-files.zip) |
| [The first gap on 16 points](https://allprimes.com/first-gap/) | [Cliques and finite topologies · 4 pages](research/first-gap/FirstGap.pdf) | [Examples, two exclusions and Lean witness](research/first-gap/) |
| [Sun’s Conjecture 8.1](https://allprimes.com/sun-8-1/) | [Counterexample · 2 pages](research/sun-8-1/Sun81.pdf) | [Lean proof and instructions](research/sun-8-1/) |

## Erdős–Ulam problem 1183 · Part I

**A linear bound for monochromatic sublattices of the Boolean lattice** · 23 December 2026

Color every subset of an $n$-element set with one of two colors. How many sets of one color can be guaranteed in a family closed under both unions and intersections? The answer is $f(n)=\Theta(n)$. One infinite sequence of colors, indexed by the size of each set, gives a linear upper bound in every dimension.

This answers the first question in [Question 9.3](https://arxiv.org/pdf/2610.02833v1#page=25) and supplies the estimate in [Part I](https://github.com/google-deepmind/formal-conjectures/blob/e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88/FormalConjectures/ErdosProblems/1183.lean#L33-L76). The case of closure under unions alone is separate.

[Interactive example](https://allprimes.com/erdos-1183/#example) · [Paper](research/erdos-1183/Erdos1183Linear.pdf) · [Proof reader](https://allprimes.com/erdos-1183/reader.html#Erdos1183PartI:L24) · [Main theorem](research/erdos-1183/Erdos1183PartI.lean#L24) · [Verification record](research/erdos-1183/Verification.md) · [Full proof ZIP](https://allprimes.com/erdos-1183/Erdos1183-Part-I.zip)

## Dainiak’s conjecture

**How few vertices does a bipartite graph need for exactly $k$ maximal independent sets?** I prove [Dainiak’s 2011 conjecture](https://arxiv.org/pdf/1111.4442#page=4). The minimum is asymptotic to $2\log_2 k$. The same construction shows that the fewest points needed for a topology with $k$ open sets is asymptotic to $\log_2 k$.

[Build a graph](https://allprimes.com/dainiak/#explore) and inspect any of the 1,000,003 maximal independent sets in the 80-vertex example. The [saved graph and two counting methods](research/dainiak/example/) reproduce the count.

- [Research paper](research/dainiak/Graphs.pdf) and [companion note](research/dainiak/Scope.pdf). The note compares earlier bounds and gives a separate written proof of the graph limit.
- [Formal statements](research/dainiak/lean/DCLimit.lean#L45), [build instructions](research/dainiak/lean/README.md#replay) and [verification log](research/dainiak/lean/replay.txt). Lean 4.24.0 replayed all 229 declarations in 11 modules.
- [Download the complete proof package](https://allprimes.com/dainiak/Dainiak-proofs.zip).

## Conjecture C on the hypercube

**How many vertices of a Boolean cube can lie on a real subspace?** For fixed dimension $k$, let $H_k$ collect every distinct count attainable in any ambient dimension $n \ge k$. I prove that $|H_k|/2^k$ tends to zero as $k$ grows. This proves [Groenland and Johnston’s Conjecture C](https://tomjohnston.co.uk/papers/intersection-sizes-of-linear-subspaces-with-the-hypercube.pdf#page=14) and answers the interval question that follows it.

Above any fixed positive fraction of $2^k$, the number of distinct attainable counts grows at most polynomially in $k$. The [four-page paper](research/conjecture-c/Density.pdf) gives the direct geometric proof. [Rotate a plane through the cube](https://allprimes.com/conjecture-c/) or [compare exact upper-half counts](https://allprimes.com/conjecture-c/#upper-half) from Groenland and Johnston’s earlier theorem.

- [Formal statement](research/conjecture-c/lean/GJDensityIntervals.lean#L63) and [definition in real space](research/conjecture-c/lean/GJProjectionBridge.lean#L63)
- [Rebuild instructions](research/conjecture-c/lean/VERIFY.md), [verification log](research/conjecture-c/lean/replay.log) and [downloadable proof files](https://allprimes.com/conjecture-c/Conjecture-C-proofs.zip)

Lean 4.24.0 replayed all 130 declarations across 12 project modules.

## The 14-bit covering problem

**How far can 17 guesses reach in a space of 16,384 binary strings?** Choose any 17 strings of length 14. At least 128 strings differ from **each** guess in at least five positions.

[Try all 16,384 patterns](https://allprimes.com/covering.html#experiment) · [Check the proof](https://allprimes.com/covering.html#verify) · [Read the 14-page paper](Limits/Limits.pdf) · [Download the proof bundle](https://github.com/alazarhailemeskel2026/prime-atlas/raw/main/downloads/Limits-proofs.zip) · [Inspect the Lean theorem](Limits/lean/S128Main.lean)

### Covering bounds

The binary covering number $K_2(n,r)$ is the fewest length-$n$ binary strings needed to put every such string within $r$ bit flips of a chosen one. The proof rules out 17 at length 14 and radius 4. A known cover with 28 words gives the other endpoint.

$$18 \leq K_2(14,4) \leq 28.$$

| Number of guesses | Result over the 16,384 possible inputs | Status |
| --- | --- | --- |
| 16 | At least 688 misses. Equality holds exactly when every pair of guesses differs in 7 or 8 positions. | Sharp |
| 17 | At least 128 misses. | Lower bound. Sharpness unknown |
| 28 | An explicit list covers every input. | Earlier construction, checked here |

A miss means that the closest guess still has five or more wrong bits. No linearity or symmetry is assumed. The exact value of the covering number remains open in this work.

[Kéri's binary table, page 2](https://old.sztaki.hu/~keri/codes/2_tables.pdf#page=2) gives **16 to 28**. [Gijswijt and Polak, Table 5](https://arxiv.org/pdf/2504.01932v2#page=22) also give a lower bound that rounds up to 16. The lower bound of 18 improves on those entries. Page 2 of the [paper](Limits/Limits.pdf) explains the older result for the specific simplex construction achieving 688.

## Evans and Van Veen’s Conjecture 4.9

**Can you read a sign directly from a quadratic form?** Evans and Van Veen define the sign by choosing an integer the form represents. In [Conjecture 4.9](https://mathweb.ucsd.edu/~revans/jac19.pdf#page=14), they predict that either coefficient gives the same answer for every admissible choice. My preprint gives an elementary proof and a converse that explains when the sign conventions are necessary.

For example, the form $2x^2+33y^2$ represents $83=2\cdot5^2+33\cdot1^2$. The original calculation gives $(13/83)=-1$. The two coefficient tests give $(2/5)=(33/5)=-1$ as well. [Try all 39 examples](https://allprimes.com/conjecture-4-9/#examples).

- [Read the statement, assumptions and reproduction instructions](research/evans-van-veen-49/README.md) or [download the complete proof package](https://allprimes.com/conjecture-4-9/Conjecture-4.9-review.zip).
- Inspect the [formal theorem](research/evans-van-veen-49/lean/Class49.lean#L137), [converse](research/evans-van-veen-49/lean/Sharp49.lean) and [replay log](research/evans-van-veen-49/lean/Verified49.txt). Lean 4.24.0 replayed 286 declarations in 18 modules, with none skipped.
- The [review guide](research/evans-van-veen-49/REVIEW.md) connects the paper to the formal statements.

## Cube roots in ring class fields

**Which ring class fields contain a given real cube root?** I propose proofs of [Conjectures 7.4 and 7.7](https://mathweb.ucsd.edu/~revans/hasse8.pdf#page=14) using a single test modulo 27. Theorem C gives the smallest index and describes all the indices that work.

[Try the test](https://allprimes.com/cube-roots/#explore) or [read the paper](web/cube-roots/CubicRoots.pdf). The [verification package](web/cube-roots/CubicRoots-proof-files.zip) includes 6,435 field membership checks and 1,143 discriminant calculations. [Lean checks](web/cube-roots/Lean-Verification.txt) cover the integer congruences. The field arguments are in the paper.

## The first gap on 16 points

**Which integer first goes missing in both lists?** Every count from 17 through 6,910 occurs as the total number of cliques of a graph on 16 vertices. Every count from 2 through 6,910 occurs as the number of open sets of a topology on 16 points. I prove that 6,911 requires 17 points in both problems.

[Explore the orders and their cliques](https://allprimes.com/first-gap/#explore) · [Read the paper](research/first-gap/FirstGap.pdf) · [Reproduce the computation](research/first-gap/) · [Download proof files](https://allprimes.com/first-gap/FirstGap-proofs.zip)

Two enumeration programs rule out 6,911 on 16 vertices. A separate checker counts ideals and antichains for the smaller examples. Lean 4.24.0 verifies the 17-point order and its 6,911 ideals.

## Sun’s Conjecture 8.1

**Can a subset contain one eighth of four classes?** I give a counterexample to [Sun’s 2005 conjecture](https://maths.hytc.edu.cn/__local/0/B1/DF/12B6FB214E994C8DB41EB154E60_48555FE1_5C8A8.pdf#page=34) as printed. The triple $(6,4,2)$ gives discriminant $-128$. There are four proper classes, so the predicted count of $1/2$ is impossible. A Pell recurrence produces infinitely many admissible triples with the same discriminant.

[Compare the four forms](https://allprimes.com/sun-8-1/#forms) or [step through the family](https://allprimes.com/sun-8-1/#family).

- [Two-page paper](research/sun-8-1/Sun81.pdf), [proof package](https://allprimes.com/sun-8-1/Sun81-proofs.zip) and [reproduction instructions](research/sun-8-1/).
- [Class count and contradiction](research/sun-8-1/lean/Sun128.lean), [infinite family](research/sun-8-1/lean/SunFamily.lean) and [replay log](research/sun-8-1/lean/replay.txt). Lean 4.24.0 replayed all 130 declarations in two modules. The [guide](research/sun-8-1/#what-the-formal-proof-covers) explains the input from Table 4 and the separate deduction from Sun’s theorem.

## Research Engine

[Explore the dashboard](https://allprimes.com/engine/) · [Check the examples](research/engine/) · [Download the verification package](https://allprimes.com/engine/Engine-checks.zip)

I recorded a snapshot of nine experiments on 21 December 2026. The [16-bit prime cube](https://allprimes.com/engine/#cube/2048) contains 41,998 distinct words. The checker tests the 101 positions in each window. Of 16,384 shorter histories, 2,994 have witnesses for all four endings at +90 and +100.

The [45-vertex graph](https://allprimes.com/engine/#graph) and the [minimum prime for the diagonal forms](https://allprimes.com/engine/#minimum) have separate Lean certificates. The [experiment counts](https://allprimes.com/engine/#labs) and [forecast comparisons](https://allprimes.com/engine/#learning) describe a particular run.

## Prime maps and the 14-bit covering proof

The 3D atlas groups **252,252,704,148,404 primes below 2⁵³ into 4,096 regions**. Each region has an exact count. A separate experiment asks what can happen at 14 fixed offsets from a prime $p$.

```text
+4  +12  +22  +28  +34  +42  +48  +60  +64  +70  +72  +78  +82  +88
```

For a prime at an offset write 1, and for a composite write 0. [The data](Limits/anchors.txt) give a prime anchor for **every** possible word. For example, `p = 1,895,359` produces all zeros and `p = 604,069` marks only +4. The examples establish occurrence. They say nothing about equal frequencies in natural samples.

A sender who knows the whole word can transmit just four bits to a receiver. This permits at most 16 reconstructed words. Finding the fewest errors becomes a covering problem. From here, the proof works on the full binary cube independently of the prime data.

### Check the covering proof

Start with pages 1–2, then see pages 7–10 for the 17- and 28-word cases. The [standalone Lean 4.24.0 sources](Limits/lean/) use the standard library. The formal entry points are [`uncovered14` and `covering14`](Limits/lean/S128Main.lean), [the optimal 16-word case](Limits/lean/OptMain.lean), and [the 28-word witness](Limits/lean/M5UpperList.lean).

From a clone of this repository or an extracted proof bundle, enter the `Limits` directory. Run the commands separately according to the check you want.

```sh
cd Limits
python -B build.py --replay
python -B run.py
python -B sieve.py
```

- **Formal proof** · The first Python command rebuilds 98 modules using [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) and replays them over their imports. See the [build log](Limits/Lean-check.txt).
- **Finite arithmetic** · The second uses Python 3.10+ and Node.js for independent certificate and construction checks. Add `--all` to include the exhaustive protocol tests.
- **Prime witnesses** · The last checks the 16,384 disjoint intervals by a segmented sieve using the Python standard library. It is separate from the proof of the covering number.

[Detailed instructions](Limits/README.txt) · [Checksums](Limits/SHA256SUMS.txt) · [Arithmetic log](Limits/Certificate-check.txt) · [Sieve log](Limits/Prime-check.txt)

## One pattern, two futures

Each of the 16,384 original patterns has two starting primes whose prime positions match through +89. At +90, one gives a prime and the other gives a composite. The [interactive cube](https://allprimes.com/cube/) shows all 32,768 examples. Scroll to see each pattern split, or flip a switch to choose another pattern.

[Try pattern #148](https://allprimes.com/cube/#w=148) · [Read the construction and run the checks](research/windows-15/) · [Inspect the paired data](research/windows-15/pairs.tsv) · [Viewer source](web/cube/)

## Explore the map

- [Browse all 939 interactive views by picture](https://allprimes.com/views/) or [read the sources and credits](https://allprimes.com/credits.html).
- [Rotate the atlas](https://allprimes.com/atlas/#view=54) or [inspect all 4,096 census intervals](census/intervals.csv).
- [Compare two prime neighborhoods](https://allprimes.com/Prime%20Atlas%20-%20Coordinates.html#space/first/shapes/mirror) and [explore the other studies](https://allprimes.com/#explore).
- [Offline 3D viewer, 31 MB](https://github.com/alazarhailemeskel2026/prime-atlas/raw/main/downloads/Prime-Atlas.zip). Extract the archive and open `Prime Atlas.html`.
- [Viewer build sources and data, 36 MB](https://github.com/alazarhailemeskel2026/prime-atlas/raw/main/downloads/Prime-Atlas-build.zip). Extract separately and run `node source-check.cjs --build` with Node.js 22 or newer inside the extracted folder. It recreates the viewer and compares its hash with the release. [Download checksums](downloads/SHA256SUMS.txt).

## Run the website locally

The [web directory](web/) contains the full site, including the 3D atlas, 939 previews, the research papers and their downloadable proof packages. From the repository root, run

```sh
python -m http.server 8000 --bind 127.0.0.1 --directory web
```

Open [the local homepage](http://127.0.0.1:8000/). No build or additional downloads are required. The [website checksums](web/SHA256SUMS.txt) cover all 1,357 other files in the web directory, including the individual proof manifests.

I welcome independent checks and references to earlier work. [Open a GitHub issue](https://github.com/alazarhailemeskel2026/prime-atlas/issues/new) with the relevant theorem, page or example.
