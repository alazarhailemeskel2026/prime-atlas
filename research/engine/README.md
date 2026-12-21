# Research Engine · Finite checks and experiment counts

**Alazar Hailemeskel · 21 December 2026**

[Research dashboard](https://allprimes.com/engine/) · [Prime cube](https://allprimes.com/engine/#cube/2048) · [Download the checks](https://allprimes.com/engine/Engine-checks.zip)

## Reproduce the finite examples

Run the following commands from this directory. The independent arithmetic checks use Python 3.10 or later with the standard library. The two formal proofs use Lean 4.24.0 and import only Init.

~~~text
python -I -B verify.py
lean -j1 -M384 GraphSparse45.lean
lean -j1 -M384 Threshold17737.lean
~~~

The [recorded output](checks.txt) gives the results and axiom information. The [manifest](SHA256SUMS.txt) covers all other files. The programs require no network access.

### Prime windows

[windows.tsv](windows.tsv) contains one starting prime for each observed 16-bit pattern. Read left to right in the order

~~~text
+4 +12 +22 +28 +34 +42 +48 +60 +64 +70 +72 +78 +82 +88 | +90 +100
~~~

Every starting prime has remainder 109 modulo 210. A 1 means the offset gives a prime. All unmarked positions from +1 through +100 must be composite. Import both columns as text to keep leading zeros and long integers intact.

The checker tests all 101 positions in each row. The 12 prime bases through 37 suffice throughout the range by [Sorenson and Webster, Theorem 1.1](https://arxiv.org/pdf/1509.00864#page=2). Every tested integer is below 318665857834031151167461.

The 41,998 distinct words cover all 32,768 earlier 15-bit histories. Exactly 9,230 of those histories have both continuations at +100 in this sample. Among the 16,384 shorter histories, 10,148 have two endings, 3,242 have three and 2,994 have four. These examples establish occurrence. The search selects windows deliberately, so unobserved patterns and their frequencies remain undecided.

### Bipartite graph

The adjacency lists in [snapshot.json](snapshot.json) describe 23 right vertices by their neighbors among 22 left vertices. For a union of neighborhoods, take its complement on the left, then include every right vertex whose neighborhood lies in that union. This is a maximal independent set. Its left part recovers the union, and every maximal independent set must arise in this way.

[GraphSparse45.lean](GraphSparse45.lean) checks a construction on 45 vertices with 54 edges and 1,000,003 maximal independent sets. The Python checker compares the masks in both files and counts distinct unions over all 8,388,608 right subsets. This gives an upper bound on the number of vertices needed. It establishes no minimality.

### Diagonal quadratic forms

For positive integers with $ab=17737$, the smallest prime of the form $ax^2+2by^2$ is 21,787. Equality has $(a,b,x,y)=(17737,1,1,45)$. [Threshold17737.lean](Threshold17737.lean) proves the lower bound, attainment and equality case. Python checks all candidates through that prime by trial division.

## Reading the experiment counts

[snapshot.json](snapshot.json) records a dated sample of nine experiments. Each has 149 main steps and 221 checked outputs. Some steps check multiple proposals. The 81 comparisons and eight method changes describe how the experimental search was run. Recent score traces belong to the individual experiments. Their vertical scales have different interpretations.

The six forecast summaries use later observations only. For a binary outcome, the Brier loss is the squared difference between the probability forecast and the outcome. For each stream the mean gain is (reference loss − rule loss) divided by the sample size and the square of the integer scale. A positive gain favors the rule. The linked graph and five-prime experiments use their own counts and timestamps.

The snapshot contains aggregate observations. The downloadable checker verifies the examples above and the step totals. It does not replay experimental histories, certify optimality, or prove a general prediction rule. See the [separate first-gap study](https://allprimes.com/first-gap/) for the 6,911 result and its own checks.
