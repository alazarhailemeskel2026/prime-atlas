# A graph with exactly 1,000,003 maximal independent sets

The [construction](build_graph.py) takes a positive target k. The [saved example](million.json) has 40 vertices on each side, 451 edges and a perfect matching. Each independent set counted here is maximal by inclusion. The construction aims for a good bound for all k. There may be a smaller graph for this target.

~~~text
python -I -B build_graph.py 1000003 --check --output sample.json
python -I -B build_graph.py --test
~~~

Use Python 3.10 or newer. The output path must be unused. The example contains two separate copies of the name list. Entry j of the left_neighbors array lists the indices of the left neighbors of right vertex j, starting at zero. Each list is the principal order ideal of j.

For this target the width W is 2. Four binary places give modulus 16. The baseline count 1,874 is 2 modulo 16 while the target is 3. The difference selects the first cell. The resulting core has 1,859 ideals. The correction has 62,385 ideals on 24 points. The final count is
\[
  1,859+16(62,385-1)=1,000,003.
\]
The checker can compute this independently from the order, or directly from the neighborhoods using the two functions ideals_direct and mis_direct. Run check_example.py to check both counts on the saved example.

## Evaluating the core

In the notation of [the paper](../Graphs.pdf), let \(D\) be the subset of the W lower data points left out of the ideal. For each control index j, let \(a_j\) count the bits b for which every row in D has that bit in column j. Write \(t_j=1\) if bit 1 is available, and \(t_j=0\) otherwise. For \(D=\varnothing\) both bits are available.

The number of label and base choices is
\[
 g(D)=2^{W^2}+
 \begin{cases}
 \displaystyle\sum_{i=0}^{W-1} 2^{Wi+W-1-i}&D=\varnothing,\\
 2^{Wi}&D=\{i\},\\
 0&|D|\ge2.
 \end{cases}
\]
With no label, all base points are free. Otherwise the first label i fixes the end of the base, and for a nonempty D that label can occur only when D consists of i alone.

The number of control, prefix and private choices is
\[
 h(D)=2^{2W}+\sum_{j=0}^{W-1}2^j
 \left((2^{a_j}-1)2^{\sum_{\ell>j}a_\ell}+t_j\right).
\]
With no controls the prefix and private sets are free. Otherwise j is the least index of a selected control. The first j prefix points are free. A private point can be free only for the singleton control set \(\{u_{j,1}\}\), giving the extra term.

Summing \(g(D)h(D)\) over D takes \(O(W2^W)\) integer operations. The bit lengths of these integers grow with the target. Direct counting is a separate, potentially expensive check for modest examples. The general theorem is in [the Lean project](../lean/README.md).
