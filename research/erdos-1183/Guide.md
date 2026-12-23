# A guide to the linear bound

Alazar Hailemeskel · Extremal set theory · Erdős–Ulam problem 1183

[Read the paper](Erdos1183Linear.pdf) · [Formal proofs and their scope](README.md)

## The question answered here

Color all subsets of a finite set red or blue. Look for as many sets of one color as possible under the requirement that the union and intersection of **every pair** also belong to the family. The family may start above the empty set and end below the whole ground set.

How many sets can one always guarantee on an n-element ground set?

A maximal chain has n+1 sets. The more frequent color has at least half of them, and any subchain is closed under both operations. The hard direction is to find colorings in which even a branching family cannot be substantially larger in order of growth. Theorem 1.1 gives a single infinite sequence of rank colors for which the largest family in each color has at most C(n+1) sets, for every n and a fixed finite C.

This settles the order of growth. It gives no numerical prediction for the limit of f(n)/n. The question of convergence is distinct. [Erdős, 1978, p. 39](https://www.renyi.hu/~p_erdos/1978-36.pdf#page=11) asks for the extremal function and highlights the unknown order. [Question 9.3 in Bhattacharjee, Mandal and Bhattacharya](https://arxiv.org/pdf/2610.02833v1#page=25) explicitly asks for a linear upper estimate. Their [revised question](https://github.com/anaxia-research/Erdos-1183/blob/2842ef3a58604a8f4b35271d5753c2bf9bdecd0b/paper/Erdos.tex) also asks about convergence.

## The example that explains the proof

Suppose a coloring by rank gives one color to ranks 2, 5, 8 and 11. Start with a fixed pair of elements. Make three disjoint blocks of three further elements each. Adjoin any selection of whole blocks to the pair. This gives eight sets with just four ranks in play.

Now suppose the same color works at 0, 3, 6, 9 and at 1, 4, 7, 10 as well. Use a chain of base sets of sizes 0, 1, 2, with the three extra blocks disjoint from that chain. The result has 24 members. Closure follows by taking the smaller or larger base together with the intersection or union of the selected block lists.

In general, r good starts in a window of d places for a progression of length k and step d produce r·2^(k−1) members. The proof has to control both the length of rare progressions and the number of ordinary ones that start close together.

## A short path through the paper

| Pages | What to check | Why it matters |
| --- | --- | --- |
| 1–6 | The two probability estimates and the infinite-word argument | These are the only links needed between the two long parts. |
| 7–16 | Weighted ideal lattices and progressions of weights | Equal ranks may account for many different sets. A large excess of sets forces arithmetic structure. |
| 17–27 | Width estimates and sampling on arbitrary ranks | Several well-separated shifts make simultaneous success sparse enough for a direct expected-size bound. |
| 28–35 | Nearby exceptions and the packing estimate | A choice made after seeing the signs must not be charged as though it had been fixed in advance. |
| 36–50 | A specified progression of shifts | A nearly extremal persistent factor is paid for using a window of starts of length equal to the step. |
| 51–59 | General shifts and the finite version | Summing costs over the original shifts closes the induction. A singleton mask is the problem itself. |
| 60–80 | Matrix, cubic and geometric labels | A bound on words through a site is paired with a bound on how often prescribed letters can occur. |
| 81–93 | Initial markers and auxiliary signs | Some positions can be forced without losing the exact marginal probabilities. |
| 94–101 | Deferred sign decisions | The decision to defer is taken before reading that sign. |
| 102–106 | Collision costs and the last moment estimate | A fixed expansion of the alternatives permits reverse integration even when later tests depend on earlier signs. |

## Four checks that bear most of the argument

**Does a rank coloring miss some sublattices?** The representation covers every nonempty sublattice. The empty family contributes zero. Group the ground elements whose membership always agrees. Discard the elements that are always present or always absent, keeping the first group as a fixed rank shift. Order the remaining blocks by the membership implications they impose. The sublattice consists of all downward closed choices of blocks. Each block has a positive size, so its size becomes a weight. Section 2 proves both directions.

**Why count shifts separately?** Requiring one factor of a product to work for every assignment of the other forces the target color at each of a list of translates. Call that list T. If T grows, more ranks have to pass. The estimate in Section 9 charges the weight of the interval at every original shift in T. Newly introduced shifts can then be grouped by their position in the sorted support of the persistent factor. Packing bounds each group, and the exponential saving pays for the number of groups. At the end T has only the shift zero.

**How are the two colors coupled?** Each site receives a random probability of red. Its probability of blue is the complement. Given this probability field, draw the final colors independently across sites. Part A works with one color at a time. Part B supplies both estimates on this same random field. Adding expectations therefore gives one word with small *combined* score, even though the two maxima need not be independent.

**Why are choices based on earlier signs allowed?** A difficult branch in Section 19 depends on the signs already seen. Equation (19.4) retains a sum of two positive terms that covers either branch. In each term the retained positions can be fixed using only the original labels and the list of starts. This permits the good-event indicator to be removed after the pointwise bound. Integrate the stages backwards, then average the starts backwards. Treating the selected positions as independent without this expansion would not justify the estimate.

## How to check the formal conclusion

Start with [the expanded target](Erdos1183PartI.lean). Its left-hand side is the supremum of the guaranteed sizes. On the right is the function n ↦ n, and the relation is Θ as n tends to infinity. This is the answer to [Part I in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88/FormalConjectures/ErdosProblems/1183.lean#L33-L76) after unfolding its two definitions. It is an independent development. Both projects use the name `Erdos1183.f` internally, so do not import the complete projects into the same namespace. The [comparison script](compare_statement.py) places the original definitions and the Part I goal under a fresh outer namespace.

* [LinearSpec.lean](LinearSpec.lean) identifies the supremum with the largest threshold guaranteed in every coloring. Taking the maximum within each color and the minimum over colorings gives the same number because all of these choices are finite. Its proof handles the possibly empty witness at threshold zero.
* [Erdos1183Linear.lean](Erdos1183Linear.lean) gives one infinite word. Its last result, `sublattices`, spells out both bounds using just Boolean colors and finite sets. The lower bound allows every two-coloring, including those that assign different colors at one rank.
* [LinearExactSize.lean](LinearExactSize.lean) covers the alternative requirement of a family of exactly the prescribed size. That order follows by taking a suitable subchain of the majority color. The argument never assumes that every sublattice can be trimmed one set at a time.
* [Erdos1183Paired.lean](Erdos1183Paired.lean) gives a finite common limit η for the two sums minimized over general colorings and rank colorings, after division by n. A single word satisfies the uniform bound ηn+1 on the sum. An individual color could account for more than half the sum. This distinction is essential to the remaining convergence question.

## Where the two inputs are proved

[The reduction](PilotTransfer.lean) uses two propositions in [PilotTransferDefs.lean](PilotTransferDefs.lean). The final theorems apply this reduction with proofs of both inputs.

1. [TransferConnect.transfer](TransferConnect.lean) proves the finite transfer. Choose a sufficiently small positive ε and a large enough exponent, then the other parameters and a uniform linear coefficient. Only after fixing this coefficient do we choose a word length and an adequate radius for the tests.
2. [MonitorLists.experiments](MonitorListsAssembly.lean) proves the existence of finite experiments satisfying the two bounds for both colors. The construction works for every prescribed positive ε below 1 and exponent above 100. These parameter ranges overlap. The experiments can treat each fixed test with its own threshold as the length grows.
3. [PilotTransferConstruction.lean](PilotTransferConstruction.lean) uses periodic repetition with a uniformly shifted origin to obtain a finite stationary input. For a finite list of tests the boundary losses can be made small together. [PilotTransferIdeals.lean](PilotTransferIdeals.lean) identifies the weighted-ideal maximum with the rank maximum. [LinearWord.lean](LinearWord.lean) passes from finite words with a uniform bound to one infinite word.

The formalization takes the finite route described on pages 4 and 59. The paper also gives a stationary formulation with infinitely many tests. The Lean conclusion needs only the finite version. The result about families closed only under union has its own definition and proof.

Open the [offline source reader](Reader.html) to search the modules and follow proof links. Start with [the main theorem](Reader.html#Erdos1183PartI:L24) and follow [the order bound](Reader.html#Erdos1183Linear:L26) to [the transfer](Reader.html#TransferConnect:L46) and [the construction](Reader.html#MonitorListsAssembly:L63). To reproduce the check itself, use [the instructions](README.md#reproduction).
