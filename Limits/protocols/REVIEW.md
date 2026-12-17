# What the four-bit proofs establish

**Domain** · Binary covering codes and classical one-way lossy compression, with no feedback.

The Lean statements match the claim that **every list of sixteen 14-bit reconstructions leaves at least 688 input words more than four errors away**. A punctured simplex list attains equality. The same lists minimize average Hamming error when the sender chooses nearest reconstructions.

This is a check of mathematical scope within the project. Historical priority and external peer review are separate questions.

## From the definitions to ordinary covering codes

Write $Q_n=\{0,1\}^n$, with ordinary Hamming distance $d$. A sender $a$ maps the input in $Q_{14}$ to a message in $Q_4$. A receiver $f$ maps each message to a word in $Q_{14}$. Define
$$
D_f(x)=\min_{i\in Q_4}d(x,f(i)),\qquad E_{a,f}(x)=d(x,f(a(x))).
$$

| Source | Meaning |
|---|---|
| `Cube.lean` | The inductive type `W n` has one empty word and two choices of first bit for each shorter word. The recursive `dist` counts disagreements. The integer `sum n` visits both branches once. |
| `HoleDefs.lean` | `holes14 f` counts inputs satisfying $\sum_i \mathbf1_{\{d(x,f(i))\le4\}}=0$. Repeated reconstructions are allowed. |
| `ExtendHoles.lean` | `holes_parity` identifies this count with the number of uncovered **even** words in $Q_{15}$. The parity bit goes at the front. An odd distance rises by one, which preserves the test $d\le4$. |
| `OptTail.lean` and `OptHistogram.lean` | `nearest_le` and `nearest_hit` characterize the minimum. `nearest_holes` identifies the number of inputs with $D_f(x)\ge5$. |
| `OptMain.lean` | `Cube.Optimal.lower14` accepts any function $Q_4\to Q_{14}$. `characterize14` requires distances seven or eight between every pair of **different message indices** at equality. That condition rules out duplicates. |
| `Minimax.lean` | `best_pair` and `example_pair` give the two sharp bounds, the equivalence of their equality cases for the list, the full histogram and the realizing construction. |

The covering convention in [Gijswijt and Polak, equation (1)](https://arxiv.org/pdf/2504.01932v2#page=1) asks for the fewest centers whose closed radius-four balls cover the binary cube. Any subset of size at most sixteen can be written as a list. In [AuditRules.lean](../lean/AuditRules.lean), `Cube.Audit.list_bound` counts uncovered inputs for an ordinary list of length **at most** sixteen, including the empty list. `shorter_bound` gives at least 756 uncovered for at most fifteen entries. Thus the sixteen-entry theorem alone implies $K_2(14,4)\ge17$. The separate question about seventeen entries needs its own proof. [Kéri’s table, page 2](https://old.sztaki.hu/~keri/codes/2_tables.pdf#page=2), gives 16–28 for this cell.

## What changes when a sender chooses a row?

For every fixed pair of functions,
$$
\sum_x\mathbf1_{\{E_{a,f}(x)\ge5\}}\ge688,\qquad
\sum_x E_{a,f}(x)\ge56{,}768.
$$

The two equalities differ in the sender's obligations.

* **Fewest failures.** All pair distances must be seven or eight, and the sender must select a row within four errors whenever one exists. This is `Cube.Audit.misses_iff`.
* **Fewest mistakes overall.** All pair distances must be seven or eight, and the sender must choose a nearest row on every input, including all 688 misses. This is `Cube.Audit.mean_iff`.

Each assertion follows from a pointwise inequality. A sum of nonnegative penalties is zero only when every penalty is zero. The second equality implies the first. The converse fails. On a simplex table, change just the message for the all-ones word from a nearest row to the all-zero row. That single loss rises from six to fourteen and remains a miss.

For the optimal nearest rule, the exact counts are

| Errors | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Inputs | 16 | 224 | 1,456 | 5,824 | 8,176 | 672 | 16 |

The counts sum to 16,384. The last two counts sum to 688. The error counts weighted by their frequencies sum to 56,768. Under uniform inputs this gives $43/1024$ probability of a miss and $887/256$ mean errors. A different table can cap every loss at five. No table attaining either displayed equality with its specified sender rule can cap every loss at five, because the optimal list itself has sixteen words at nearest distance six.

## Randomized schemes and limits of the claim

The seed is independent of the input. For any **fixed** nonnegative loss weights $p,q$, the smallest possible worst-input expected loss for $pE+q\mathbf1_{\{E\ge5\}}$ equals
$$
p\,\frac{887}{256}+q\,\frac{43}{1024}.
$$
The maximizing input for a competitor can depend on $p,q$. A single uniformly translated simplex rule choosing nearest rows attains equality for every input and all these weight pairs. In `ExtendRandom.lean`, `pick` optimizes the threshold only. For both objectives use `OptMeanCoins.lean` and its `nearestWriter`.

The Lean inequalities use nonnegative integer weights and cross multiplication. They include finite rational probabilities by clearing denominators. A probability interpretation requires positive total weight. Zero total weight gives a vacuous algebraic equality. For real probabilities, condition on the chosen deterministic functions. There are finitely many function pairs. Averaging their inequalities over any mixture and then taking an input at least as costly as the uniform average gives the same lower bound. The same finite averaging extends to real nonnegative loss weights.

A decoder given extra information about the input, the true earlier bits, or a transmitted header has a different information budget. For natural prime windows the uniform-input percentages apply only to an experiment that gives each distinct pattern equal weight. The result neither assumes random primes nor establishes how often those patterns occur.

## Checks and scope

The source dependency closure of `Minimax.lean` reviewed here contains 44 project modules and uses Lean's standard library. The scan found no newly declared proof axioms, admitted goals, native proof evaluation or custom notation replacing the operations above. The project entry points and the supplemental modules below report only `propext` and `Quot.sound` or a subset. These are Lean's standard propositional extensionality and quotient soundness. The formal derivation includes the finite coefficient inequalities, so acceptance of a numerical optimizer is unnecessary.

A separate replay of the integer checker for the sixteen-entry proof visited all 3,876 count profiles. Exactly 2,294 passed the two shell tests. Of those, 2,293 had strictly positive margin and the all-eight profile gave equality. The smallest strict margin was $64{,}551/600{,}000$ at $(1,5,7,0,2)$. The sign audit in the written argument uses unordered neighbor pairs within each center and ordered pairs across centers. Its Gram comparison needs only the entrywise inequality on the nonnegative vector $20-g_i$. These choices agree with the integer proof after accounting for the factor of two and the common denominator 720,720.

To check the supplemental sources, compile them after `Minimax` and `ExtendList`, in this order. Their imports must be on Lean's search path.

1. [AuditRules.lean](../lean/AuditRules.lean) proves the exact deterministic conditions and the list bounds.
2. [AuditFair.lean](../lean/AuditFair.lean) proves the necessity and sufficiency of ten shared fair bits for the optimal threshold guarantee with deterministic actions given the seed. It certifies the simultaneous mean and full histogram as well.
3. [AuditMixed.lean](../lean/AuditMixed.lean) proves saturation of the mean bound and uniqueness of an optimal receiver given a common optimal sender.

[Reading a single requested bit](ACCESS.md) gives the operational consequence, executable code, and the extension to independent private random choices.
