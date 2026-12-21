# A finite graph with a prescribed number of maximal independent sets

**Alazar Hailemeskel** · 21 December 2026  
Domain — extremal combinatorics and finite topology

Start with [the four-page paper](../Graphs.pdf). See [the original 2011 conjecture on page 4](https://arxiv.org/pdf/1111.4442#page=4) and [the earlier bound on topology sizes](https://arxiv.org/pdf/0802.2550#page=11).

## What to check first

[DCBase.lean](DCBase.lean) defines the mathematical objects. The type of vertices is a pair of disjoint parts with a relation between them. A simple bipartite graph has precisely this description after choosing the parts. A maximal independent pair admits no proper coordinatewise enlargement. An order is reflexive, transitive and antisymmetric.

[DCLimit.lean](DCLimit.lean) states the two real limits. B(k) is the minimum number of graph vertices needed for k inclusion-maximal independent sets. M(k) is the minimum cardinality of any finite set admitting a topology of k open sets. For k equal to one the empty set supplies both objects. The limit statements are over natural k tending to infinity.

| Module | Role |
| --- | --- |
| [DCCount](DCCount.lean) | Recode the fixed contribution, isolate the free base points and bound the total |
| [DCSpecial](DCSpecial.lean) | Construct a bijection for the contribution with one label, one data point, one private point and one control |
| [DCDigits](DCDigits.lean) | Express every possible low residue as a square array of binary digits |
| [DCSize](DCSize.lean) | Choose the width and bound the remaining quotient |
| [DCBinary](DCBinary.lean) | Realize any positive count up to two to the power h on at most 2h points |
| [DCCorrection](DCCorrection.lean) | Verify the combined partial order, the bijection of its ideals and its exact count |
| [DCGraph](DCGraph.lean) | Transfer ideals to maximal independent sets and prove the lower bound by projection |
| [DCDainiak](DCDainiak.lean) | Establish both integer bounds and an effective error for any reciprocal precision |
| [DCTopology](DCTopology.lean) | Construct a T₀ topology with the prescribed number of open sets, and bound the unrestricted minimum |
| [DCLimit](DCLimit.lean) | Prove DC.dainiak_limit and DC.topology_limit |

The corollary on the first missing topology size and the numerical example are separate deductions in the paper. The executable [example generator](../example/build_graph.py) uses the same construction. It can be omitted when checking Lean.

## Replay

Use Python 3.10 or later and Lean 4.24.0 with the built [mathlib revision](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) and its built dependencies. From this directory run

~~~text
python -I -B -X utf8 verify.py --lean /path/to/lean --mathlib /path/to/mathlib4
~~~

Use the path to the Lean executable, and the root of the mathlib checkout. Verification uses a temporary directory and no network calls. Warnings fail the build. [Audit.lean](Audit.lean) replays the declarations in another Lean process against the library environment. It rejects new axioms, unsafe and partial project declarations, missing declarations, and unexpected transitive axioms. This is a second invocation of the Lean kernel, not a different proof assistant.

The [reference run](replay.txt) accepted 229 declarations in 11 modules, including generated auxiliaries. No project declaration was skipped. The only transitive axioms were propext, Classical.choice and Quot.sound.

