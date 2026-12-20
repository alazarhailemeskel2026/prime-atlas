# Independent review guide

**Subject** · Jacobi symbols on ambiguous classes of binary quadratic forms

## Four questions for a referee

1. Do Theorem 1.1 and the proper class in [Class49.lean](lean/Class49.lean#L137) agree with [the statement on page 14](https://mathweb.ucsd.edu/~revans/jac19.pdf#page=14) under the [definitions on page 2](https://mathweb.ucsd.edu/~revans/jac19.pdf#page=2)? In particular, check the quantifiers over signed norm representations, primitive representations, both coefficient orders and the use of a positive denominator.
2. Can the factorization and explicit integer in Section 3 be assessed directly, including the cases $a=1$ and $b=1$? The short route uses the authors' [class invariance](https://mathweb.ucsd.edu/~revans/jac19.pdf#page=9).
3. Is the change in (9) sufficient at all primes of $q$, including $3$? In (12), check why an odd prime for which $q$ is a nonsquare cannot divide both factors. This is the key step in the direct argument.
4. Is another proof known, perhaps as a consequence of a reciprocity law with different notation? Theorem 6.1 concerns agreement on **all** forms for fixed signed data, so failure on one form is enough for the converse.

## Matching the formalization to the paper

| Manuscript | Main source | What to compare |
|---|---|---|
| Section 1 | [Source](lean/Printed49.lean#L17) and [member](lean/Membership.lean#L9) | Nonempty product of distinct primes for $q$, and the nonempty semigroup of allowed factors for $u$. |
| Proper classes | [proper](lean/Class49.lean#L15), [rep_iff](lean/Class49.lean#L63), [value](lean/Class49.lean#L76) | Integral substitutions of determinant one, primitive representation by any equivalent form, and the evaluation in (1.5). |
| Section 2 | [factor](lean/NormFactor.lean#L76) and [interchange](lean/JacobiSwitch.lean#L34) | Lean uses a minimal vector in a lattice and Euclidean division to get the factor. The written proof uses the Euclidean ring. The reciprocity step is [Theorem 2.2 of the source](https://mathweb.ucsd.edu/~revans/jac19.pdf#page=5). |
| Section 3 | [Numerators](lean/Numerators.lean), [NormWitness](lean/NormWitness.lean) and [printedWitness](lean/Printed49.lean#L93) | The symbol of the divisor and an actual input. |
| Section 4 | [Axis](lean/Axis.lean), [RationalSign](lean/RationalSign.lean), [Transfer](lean/Transfer.lean) and [FactorTransfer](lean/FactorTransfer.lean) | Lean separates entire prime powers and uses descent for the rational symbol. The note needs only squarefree moduli and uses valuations. |
| Sections 4 and 5 | [every_input](lean/Universal49.lean#L51), [class49](lean/Class49.lean#L104) and [conjecture49](lean/Class49.lean#L137) | A witness exists, the image of the evaluation is a singleton, and its element is a sign equal to each coefficient symbol. |
| Section 6 | [parity_input](lean/ParityWitness.lean#L113), [opposite_sign](lean/SignCriterion.lean#L36) and [sharp49](lean/Sharp49.lean#L62) | Inputs of both parities and the converse under the source hypotheses. |

The main statement is `NormFactor.Forms49.conjecture49`. A similarly named result in `Conjecture49.lean` is an earlier step. The quotient in `Class49.lean` is defined on integer-valued functions of two integers. The theorem restricts to the orbit of a diagonal representative with the specified discriminant. The representation relation is proved invariant by transporting primitive vectors under invertible substitutions. No general composition law on the class group is needed. The existence of at least one evaluation and its uniqueness are part of the conclusion.

## Reproducing the formal check

The tested environment was Lean 4.24.0, Mathlib [v4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7), commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Use Python 3.10 or later. With a matching project already built, run the last command below inside its root. For a fresh setup with Git, Elan and Python installed, the first lines prepare Mathlib in a new directory. That preparation downloads dependencies.

~~~sh
git clone --branch v4.24.0 --depth 1 https://github.com/leanprover-community/mathlib4.git mathlib-ev49
cd mathlib-ev49
git rev-parse HEAD
lake exe cache get
lake env python /absolute/path/to/lean/replay_49.py
~~~

Use the real absolute path, quoted if it contains spaces. The [replay program](lean/replay_49.py) itself runs offline. It copies only the Lean sources to a fresh directory, compiles them serially, checks the printed axioms of twelve named results and runs [ReplayProofs](lean/ReplayProofs.lean) over each module. Compare the source hashes and final line with [Verified49.txt](lean/Verified49.txt).

~~~text
PASS 18 modules, 286 declarations, zero skipped.
~~~

The main theorems use `propext`, `Classical.choice` and `Quot.sound`. The replay trusts Lean's kernel and the imported library objects. It checks the formal propositions, including the direct argument independent of the cited class invariance theorem. The prose, correspondence to the published definitions and novelty require separate judgment.

## Optional arithmetic checks

Run these commands from the package root using Python without optimization. The scripts use the standard library and share files in the examples directory.

~~~sh
python -I -B examples/check_examples.py
python -I -B examples/check_elementary.py 50000
python -I -B examples/check_extensions.py 50000
~~~

[Small examples](examples/Examples.txt) · [Original setting](examples/Elementary.txt) · [Additional tests](examples/Extensions.txt)

In the original setting the program generated 20,234 auxiliary inputs and 40,468 tests at represented primes, counting both signs of $F$. The additional tests explore the arithmetic argument outside the squarefree setting. These finite checks do not establish the theorem. The archive includes SHA-256 hashes of the distributed files in [SHA256SUMS](SHA256SUMS).
