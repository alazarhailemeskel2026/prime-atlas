# An elementary proof of Conjecture 4.9 of Evans and Van Veen

**Alazar Hailemeskel**

Number theory · Binary quadratic forms · Preprint v1 · 20 December 2026

[Six-page manuscript](paper/Conjecture49.pdf) · [LaTeX](paper/Conjecture49.tex) · [Formal theorem](lean/Class49.lean#L137) · [Replay log](lean/Verified49.txt) · [Review guide](REVIEW.md)

Evans and Van Veen define a sign by choosing an integer represented by a quadratic form and evaluating a Jacobi symbol. Their [Conjecture 4.9](https://mathweb.ucsd.edu/~revans/jac19.pdf#page=14) predicts that two coefficients give the answer directly. This draft constructs a suitable integer and then proves the formula for every admissible choice. An additional converse explains exactly when the two normalizations are necessary across all the forms.

## Statement

Let $q>1$ be squarefree with $q\equiv 1\pmod 8$ and every prime factor congruent to $1$ or $3$ modulo $8$. Fix integers $A,B$ with $q=A^2+2B^2$ and $A+B\equiv1\pmod4$. If any prime factor of $q$ is $3$ modulo $8$, impose $B\equiv2\pmod4$. For positive integers $r,c$ with $rc=2q$, the proposed evaluation on the proper class of $rx^2+cy^2$ is

$$
J(r,0,c)=\left(\frac{r}{|A|}\right)=\left(\frac{c}{|A|}\right).
$$

In the authors' example $q=33$, $A=-5$, $B=2$. The form $2x^2+33y^2$ represents $83=2\cdot5^2+33=9^2+2\cdot1^2$. The defining symbol is $(13/83)=-1$. Both coefficient symbols $(2/5)$ and $(33/5)$ give the same answer.

## Reading and reproducing the work

- **Short argument.** Read Sections 1 to 3, then Section 5. This uses the class invariance proved in [Corollary 3.3](https://mathweb.ucsd.edu/~revans/jac19.pdf#page=9) of the original paper.
- **Direct argument.** Include Section 4 to prove the evaluation on every admissible representation. Section 6 establishes the converse. The [review guide](REVIEW.md) maps the steps to Lean.
- **Small examples.** In the extracted root, run `python -I -B examples/check_examples.py` with Python 3.10 or newer. This checks the numerical examples by enumerating squares at small primes. Larger arithmetic checks and saved outputs are under [examples](examples).
- **Formal proof.** Use Lean 4.24.0 and the matching [Mathlib release](https://github.com/leanprover-community/mathlib4/releases/tag/v4.24.0). From a prepared Mathlib project, run `lake env python /absolute/path/to/lean/replay_49.py`. Replace the path with the script in this package. Keep the Lean files together. The [recorded run](lean/Verified49.txt) passed 18 modules with 286 replayed declarations and zero skipped. Setup details and limitations are in the guide.
- **Paper.** Run `tectonic --untrusted paper/Conjecture49.tex` with the AMS classes available, or compile the source with a standard LaTeX distribution. References are inline.

## Research and AI assistance

I started and led this project to compare primes that lie far apart on the number line but share local patterns. For this paper, I brought together independent calculations of which primes a quadratic form represents.

I used OpenAI Codex to develop the proof of Theorem 1.1 and the converse in Theorem 6.1, formalize both in Lean, write the numerical checks and draft the manuscript.

## Review status and source

The mathematical argument, correspondence between the formal statement and the original conjecture, and priority await independent review.

Ron Evans and Mark Van Veen, [*Jacobi symbols on class groups of quadratic forms*](https://doi.org/10.4064/aa240620-11-3), Acta Arithmetica 219 (2025), 223–247. See [hypotheses](https://mathweb.ucsd.edu/~revans/jac19.pdf#page=1), [definitions](https://mathweb.ucsd.edu/~revans/jac19.pdf#page=2) and [Conjecture 4.9](https://mathweb.ucsd.edu/~revans/jac19.pdf#page=14) in the authors' online version.
