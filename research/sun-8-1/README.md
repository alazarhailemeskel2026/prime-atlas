# A counterexample to Sun’s Conjecture 8.1

**Alazar Hailemeskel** · 21 December 2026

[Paper](Sun81.pdf) · [Interactive example](https://allprimes.com/sun-8-1/) · [Lean proof](lean/Sun128.lean) · [Infinite family](lean/SunFamily.lean) · [Replay log](lean/replay.txt)

Zhi-Hong Sun’s [Conjecture 8.1](https://maths.hytc.edu.cn/__local/0/B1/DF/12B6FB214E994C8DB41EB154E60_48555FE1_5C8A8.pdf#page=34) predicts that a particular subset of the proper form classes has size $h(D)/8$. I give a counterexample to the statement as printed.

For $(m,n,d)=(6,4,2)$, the identity $m^2-dn^2=4$ holds and the integers $2-m=-4$ and $2+m=8$ are both nonsquares. [Table 4](https://maths.hytc.edu.cn/__local/0/B1/DF/12B6FB214E994C8DB41EB154E60_48555FE1_5C8A8.pdf#page=29) gives $\delta(4,2)=4$, so $D=-128$. The four primitive reduced representatives are

$$
[1,0,32],\quad [3,-2,11],\quad [3,2,11],\quad [4,4,9].
$$

The proposed count is $4/8=1/2$. No subset can have that cardinality. The recurrence $(m,n)\mapsto(17m+24n,12m+17n)$ gives infinitely many admissible triples with the same discriminant. A restriction to fundamental units would exclude this family.

## What the formal proof covers

- [Sun128.lean](lean/Sun128.lean) proves a bijection between the proper-equivalence classes and `Fin 4`. The theorem `Sun128.no_eighth_of_classes` rules out the rational equality for *every* choice of subsets, including the one selected by Sun’s quartic symbol.
- [SunFamily.lean](lean/SunFamily.lean) verifies the recurrence. The theorem `Sun128.arbitrarily_large` gives counterexamples with unbounded trace.
- The input from Sun’s table is the row $d\equiv 2\pmod 4$, $4\mid n$, $8\nmid n$ implying $\delta(n,d)=4$. The paper identifies this row and explains separately why [Sun’s Theorem 8.3(2)](https://maths.hytc.edu.cn/__local/0/B1/DF/12B6FB214E994C8DB41EB154E60_48555FE1_5C8A8.pdf#page=32) gives $|N_0|=1$. Those two steps are outside Lean.

## Reproduce the checks

Use Python 3.10 or newer. The [arithmetic check](check.py) uses only the standard library. It enumerates candidates after reduction and tests the first 100 triples. The general arguments are in the paper and Lean files.

```sh
python -I -B -X utf8 check.py
```

For the formal check, use Lean 4.24.0 and a built [mathlib4 checkout at f897ebc](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) with its dependencies. Supply their paths from this directory.

```sh
python -I -B -X utf8 lean/verify.py --lean /path/to/lean --mathlib /path/to/mathlib4
```

The script compiles the modules in a temporary directory, treats warnings as errors and runs [the replay checker](lean/Audit.lean). The [recorded run](lean/replay.txt) replayed 130 declarations, including generated auxiliaries, with none skipped. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`.

## Paper and source

[Sun81.tex](source/Sun81.tex) is the paper source. To rebuild it, install Tectonic, ReportLab 4 and pypdf 6. Run `python -B source/build_paper.py` to produce `source/build/Sun81.pdf`. The optional `--cached` flag uses an existing Tectonic cache. The release files are listed in [SHA256SUMS.txt](SHA256SUMS.txt).

Zhi-Hong Sun, [*Quartic residues and binary quadratic forms*](https://doi.org/10.1016/j.jnt.2004.11.003), Journal of Number Theory 113 (2005), 10–52. See Table 4 on p. 45, Theorem 8.3(2) on p. 48 and Conjecture 8.1 on p. 50. The author’s manuscript uses pp. 29, 32 and 34 respectively.
