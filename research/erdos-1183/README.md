# A linear bound for monochromatic sublattices of the Boolean lattice

Alazar Hailemeskel · 23 December 2026 · Extremal set theory

This package concerns the part of Erdős–Ulam problem 1183 requiring both pairwise unions and intersections. A family can have arbitrary bottom and top sets. The colors are assigned to all subsets of an n-element set.

[Read the paper](Erdos1183Linear.pdf) · [Guide to the argument](Guide.md) · [Browse the Lean source](Reader.html) · [Verification record](Verification.md) · [Interactive example](https://allprimes.com/erdos-1183/) · [Online proof reader](https://allprimes.com/erdos-1183/reader.html#Erdos1183PartI:L24)

## Mathematical result

Theorem 1.1 gives a single rank coloring in all dimensions whose two monochromatic maxima sum to at most C(n+1) for an absolute C. A maximal chain gives the lower bound ⌈(n+1)/2⌉ in every coloring. Thus the optimal guarantee has linear order. The result does not specify the best coefficient, convergence of f(n)/n, or exact values at all n.

The manuscript includes both arguments needed for the upper bound. Part A bounds the expected maximum for a probability field satisfying two arithmetic-progression tests. Part B constructs a field satisfying those tests for both colors. Section 1 explains why the same infinite word can be used in all dimensions.

The [original question](https://www.renyi.hu/~p_erdos/1978-36.pdf#page=11) dates to 1978. The linear bound answers the first part of [Question 9.3](https://arxiv.org/pdf/2610.02833v1#page=25) by Bhattacharjee, Mandal and Bhattacharya. The [publication page](https://allprimes.com/erdos-1183/#history) gives more context, including the results of Chojecki, Yu, Uyar and Budnitz.

## Scope of the formal proof

Start with [Erdos1183PartI.lean](Erdos1183PartI.lean) and [Erdos1183Linear.lean](Erdos1183Linear.lean). Both main estimates are proved in this development. The formalization takes the finite route. It establishes the extremal conclusion and the uniform rank bound without formalizing every intermediate version of the infinite probability process in the paper.

| Lean declaration | What it gives |
| --- | --- |
| `Erdos1183.part_I` | The order of growth in the [Part I specification](https://github.com/google-deepmind/formal-conjectures/blob/e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88/FormalConjectures/ErdosProblems/1183.lean#L33-L76) with the maximum expressed as a supremum. The answer function is n ↦ n. |
| `Erdos1183.sublattices` | Both bounds with explicit quantifiers on finite sets. |
| `Erdos1183.rank_word` | One infinite word giving a uniform bound on the sum of the two maxima. |
| `Erdos1183.linear_growth` | A single integer constant C with n ≤ 2f(n) and f(n) ≤ Cn for every positive n. |
| `Erdos1183.exact_size` | The same order if the guarantee specifies exactly m members. |
| `Erdos1183.Pair.finite_rate` | The common finite paired limit for rank and arbitrary colorings, and attainment by one word with additive constant one. |

### Proof dependencies

[TransferConnect.lean](TransferConnect.lean) proves `PilotTransfer.Transfer`. [MonitorListsAssembly.lean](MonitorListsAssembly.lean) proves `PilotTransfer.Experiments`. The two results supply the arguments of [PilotTransfer.linear_of_experiments](PilotTransfer.lean). The [guide](Guide.md) explains where this reduction is used. The proof is independent of the numerical certificates in the separate packages.

The kernel log covers 719 modules and 17,837 replayed declarations, including 11,740 theorems. No theorem is excluded. The log identifies 12 compiler-generated executable recursion helpers that do not participate in proofs. It also records 61 repeated proofs generated in distinct modules, counted once when the universe parameter lists match and the statements and proof terms agree up to binder names and annotations. The audit checks every replayed declaration for transitive axioms. It found only `propext`, `Classical.choice` and `Quot.sound`.

A successful check establishes the Lean statements against the pinned libraries. The links between the public question, the formal statement and the written argument are explained for independent inspection. Open [Reader.html](Reader.html) locally after extracting the archive. It displays source files, import relationships and references from compiled proof terms without running Lean or making network requests. To see the two inputs of the proof, follow `linear_growth` under **Uses**. It calls `TransferConnect.transfer` and `MonitorLists.experiments`. Select any declaration in the source or the sidebar for its proof links.

## Reproduction

With Python 3.10 or later, from the unpacked directory run

```
python -I -B verify.py --hash-only
```

For the proof run, use Lean 4.24.0 with the Mathlib revision in [lakefile.toml](lakefile.toml). [The Lake lockfile](lake-manifest.json) pins all nine external packages. With Elan, Lake and Git installed and network access for dependency setup, run

```
lake exe cache get
lake env python -I -B verify.py
```

With the matching dependencies already available, only the last command is needed. Use a clean extraction and the supplied Elan and Lake configuration. The verifier checks the Lean version and the exact list of modules and targets. The hash checks also require all 21 paper sources. Replay trusts the installed Lean and external library objects. The first success message covers file hashes alone. Wait for the final message confirming completion of all requested proof checks. The verifier creates an empty temporary folder, compiles each proof there in import order and runs [ReplayBundle.lean](ReplayBundle.lean). No compiled project object is supplied. The replay starts with the external library imports and adds the project declarations through Lean's kernel. Lines beginning with a plus sign in [modules.txt](modules.txt) name the required theorem declarations.

To inspect the assumptions directly, open [Erdos1183PartI.lean](Erdos1183PartI.lean) and follow its imports. To recompile the paper with Tectonic, run `tectonic Erdos1183Linear.tex` from `paper-source`. All 21 TeX inputs, including the main file and bibliography, are included. The generated PDF may differ at the byte level across TeX installations.

### Standalone statement checks

The default build first compiles [Question1183.lean](comparison/Question1183.lean), which imports only Mathlib. After replay, [Check1183.lean](comparison/Check1183.lean) reads the compiled theorem types as data. In an environment containing the standalone definitions and their library dependencies, it asks Lean's kernel to typecheck the identity function from each theorem type to its specified proposition and back. This tests definitional equality without importing the proof project into the comparison environment.

The three matches are the order estimate, the exact-cardinality reading, and the elementary two-sided bounds. As negative controls, the main threshold theorem must fail to match a quadratic estimate, a union-only requirement, and the different exact-cardinality statement. The separate `exact_size` theorem matches that last statement. A rejected control only means that its type differs. It says nothing about whether the control proposition can be proved.

### Optional direct comparison with Part I

Save the [original 1183.lean file at the pinned revision](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88/FormalConjectures/ErdosProblems/1183.lean) as `1183.lean` in the unpacked directory. To include the comparison in the build, use

```
lake env python -I -B verify.py --compare 1183.lean
```

[compare_statement.py](compare_statement.py) checks the source digest after normalizing Windows line endings. It retains the two original definitions and the theorem statement at lines 74–75, places them in an extra namespace, supplies the answer function n ↦ n and gives the proof `exact _root_.Erdos1183.part_I`. This checks the correspondence under the pinned Mathlib. The external project’s imports, category annotations and other questions play no role. The extra theorem is compiled separately after the project replay and is excluded from its totals. Neither proof build requires a compiled file from that project.

### Following the proof in the compiled files

For the shortest reference paths from the final estimate to the two main inputs, run

```
python -I -B navigation/proof_nav.py
```

This reads [the supplied index](navigation/links.tsv). Add `--trace` to the full verification command to regenerate the index inside the temporary build and print the paths from those fresh objects. The trace prints SHA-256 digests of both the supplied and rebuilt index after line-ending normalization. Both options can be combined in one check.

```
lake env python -I -B verify.py --compare 1183.lean --trace
```

[ProofIndex.lean](navigation/ProofIndex.lean) extracts references within this project from each declaration, including its type and any proof or definition. Each tab-separated row gives the module, kind, display name, starting line, ending line and comma-separated zero-based row numbers of references. Zero in a source position means that Lean recorded no location. The reader groups items sharing a source line and follows unlocated references through to their next source locations. The command-line trace keeps every indexed declaration distinct. Its reachable counts include the starting declaration and can be smaller than the full replay count. These tools aid inspection. The proof and the kernel replay are independent of this index.

### Optional check with a second implementation

The ordinary build and replay both use Lean's kernel. A further option exports the thirteen named goals and their dependencies in NDJSON format 3.1.0 and checks the terms with [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/4c544ed4099c8227f07d5de77ad1e69fb0740a27), a type checker written in Rust. This check includes dependencies from the libraries. Its totals and the local replay totals measure different collections.

Use [lean4export for Lean 4.24.0](https://github.com/leanprover/lean4export/tree/f7f95b22c1bff79cfbec7f32c13ced73a1b4fdcd) and a compatible Nanoda executable. No executable is supplied with this proof. Provide both paths explicitly, for example

```
lake env python -I -B verify.py --external /path/to/lean4export /path/to/nanoda_bin
```

The options `--compare`, `--trace` and `--external` can be combined in a single run. The [additional check](comparison/external.py) permits only the three standard axioms and requires Nanoda to list every named goal. It checks the terms passed to it by the exporter. The standalone comparisons check separately that the goals express the specified statements.
