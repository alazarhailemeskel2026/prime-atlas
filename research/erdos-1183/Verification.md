# Verification of Part I of Erdős–Ulam problem 1183

**23 December 2026 · Alazar Hailemeskel**

[Theorem 1.1](Erdos1183Linear.pdf) proves that the largest guaranteed monochromatic sublattice has order n. The [main Lean theorem](Erdos1183PartI.lean#L24-L31) gives the two-sided estimate. The [expanded version](Erdos1183Linear.lean#L33-L45) spells out union and intersection, the two colors and the quantifiers over families. The separate problem involving unions alone falls outside this result.

## Which statement was checked?

The test uses [Part I of Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88/FormalConjectures/ErdosProblems/1183.lean#L33-L76) with the answer n ↦ n. The comparison keeps the definitions and goal under a new outer namespace. The theorem closes the resulting goal directly. A second comparison checks three statements against a specification importing only Mathlib and rejects three altered statements. These include a quadratic rate and closure under union alone.

The formal proof uses a finite version of the argument. It establishes the paper’s main theorem, including a single rank coloring valid in all dimensions. Some intermediate formulations in the manuscript use an infinite probability process. They are outside the formal claim.

## Checks and evidence

* **Lean 4.24.0.** Two clean builds compiled the same 719 proof modules against the nine pinned external packages. Each replay checked 17,837 project declarations including 11,740 theorems. The [build log](checks.txt) records the source hashes, compiler-generated helpers and repeated equation proofs. No theorem was skipped.
* **Release check.** The [proof inputs](proof-inputs.txt) are byte-identical to the inputs for the clean builds. The release check compared the source and compiled object digests, replayed the declarations again, repeated the statement comparisons and generated a new export. The [release log](release-check.txt) records this check. The [paper source](paper-source/) reproduces all 106 rendered pages in the tested Tectonic environment.
* **Axioms.** The only axioms found in the transitive audit were `propext`, `Classical.choice` and `Quot.sound`.
* **Independent type checker.** [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/4c544ed4099c8227f07d5de77ad1e69fb0740a27) checked all 48,291 declarations reachable from the thirteen named targets, including library dependencies. The fresh export matched both previous exports. This count covers a different collection from the project replay.

## Reproduce the checks

Start in this directory. The first command checks the files. The next two set up the libraries and run the proof checks.

```sh
python -I -B verify.py --hash-only
lake exe cache get
lake env python -I -B verify.py --trace
```

To include the upstream comparison, save the [pinned raw source](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/e1e1fae55a4ea3ea3f9b70491b2871609ee4dc88/FormalConjectures/ErdosProblems/1183.lean) as `1183.lean` here. Append `--compare 1183.lean` to the last command. The [README](README.md#reproduction) explains the optional independent export check and the trust assumptions.

| Artifact | SHA-256 |
| --- | --- |
| Paper | `1c188bfa3596703cd53bfcbf566ef32dbb940d973dbd4cec945257227cee663d` |
| Proof input manifest | `a99012140cfbf31cbeabe4126d772c014b51629235e59a8fa455aea1fbde3b51` |
| Export checked by Nanoda | `6040d09f2955461e49bc77cac33818785d5b722eaf1cebb9abc683d88326fff5` |
