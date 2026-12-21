# Rebuilding the Lean proofs

The default check starts from the root modules in `GJ-manifest.json`.
For the complete proof, start at `GJDensityIntervals.lean`. Its theorem
`GJ.conjectureC` refers to the finite set `GJ.linearSizes k`. Check this
definition and the quantified statement against the paper before using
the result. In `GJProjectionBridge.lean`, `GJ.linearSizes_spec` translates
the definition to ordinary sets of sizes of intersections in real space.
`GJ.real_cube_density_zero` gives the global limit in that notation.
`GJDensityAmbient.lean` treats the case of all dimensions in one ambient cube. A kernel check verifies the formal statement. Mathematical
interpretation, prior literature and priority call for separate review.

## Requirements

- Python 3.10 or newer, using only the standard library.
- An installed Lean 4.24.0 toolchain.
- A local built checkout of mathlib for Lean 4.24.0. The reference
  revision is `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.
  The checker expects `.lake/build/lib/lean` and the built dependencies
  under `.lake/packages`, or sibling packages in a Lake dependency tree.
- A writable copy of this directory for the temporary build.

## Run

From the folder containing this file, use a prepared mathlib checkout.

```sh
python -B verify_gj.py --mathlib /path/to/mathlib4
```

A fully specified command can also select the Lean executable.

```sh
python -B verify_gj.py --mathlib /path/to/mathlib4 --lean /path/to/lean
```

On Windows, the Lean executable ends in `.exe`. Use a local installation
when working offline. The script calls Lean directly. It does not run
a package installer. An external toolchain manager may try to install
a missing toolchain if its proxy is used.

To replay a subset, append one or more root names, for example
`GJCore`. Only the named modules and their transitive project imports
are checked in that mode. A subset check cannot certify the whole proof.

## What is checked

1. Compare normalized UTF-8 source digests against the supplied manifest.
2. Build the selected project from source in a new directory, with
   `-j1 -t0 -DwarningAsError=true`. No previously compiled project files
   are used. If mathlib lacks an imported module, a private temporary
   copy of the build is extended from the existing stock mathlib sources.
   The original mathlib build is left in place.
3. Run `AuditGJ.lean` on the fresh compiled files in dependency order.
   It replays all project declarations through Lean's kernel over the
   imported libraries. It rejects local axioms, unsafe or partial
   declarations, and any transitive axiom outside `propext`,
   `Classical.choice` and `Quot.sound`.
4. Look for a final `PASS` line with the number of modules and declarations.
   `replay.log` records the reference run. Compiler-generated auxiliary
   declarations count toward the reported total.

The audit uses Lean's own kernel. A separate proof assistant or an
independent implementation of Lean's kernel is outside this check.
Source digests are useful for detecting accidental changes and do not
authenticate a publisher.
