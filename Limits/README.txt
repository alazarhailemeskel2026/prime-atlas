PRIME ATLAS   /   THE LIMIT OF FOUR BITS
17 December 2026
Domain  ·  Binary covering codes and one-way compression

Open Limits.pdf or Limits.html. The HTML version includes its own formula
fonts. Use a desktop browser to preserve the page layout. Page 1 gives the
results, page 2 the comparison with earlier work, pages 3–10 the proofs,
and pages 11–14 the implications and reproduction guide.

This note supersedes the lower bound in Fourteen prime sites, four bits.
That shorter note remains an elementary introduction to the method. Its
separate 71-miss certificate and the 57-miss auxiliary argument for
seventeen here are both weaker than the main results.

Results

* Sixteen binary centers of length fourteen miss at least 688 patterns
  at radius four. Equality holds exactly for the lists with every pair
  seven or eight apart. The minimum total error is 56,768 over the cube.
* Seventeen centers miss at least 128 patterns. The verified upper and
  lower statements imply 18 <= K_2(14,4) <= 28. The number 128 is a
  proved lower bound, with no assertion that a list attains it.
* The prime application uses a finite representative of each 14-bit input.
  Frequencies of prime patterns in a natural sample may be quite different.
  The observer in this experiment already knows the flags.
* The optimum for the displayed simplex list follows from older published
  coset data as explained on page 2. The unrestricted lower bound and
  characterization of all optimizers are the research claims to review.
  Historical priority and independent external peer review are open.

Quick checks

After extracting this folder, open a shell here. With Python 3.10 or newer
and a current Node.js on the path, run

    python -B run.py
    python -B run.py --all
    python -B sieve.py

On Windows, py -3 can replace python. Use ordinary Python with assertions.
The first command checks the integer certificates and the example designs,
plus small tests of the request protocols. The second includes all inputs
for both public-coin and private-coin protocol tests, so it takes longer.
The independent segmented prime sieve uses anchors.txt as its only data.
It checks all offsets including those omitted from the figure. Entry i
on line i+1 gives a prime from the class 109 modulo 210. The low-order
bit of i represents +4 and the highest bit represents +88.

Formal checks

Use Lean 4.24.0. See https://github.com/leanprover/lean4/releases/tag/v4.24.0
for the release. No mathlib or optimizer is needed. With Lean installed,
use one of the following commands. The explicit executable path can be
used with or without --replay.

    python -B build.py
    python -B build.py --replay
    python -B build.py "C:\path\to\lean.exe" --replay

The script uses an empty temporary directory and copies only the project
sources and toolchain selector. It checks reported theorem dependencies.
The optional second pass uses Lean.Replay in a fresh process per module
over the module's imports. It is an additional kernel pass in Lean. It
does not constitute an unrelated implementation of the Lean kernel.
Compiler-generated unsafe recursion helpers are named in the log and play
no role as proof assumptions. The project source contains no admitted
proofs, declarations of new axioms or native proof shortcuts.

What to inspect

    lean/OptMain.lean       lower14, equality14, characterize14
    lean/Minimax.lean       best_pair, optimal_random, minimax_mean
    lean/S128Main.lean      holes128, uncovered14, covering14
    lean/S128Random.lean    weightedMiss, equalized
    lean/M5UpperList.lean   upper28
    lean/AuditRules.lean    arbitrary writer and reader functions
    lean/AuditFair.lean     the ten-bit construction
    lean/AuditMixed.lean    optimal mean and a unique reader
    lean/AuditRigid.lean    uniqueness at the threshold alone
    lean/AuditBalance.lean  joint_histogram and weight_bound

The subfolder proofs contains the human arguments, witness coefficients
and independent programs. For sixteen, start with PROOF.md and OptMean.md.
For seventeen, start with ONE28.md, then S128Notes.md to compare the two
ways of treating large distances. M5Upper.md explains the upper bound.
The exact coefficient values and all finite inequalities are checked inside
Lean. Lean never imports the JSON files or a numerical solver.

The subfolder protocols explains how to read one chosen position, the role
of independent private choices and the joint distribution. Real mixture
and entropy arguments are in the prose. The Lean weighted inequalities
are phrased for integer weights, allowing all finite rational laws.

Prime-check.txt, Certificate-check.txt and Lean-check.txt are records of
the checks run on the accompanying sources. SHA256SUMS.txt gives a digest
for every other file. The formula rendering assets in Limits.html are
covered by the two KaTeX license files. The offline application, larger
joint encoders and extended experiments have separate distributions.

Research material produced with AI assistance. No submission or endorsement
by a journal or a covering-code database is implied.
