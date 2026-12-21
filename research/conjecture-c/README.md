# Density zero for intersection sizes of real subspaces with Boolean cubes

Alazar Hailemeskel

This archive contains my paper, its typesetting sources and the formal proof of Conjecture C of Groenland and Johnston. The direct proof establishes the density limit for linear and affine subspaces, the interval result and a polynomial bound above any fixed positive density. The alternative deduction using Tantau's work is a separate written argument.

- [Research paper](Density.pdf)
- [Authors’ original question, section 6](https://tomjohnston.co.uk/papers/intersection-sizes-of-linear-subspaces-with-the-hypercube.pdf#page=14)
- [Rebuild instructions and dependencies](lean/VERIFY.md)
- [Reference replay log](lean/replay.log)

## Inspect the proof

1. In [GJProjectionBridge.lean](lean/GJProjectionBridge.lean), check the set of counts in GJ.linearSizes_spec and the limit in GJ.real_cube_density_zero.
2. In [GJCore.lean](lean/GJCore.lean) and [GJDensity.lean](lean/GJDensity.lean), check how bounding the number of coordinates gives a polynomial estimate.
3. Read [GJDensityIntervals.lean](lean/GJDensityIntervals.lean) for GJ.conjectureC and GJ.linear_interval_density_zero. The proof covers all ambient dimensions.
4. Extract the archive and run the verification from lean/ with the toolchain in VERIFY.md. The replay uses 12 project modules and checks all 130 declarations, including generated auxiliaries.

I used AI assistance for the argument, literature search, formal proof and writing. Independent review and assessment of priority remain open.
