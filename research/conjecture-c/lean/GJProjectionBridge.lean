import GJProjectionSizes
open Finset Filter Topology Module
namespace GJ
noncomputable section

/-!
# Statement check in ordinary set notation

The two size families, defined with finite Boolean parameterizations,
are exactly the sets of cardinalities of intersections in real space.
Every finite range and Boolean encoding disappears from the final
statements. The only dimension conditions are n ≥ k and dim V = k.
-/

variable {k n : ℕ}

/-- The set {0,1}ⁿ in ℝⁿ. -/
def realCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i = 0 ∨ x i = 1}

theorem mem_realCube {y : Fin n → ℝ} :
    y ∈ realCube n ↔ ∃ x : Fin n → Bool, cubePoint x = y := by
  constructor
  · intro hy
    refine ⟨fun i => decide (y i = 1), ?_⟩
    funext i
    rcases hy i with hi | hi <;> simp [cubePoint, hi]
  · rintro ⟨x, rfl⟩ i
    simp [cubePoint]

theorem finite_realCube (n : ℕ) : (realCube n).Finite := by
  have h : realCube n = Set.range cubePoint := by
    ext y
    exact mem_realCube
  rw [h]
  exact Set.finite_range _

theorem real_cube_slice (V : Submodule ℝ (Fin n → ℝ)) (w : Fin n → ℝ) :
    ({y | y - w ∈ V} ∩ realCube n).ncard = (affineIntersection V w).card := by
  have himage : {y | y - w ∈ V} ∩ realCube n =
      cubePoint '' (↑(affineIntersection V w) : Set (Fin n → Bool)) := by
    ext y
    constructor
    · rintro ⟨h, hy⟩
      obtain ⟨x, rfl⟩ := mem_realCube.mp hy
      exact ⟨x, (mem_affineIntersection V w x).mpr h, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(mem_affineIntersection V w x).mp hx, mem_realCube.mpr ⟨x, rfl⟩⟩
  rw [himage, Set.ncard_image_of_injective _ cubePoint_injective, Set.ncard_coe_finset]

theorem real_cube_intersection (V : Submodule ℝ (Fin n → ℝ)) :
    ((V : Set (Fin n → ℝ)) ∩ realCube n).ncard = (intersection V).card := by
  have h0 : affineIntersection V 0 = intersection V := by
    ext x
    simp
  simpa [h0] using real_cube_slice V 0

private theorem ambient_le (V : Submodule ℝ (Fin n → ℝ)) (hk : finrank ℝ V = k) :
    k ≤ n := by
  simpa [finrank_pi, hk] using V.finrank_le

/-- The union in the original question with no cutoff on n or t. -/
theorem linearSizes_spec (k : ℕ) :
    (↑(linearSizes k) : Set ℕ) =
      {t | ∃ n ≥ k, ∃ V : Submodule ℝ (Fin n → ℝ), finrank ℝ V = k ∧
        ((V : Set (Fin n → ℝ)) ∩ realCube n).ncard = t} := by
  ext t
  rw [Finset.mem_coe, mem_linearSizes, Set.mem_setOf]
  constructor
  · rintro ⟨n, V, hk, rfl⟩
    exact ⟨n, ambient_le V hk, V, hk, real_cube_intersection V⟩
  · rintro ⟨n, _, V, hk, rfl⟩
    exact ⟨n, V, hk, (real_cube_intersection V).symm⟩

theorem affineSizes_spec (k : ℕ) :
    (↑(affineSizes k) : Set ℕ) =
      {t | ∃ n ≥ k, ∃ (V : Submodule ℝ (Fin n → ℝ)) (w : Fin n → ℝ), finrank ℝ V = k ∧
        ({y | y - w ∈ V} ∩ realCube n).ncard = t} := by
  ext t
  rw [Finset.mem_coe, mem_affineSizes, Set.mem_setOf]
  constructor
  · rintro ⟨n, V, w, hk, rfl⟩
    exact ⟨n, ambient_le V hk, V, w, hk, real_cube_slice V w⟩
  · rintro ⟨n, _, V, w, hk, rfl⟩
    exact ⟨n, V, w, hk, (real_cube_slice V w).symm⟩

/-- A statement without any finite-set encoding of vectors or sizes. -/
theorem real_cube_density_zero :
    Tendsto (fun k : ℕ =>
      (({t : ℕ | ∃ n ≥ k, ∃ V : Submodule ℝ (Fin n → ℝ), finrank ℝ V = k ∧
        ((V : Set (Fin n → ℝ)) ∩ realCube n).ncard = t}.ncard : ℝ) / 2 ^ k))
      atTop (𝓝 0) := by
  simpa only [← linearSizes_spec, Set.ncard_coe_finset] using linear_density_zero

/-- The same conclusion for all translates of the subspaces. -/
theorem real_affine_density_zero :
    Tendsto (fun k : ℕ =>
      (({t : ℕ | ∃ n ≥ k, ∃ (V : Submodule ℝ (Fin n → ℝ)) (w : Fin n → ℝ),
        finrank ℝ V = k ∧ ({y | y - w ∈ V} ∩ realCube n).ncard = t}.ncard : ℝ) / 2 ^ k))
      atTop (𝓝 0) := by
  simpa only [← affineSizes_spec, Set.ncard_coe_finset] using affine_density_zero

#print axioms real_affine_density_zero
#print axioms linearSizes_spec
#print axioms affineSizes_spec
#print axioms real_cube_density_zero
end
end GJ
