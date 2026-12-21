import GJProjection
import GJCore
import GJDensity

/-!
# Intersection sizes across all ambient dimensions

For each fixed k the family includes every real k-dimensional linear
subspace, or every translate of such a subspace, in all dimensions n.
The two membership lemmas eliminate the finite-range cutoff used in
the definitions. The cutoff excludes no intersection size.
-/

open Finset Filter Topology Module
namespace GJ
noncomputable section

/-- All attainable linear intersection sizes in dimension k. -/
def linearSizes (k : ℕ) : Finset ℕ := by
  classical
  exact (range (2^k + 1)).filter fun t =>
    ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)), finrank ℝ V = k ∧ (intersection V).card = t

/-- All attainable affine intersection sizes in dimension k. -/
def affineSizes (k : ℕ) : Finset ℕ := by
  classical
  exact (range (2^k + 1)).filter fun t =>
    ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (w : Fin n → ℝ),
      finrank ℝ V = k ∧ (affineIntersection V w).card = t

variable {k t : ℕ}

theorem hits_le_cube {ι : Type*} (a : ι → Fin k → ℝ) (b : ι → ℝ) :
    (hits a b).card ≤ 2 ^ k := by
  simpa [Fintype.card_fun] using Finset.card_le_univ (hits a b)

theorem mem_linearSizes : t ∈ linearSizes k ↔
    ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)), finrank ℝ V = k ∧
      (intersection V).card = t := by
  classical
  rw [linearSizes, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨n, V, hk, rfl⟩ := h
  obtain ⟨a, ha⟩ := projection V hk
  rw [ha]
  exact mem_range.mpr (Nat.lt_succ_of_le (hits_le_cube a 0))

theorem mem_affineSizes : t ∈ affineSizes k ↔
    ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (w : Fin n → ℝ),
      finrank ℝ V = k ∧ (affineIntersection V w).card = t := by
  classical
  rw [affineSizes, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨n, V, w, hk, rfl⟩ := h
  obtain ⟨a, b, ha⟩ := affine_projection V hk w
  rw [ha]
  exact mem_range.mpr (Nat.lt_succ_of_le (hits_le_cube a b))

theorem linear_subset_affine (k : ℕ) : linearSizes k ⊆ affineSizes k := by
  intro t ht
  obtain ⟨n, V, hk, rfl⟩ := mem_linearSizes.mp ht
  have h0 : affineIntersection V 0 = intersection V := by
    ext x
    simp
  exact mem_affineSizes.mpr ⟨n, V, 0, hk, by rw [h0]⟩

theorem affine_certificate (k t : ℕ) (ht : t ∈ affineSizes k) :
    ∃ B : ℕ, (B + 4) * t ^ 2 ≤ 4 * (2 ^ k) ^ 2 ∧
      ∃ powers : List ℕ, powers.length ≤ 2 ^ B ∧
        (powers.map (fun e => 2 ^ e)).sum = t := by
  obtain ⟨n, V, w, hk, rfl⟩ := mem_affineSizes.mp ht
  obtain ⟨a, b, ha⟩ := affine_projection V hk w
  obtain ⟨B, _, hB⟩ := core_bound a
  rw [ha]
  exact ⟨B, by simpa only [Fintype.card_fin] using hB b⟩

theorem linear_certificate (k t : ℕ) (ht : t ∈ linearSizes k) :
    ∃ B : ℕ, (B + 4) * t ^ 2 ≤ 4 * (2 ^ k) ^ 2 ∧
      ∃ powers : List ℕ, powers.length ≤ 2 ^ B ∧
        (powers.map (fun e => 2 ^ e)).sum = t :=
  affine_certificate k t (linear_subset_affine k ht)

/-- The proportion of attainable sizes goes to zero for real affine flats. -/
theorem affine_density_zero :
    Tendsto (fun k : ℕ => ((affineSizes k).card : ℝ) / 2 ^ k) atTop (𝓝 0) :=
  density_zero affineSizes affine_certificate

/-- A density-zero strengthening of Groenland and Johnston's Conjecture C. -/
theorem linear_density_zero :
    Tendsto (fun k : ℕ => ((linearSizes k).card : ℝ) / 2 ^ k) atTop (𝓝 0) :=
  density_zero linearSizes linear_certificate

#print axioms mem_linearSizes
#print axioms mem_affineSizes
#print axioms affine_density_zero
#print axioms linear_density_zero

end
end GJ
