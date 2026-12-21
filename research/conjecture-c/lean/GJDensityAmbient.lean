import GJProjectionSizes

/-!
# Intersection sizes in a fixed ambient cube, allowing all dimensions

The finite union of the first n+1 dimension families covers every size
from a subspace of the ambient n-cube. Their cumulative count is o(2^n).
-/

open Finset Filter Topology Module
namespace GJ
noncomputable section

/-- Cumulative counts of a family which is sparse at each dimension. -/
theorem ambient_density_zero {H F : ℕ → Finset ℕ}
    (h : Tendsto (fun k : ℕ => ((H k).card : ℝ) / 2 ^ k) atTop (𝓝 0))
    (hF : ∀ n, F n ⊆ (range (n + 1)).biUnion H) :
    Tendsto (fun n : ℕ => ((F n).card : ℝ) / 2 ^ n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro x hx
    filter_upwards with n
    exact hx.trans_le (by positivity)
  intro ε hε
  let δ := ε / 2 / 2
  have hδ : 0 < δ := half_pos (half_pos hε)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h.eventually_lt_const hδ)
  let S (n : ℕ) : ℝ := ∑ k ∈ range n, ((H k).card : ℝ)
  have bound (n : ℕ) (hn : M ≤ n) : S n ≤ S M + δ * 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ n hn ih =>
      have hp : ((H n).card : ℝ) < δ * 2 ^ n := (div_lt_iff₀ (by positivity)).mp (hM n hn)
      have hs : S (n + 1) = S n + (H n).card := sum_range_succ _ _
      rw [hs, pow_succ, ← mul_assoc, mul_two, ← add_assoc]
      exact add_le_add ih hp.le
  have hlim := (tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_two : (1 : ℝ) < 2)).const_div_atTop (S M)
  filter_upwards [eventually_ge_atTop M, hlim.eventually_lt_const (half_pos hε)] with n hn hs
  have hF' : ((F n).card : ℝ) ≤ S (n + 1) := by
    have hN : (F n).card ≤ ∑ k ∈ range (n + 1), (H k).card :=
      (card_le_card (hF n)).trans card_biUnion_le
    unfold S
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr hN
  have hδ' : δ * 2 = ε / 2 := div_mul_cancel₀ _ (by positivity)
  calc
    ((F n).card : ℝ) / 2 ^ n ≤ (S M + δ * 2 ^ (n + 1)) / 2 ^ n :=
      div_le_div_of_nonneg_right (hF'.trans (bound _ (Nat.le_succ_of_le hn))) (by positivity)
    _ = S M / 2 ^ n + ε / 2 := by
      rw [add_div, pow_succ', ← mul_assoc, hδ', mul_div_cancel_right₀ _ (by positivity)]
    _ < ε / 2 + ε / 2 := add_lt_add_right hs _
    _ = ε := add_halves ε

/-- Sizes obtained in the single n-cube by any real linear subspace. -/
def fixedLinearSizes (n : ℕ) : Finset ℕ := by
  classical
  exact (range (2 ^ n + 1)).filter fun t =>
    ∃ V : Submodule ℝ (Fin n → ℝ), (intersection V).card = t

/-- Sizes obtained in the single n-cube by any real affine subspace. -/
def fixedAffineSizes (n : ℕ) : Finset ℕ := by
  classical
  exact (range (2 ^ n + 1)).filter fun t =>
    ∃ (V : Submodule ℝ (Fin n → ℝ)) (w : Fin n → ℝ), (affineIntersection V w).card = t

theorem mem_fixedLinearSizes {n t : ℕ} : t ∈ fixedLinearSizes n ↔
    ∃ V : Submodule ℝ (Fin n → ℝ), (intersection V).card = t := by
  classical
  rw [fixedLinearSizes, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨V, rfl⟩ := h
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  simpa [Fintype.card_fun] using card_le_univ (intersection V)

theorem mem_fixedAffineSizes {n t : ℕ} : t ∈ fixedAffineSizes n ↔
    ∃ (V : Submodule ℝ (Fin n → ℝ)) (w : Fin n → ℝ), (affineIntersection V w).card = t := by
  classical
  rw [fixedAffineSizes, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨V, w, rfl⟩ := h
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  simpa [Fintype.card_fun] using card_le_univ (affineIntersection V w)

private theorem dim_mem_range {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) :
    finrank ℝ V ∈ range (n + 1) := by
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  simpa [finrank_pi] using V.finrank_le

/-- The number of different linear intersection sizes in the n-cube is o(2^n). -/
theorem fixed_linear_density_zero :
    Tendsto (fun n : ℕ => ((fixedLinearSizes n).card : ℝ) / 2 ^ n) atTop (𝓝 0) := by
  apply ambient_density_zero linear_density_zero
  intro n t ht
  obtain ⟨V, rfl⟩ := mem_fixedLinearSizes.mp ht
  exact mem_biUnion.mpr ⟨finrank ℝ V, dim_mem_range V, mem_linearSizes.mpr ⟨n, V, rfl, rfl⟩⟩

/-- The same holds after allowing translates. -/
theorem fixed_affine_density_zero :
    Tendsto (fun n : ℕ => ((fixedAffineSizes n).card : ℝ) / 2 ^ n) atTop (𝓝 0) := by
  apply ambient_density_zero affine_density_zero
  intro n t ht
  obtain ⟨V, w, rfl⟩ := mem_fixedAffineSizes.mp ht
  exact mem_biUnion.mpr
    ⟨finrank ℝ V, dim_mem_range V, mem_affineSizes.mpr ⟨n, V, w, rfl, rfl⟩⟩

#print axioms fixed_linear_density_zero
#print axioms fixed_affine_density_zero

end
end GJ
