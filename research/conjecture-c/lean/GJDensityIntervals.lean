import GJProjectionSizes

open Filter Topology
namespace GJ

/-! # The dyadic interval conjecture and arbitrary proportional intervals

These consequences use only the global density-zero limit. All counts use
closed intervals, exactly as in §6 of Groenland and Johnston. -/

variable {H : ℕ → Finset ℕ}

/-- At every fixed dyadic scale, the fraction attained tends to zero. -/
theorem dyadic_density_zero
    (h : Tendsto (fun k : ℕ => ((H k).card : ℝ) / 2 ^ k) atTop (𝓝 0)) (M : ℕ) :
    Tendsto (fun k : ℕ =>
      (((H k).filter fun t => t ≤ 2 ^ (k - M)).card : ℝ) / 2 ^ (k - M)) atTop (𝓝 0) := by
  have hu := h.mul_const (2 ^ M)
  rw [zero_mul] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards with k
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  · filter_upwards [eventually_ge_atTop M] with k hk
    have hp : (2 : ℝ) ^ (k - M) = 2 ^ k / 2 ^ M :=
      (pow_sub₀ 2 (by positivity) hk).trans (div_eq_mul_inv _ _).symm
    rw [hp, div_div_eq_mul_div, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _))
        (by positivity)) (by positivity)

/-- Conjecture C as stated, with ε = 1/2 and k₀ chosen at least M. -/
theorem conjectureC_of_density_zero
    (h : Tendsto (fun k : ℕ => ((H k).card : ℝ) / 2 ^ k) atTop (𝓝 0)) (M : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ k₀ : ℕ, M ≤ k₀ ∧ ∀ k ≥ k₀,
      (((H k).filter fun t => t ≤ 2 ^ (k - M)).card : ℝ) ≤ (1 - ε) * 2 ^ (k - M) := by
  have hu := (dyadic_density_zero h M).eventually_lt_const
    (sub_pos.mpr (one_half_lt_one : (1 : ℝ) / 2 < 1))
  obtain ⟨k₀, hk⟩ := eventually_atTop.mp ((eventually_ge_atTop M).and hu)
  refine ⟨1 / 2, by positivity, k₀, (hk k₀ le_rfl).1, fun k hkk => ?_⟩
  exact ((div_lt_iff₀ (by positivity)).mp (hk k hkk).2).le

/-- The follow-up question. The fraction tends to zero in every interval of
fixed positive relative width. No restriction to dyadic endpoints is needed. -/
theorem interval_density_zero
    (h : Tendsto (fun k : ℕ => ((H k).card : ℝ) / 2 ^ k) atTop (𝓝 0))
    {α β : ℝ} (hab : α < β) :
    Tendsto (fun k : ℕ =>
      (((H k).filter fun t : ℕ => α * 2 ^ k ≤ (t : ℝ) ∧ (t : ℝ) ≤ β * 2 ^ k).card : ℝ)
        / ((β - α) * 2 ^ k)) atTop (𝓝 0) := by
  have hu := h.div_const (β - α)
  rw [zero_div] at hu
  have hd := sub_pos.mpr hab
  refine squeeze_zero ?_ ?_ hu
  · intro k
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  · intro k
    rw [mul_comm (β - α), div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _))
        (by positivity)) hd.le

/-- Groenland and Johnston's Conjecture C, for all ambient dimensions. -/
theorem conjectureC (M : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ k₀ : ℕ, M ≤ k₀ ∧ ∀ k ≥ k₀,
      (((linearSizes k).filter fun t => t ≤ 2 ^ (k - M)).card : ℝ) ≤
        (1 - ε) * 2 ^ (k - M) :=
  conjectureC_of_density_zero linear_density_zero M

/-- The full vanishing-density conclusion on the conjectured initial interval. -/
theorem linear_dyadic_density_zero (M : ℕ) :
    Tendsto (fun k : ℕ =>
      (((linearSizes k).filter fun t => t ≤ 2 ^ (k - M)).card : ℝ) /
        2 ^ (k - M)) atTop (𝓝 0) :=
  dyadic_density_zero linear_density_zero M

/-- A positive answer to the question immediately after Conjecture C.
Here α < β suffices, so this covers in particular 0 < α < β < 1. -/
theorem linear_interval_density_zero {α β : ℝ} (hab : α < β) :
    Tendsto (fun k : ℕ =>
      (((linearSizes k).filter fun t : ℕ =>
        α * 2 ^ k ≤ (t : ℝ) ∧ (t : ℝ) ≤ β * 2 ^ k).card : ℝ)
        / ((β - α) * 2 ^ k)) atTop (𝓝 0) :=
  interval_density_zero linear_density_zero hab

/-- The affine version of Conjecture C. -/
theorem affine_conjectureC (M : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ k₀ : ℕ, M ≤ k₀ ∧ ∀ k ≥ k₀,
      (((affineSizes k).filter fun t => t ≤ 2 ^ (k - M)).card : ℝ) ≤
        (1 - ε) * 2 ^ (k - M) :=
  conjectureC_of_density_zero affine_density_zero M

/-- The vanishing-density conclusion on every proportional interval for affine flats. -/
theorem affine_interval_density_zero {α β : ℝ} (hab : α < β) :
    Tendsto (fun k : ℕ =>
      (((affineSizes k).filter fun t : ℕ =>
        α * 2 ^ k ≤ (t : ℝ) ∧ (t : ℝ) ≤ β * 2 ^ k).card : ℝ)
        / ((β - α) * 2 ^ k)) atTop (𝓝 0) :=
  interval_density_zero affine_density_zero hab

#print axioms conjectureC
#print axioms linear_dyadic_density_zero
#print axioms linear_interval_density_zero
#print axioms affine_conjectureC
#print axioms affine_interval_density_zero

end GJ
