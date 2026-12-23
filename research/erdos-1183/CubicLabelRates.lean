import CubicLabelHorizon

/-!
# Uniform rates for the explicit moduli

The normalized logarithmic budget is nonnegative and at most a fixed
multiple of `2^i`. The individual and cumulative savings are explicit
multiples of `2^i/i`, uniformly in all choices of the complementary
divisors. The initial stages are included in both sums.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel.Supply
open Finset Real
noncomputable section

variable {i : ℕ} {a : ℕ → ℕ}

theorem logRatio_rate (hi : 40 ≤ i) :
    logRatio (modulus i) ≤ -((2 : ℝ) ^ i / (6144 * i)) := by
  have hi' : 0 < i := by omega
  have h : (2 : ℝ) ^ i ≤ 384 * i * width (modulus i) := by
    exact_mod_cast (width_rates hi').1
  apply (logRatio_saving (modulus_valid i) (modulus_large i hi)).trans
  rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem normalizer_rate (hi : 40 ≤ i) :
    normalizer (modulus i) (mesh (modulus i)) ≤ (2 : ℝ) ^ (-((2 : ℝ) ^ i / (6144 * i))) :=
  (logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (normalizer_pos (modulus_valid i).pos (mesh_pos _))).mp (logRatio_rate hi)

theorem weight_rate (ha : ∀ j ∈ Icc 1 i, a j ∈ (modulus j).divisors) :
    0 ≤ ∑ j ∈ Icc 1 i, logWeight (modulus j) (a j) ∧
    (∑ j ∈ Icc 1 i, logWeight (modulus j) (a j)) ≤ 3080 * (2 : ℝ) ^ i := by
  obtain ⟨h₁,h₂⟩ := cumulative_bounds (Icc 1 i) (fun j _ => modulus_valid j) ha
  refine ⟨h₁, h₂.trans ?_⟩
  change 4 * volume i ≤ _
  linarith [volume_high i]

lemma early_bound : (∑ j ∈ range 40, (width (modulus j) : ℝ)) ≤ 40 * (2 : ℝ) ^ (40 : ℕ) := by
  calc
    _ ≤ ∑ _j ∈ range 40, (2 : ℝ) ^ (40 : ℕ) := by
      apply sum_le_sum
      intro j hj
      rw [width_eq]
      exact_mod_cast (stage_spec j).count.trans
        (Nat.pow_le_pow_right (by decide) (mem_range.mp hj).le)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]; norm_num

lemma early_rate (hi : 80 ≤ i) :
    (∑ j ∈ range 40, (width (modulus j) : ℝ)) ≤ (2 : ℝ) ^ i / (12288 * i) := by
  have hi' : 0 < i := by omega
  have h := grows_linearly (12288 * 40 * 2 ^ 40) 80 (by decide) (by decide) i hi
  apply early_bound.trans
  rw [le_div_iff₀ (by positivity)]
  have he : (12288 * 40 * (2 : ℝ) ^ (40 : ℕ)) * i ≤ 2 ^ i := by exact_mod_cast h
  exact le_trans (le_of_eq (by ring)) he

theorem cumulative_rate (hi : 80 ≤ i) (ha : ∀ j ∈ Icc 1 i, a j ∈ (modulus j).divisors) :
    (∑ j ∈ Icc 1 i, logWeight (modulus j) (a j)) -
      (∑ j ∈ Icc 1 i, logMass (modulus j) (a j)) ≤ -((2 : ℝ) ^ i / (12288 * i)) := by
  have hi' : 0 < i := by omega
  have hl := cumulative_gap (Icc 1 i) (range 40) (fun j _ => modulus_valid j) ha
    (fun j _ h => modulus_large j (by rw [mem_range] at h; omega))
    (y := i) (mem_Icc.mpr ⟨hi', le_rfl⟩) (by rw [mem_range]; omega)
  have h : (2 : ℝ) ^ i ≤ 384 * i * width (modulus i) := by
    exact_mod_cast (width_rates hi').1
  have ht : (2 : ℝ) ^ i / (12288 * i) ≤ width (modulus i) / (32 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact hl.trans (by linarith [early_rate hi])

#print axioms normalizer_rate
#print axioms weight_rate
#print axioms cumulative_rate

end
end Erdos1183.CubicLabel.Supply
