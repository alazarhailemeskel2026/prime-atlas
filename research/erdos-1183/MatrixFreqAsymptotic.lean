import MatrixFreqUniform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Summing the suffix estimates

The polynomial factor in the finite-grid discrepancy bound is harmless
because all retained scales are separated from the top of the window by
at least m^(3/4). The estimate is uniform in the number of coordinates,
in the allowed lists of tests, and in the frequency denominator.
-/

set_option autoImplicit false

namespace MatrixFreq
noncomputable section
open Filter Finset
open scoped Topology

def layer (m l : ℕ) := (24 + 48*(m:ℝ)) * (2:ℝ)^(-((m-l:ℕ):ℝ)/3)

private theorem small_tail :
    Tendsto (fun m : ℕ => 288 * ((m:ℝ)^4 * (2:ℝ)^(-((m:ℝ)^(3/4:ℝ))/3))) atTop (𝓝 0) := by
  have hr : 0 < Real.log 2 / 3 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((4:ℝ)/(3/4)) (Real.log 2 / 3) hr).comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4))
  have ht := (he.comp tendsto_natCast_atTop_atTop).const_mul (288:ℝ)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards with m
  simp only [Function.comp_apply,← Real.rpow_mul (Nat.cast_nonneg m),
    show (3/4:ℝ)*(4/(3/4)) = 4 by norm_num]
  rw [show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  congr 3
  ring

private theorem charge_le (m : ℕ) (hm : 1 ≤ m) (x : ℝ) (hx : 0 ≤ x)
    (h : 288*((m:ℝ)^4 * x) ≤ 1) :
    ((m:ℝ)+1) * ((24+48*(m:ℝ))*x) ≤ allowance m := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := zero_lt_one.trans_le h1
  rw [allowance,le_div_iff₀ (by positivity)]
  have hu : (m:ℝ)+1 ≤ 2*m := by linarith
  have hv : 24+48*(m:ℝ) ≤ 72*m := by linarith
  calc
    _ ≤ (2*(m:ℝ)) * (72*m*x) * ((m:ℝ)*(2*m)) :=
      mul_le_mul (mul_le_mul hu (mul_le_mul_of_nonneg_right hv hx) (by positivity)
        (by positivity)) (mul_le_mul_of_nonneg_left hu hp.le) (by positivity) (by positivity)
    _ = 288*((m:ℝ)^4 * x) := by ring
    _ ≤ 1 := h

theorem layer_sum :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S : Finset ℕ, (∀ l ∈ S, l ≤ m) →
      (∀ l ∈ S, ((m:ℝ)^(3/4:ℝ)) ≤ ((m-l:ℕ):ℝ)) →
      (∑ l ∈ S, layer m l) ≤ allowance m := by
  obtain ⟨m₀,h₀⟩ := eventually_atTop.mp
    (small_tail.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨max m₀ 1,?_⟩
  intro m hm S hb hr
  obtain ⟨hm',h1⟩ := max_le_iff.mp hm
  let x := (2:ℝ)^(-((m:ℝ)^(3/4:ℝ))/3)
  have hx : 0 ≤ x := by unfold x; positivity
  have hs : S ⊆ range (m+1) := fun l hl => mem_range.mpr (Nat.lt_succ_of_le (hb l hl))
  have hc : S.card ≤ m+1 := by simpa only [card_range] using card_le_card hs
  calc
    _ ≤ ∑ _l ∈ S, (24+48*(m:ℝ))*x := by
      refine sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hr l hl])
    _ = (S.card:ℝ) * ((24+48*(m:ℝ))*x) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((m:ℝ)+1) * ((24+48*(m:ℝ))*x) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ _ := charge_le m h1 x hx (h₀ m hm').le

#print axioms layer_sum
end
end MatrixFreq