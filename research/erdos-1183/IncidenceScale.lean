import LocalDeletionScales
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Uniform numerical room for collision payments

After all constants have been fixed, the prescribed pair and triple
fees, the matrix-class and stage descriptions, the omission count,
the prefix error and the restoration of erased sentinel factors all
fit in half of m^0.988 bits. The same total is bounded by any fixed
positive fraction of m. At every stage above floor(0.990 log₂ m)
through the horizon, the cumulative cubic saving covers this amount.
-/

set_option autoImplicit false
open Real Filter
open LocalDeletion.Marker.Scale (dominate)
noncomputable section

namespace Incidence

/-- One allowance for all polynomial match choices. -/
def matchBits (m : ℕ) : ℝ := 18 * logb 2 m

/-- The last square accounts for the overhead in three-site
interpolation at all stages up to the signing horizon. -/
def eventBits (C : ℝ) (m : ℕ) : ℝ :=
  C * (m : ℝ) ^ (9/10 : ℝ) + 55 * (logb 2 m)^2 + matchBits m

/-- All classes and stages, with one further index for the high
sentinel count over all classes together. -/
def indexBits (C : ℝ) (m : ℕ) : ℝ :=
  C * (m : ℝ) ^ (9/10 : ℝ) + (logb 2 m + 2)

/-- Upper bound on the sentinel, omission and late-prefix costs
together with both descriptions. -/
def total (C : ℝ) (m : ℕ) : ℝ :=
  (6*C+80) * (m : ℝ)^(985/1000 : ℝ)

def cutoff (m : ℕ) : ℕ := ⌊(990/1000 : ℝ) * logb 2 m⌋₊

structure Scale (a C : ℝ) (m : ℕ) : Prop where
  large : 2 ≤ m
  logLarge : 4000 ≤ logb 2 m
  logSmall : logb 2 m ≤ (m:ℝ)^(1/1000 : ℝ)
  power : 6144 ≤ (m:ℝ)^(1/1000 : ℝ)
  pilot : total C m ≤ a*m
  horizon : total C m ≤ (m:ℝ)/2000
  early : total C m ≤ (m:ℝ)^(988/1000 : ℝ)/2

variable {a C : ℝ} {m j : ℕ}

private theorem log_small : ∀ᶠ x : ℝ in atTop, logb 2 x ≤ x^(1/1000 : ℝ) := by
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have h := dominate (by norm_num : (1/2000:ℝ) < 1/1000) 2000 h2
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with x hx hx0
  have he := log_le_sub_one_of_pos (rpow_pos_of_pos hx0 (1/2000:ℝ))
  rw [log_rpow hx0] at he
  rw [logb,div_le_iff₀ h2]
  linarith

theorem scale_eventually (ha : 0 < a) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, Scale a C m := by
  have h := dominate (by norm_num : (985/1000:ℝ) < 1) (6*C+80) ha
  have h' := dominate (by norm_num : (985/1000:ℝ) < 1) (6*C+80)
    (by norm_num : (0:ℝ) < 1/2000)
  have h'' := dominate (by norm_num : (985/1000:ℝ) < 988/1000) (6*C+80)
    (by norm_num : (0:ℝ) < 1/2)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    ht.eventually ((tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).eventually
      (eventually_ge_atTop 4000)), ht.eventually log_small,
    ht.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).eventually
      (eventually_ge_atTop 6144)), ht.eventually h, ht.eventually h', ht.eventually h'']
    with m hm hl hs hp ha' hb hc
  rw [rpow_one] at ha' hb
  exact ⟨hm,hl,hs,hp,ha',by unfold total; linarith,by unfold total; linarith⟩

namespace Scale
variable (s : Scale a C m)
include s

theorem one : (1:ℝ) ≤ m := by
  exact_mod_cast (show 1 ≤ m from le_trans (by decide) s.large)

theorem pos : (0:ℝ) < m := zero_lt_one.trans_le s.one

theorem log_nonneg' : 0 ≤ logb 2 m := logb_nonneg (by norm_num) s.one

theorem cutoff_low : (80:ℕ) ≤ cutoff m := by
  exact Nat.le_floor (by push_cast; linarith [s.logLarge])

theorem cutoff_lt {i : ℕ} (hi : logb 2 m - 19 < i) : cutoff m < i := by
  have h := Nat.floor_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 990/1000) s.log_nonneg')
  apply (Nat.cast_lt (α:=ℝ)).mp
  unfold cutoff
  linarith [s.logLarge]

theorem match_nonneg : 0 ≤ matchBits m := mul_nonneg (by norm_num) s.log_nonneg'

theorem event_nonneg (hC : 0 ≤ C) : 0 ≤ eventBits C m :=
  add_nonneg (by positivity) s.match_nonneg

theorem power_small {e : ℝ} (he : e ≤ 985/1000) :
    (m:ℝ)^e ≤ (m:ℝ)^(985/1000:ℝ) :=
  rpow_le_rpow_of_exponent_le s.one he

theorem log_fee : logb 2 m ≤ (m:ℝ)^(985/1000 : ℝ) :=
  s.logSmall.trans (s.power_small (by norm_num))

theorem log_square : (logb 2 m)^2 ≤ (m:ℝ)^(985/1000 : ℝ) := by
  have h := mul_self_le_mul_self s.log_nonneg' s.logSmall
  rw [← sq, ← rpow_add s.pos] at h
  exact h.trans (s.power_small (by norm_num))


/-- A uniform logarithmic term of order m^0.975 log₂ m can be
absorbed by the same allowance as the sentinel count. -/
theorem late_log :
    (m:ℝ)^(975/1000:ℝ) * logb 2 m ≤ (m:ℝ)^(985/1000:ℝ) := by
  refine (mul_le_mul_of_nonneg_left s.logSmall (by positivity :
    0 ≤ (m:ℝ)^(975/1000:ℝ))).trans ?_
  rw [← rpow_add s.pos]
  exact s.power_small (by norm_num)

theorem allowance (hC : 0 ≤ C) :
    4*C * (m:ℝ)^(985/1000 : ℝ) + 3 + (eventBits C m + indexBits C m) ≤ total C m := by
  have h₁ := mul_le_mul_of_nonneg_left (s.power_small (by norm_num : (9/10:ℝ) ≤ 985/1000)) hC
  have h₂ := one_le_rpow s.one (by norm_num : (0:ℝ) ≤ 985/1000)
  unfold eventBits indexBits matchBits total
  linarith only [s.log_fee,s.log_square,h₁,h₂]

theorem descriptions (hC : 0 ≤ C) :
    eventBits C m + indexBits C m ≤ total C m := by
  linarith [s.allowance hC,show 0 ≤ 4*C * (m:ℝ)^(985/1000 : ℝ) by positivity]

/-- Uniform in the stage. Its denominator is bounded by log₂ m. -/
theorem late (hj : cutoff m < j) (hj' : (j:ℝ) ≤ logb 2 m) :
    total C m ≤ (2:ℝ)^j / (12288 * j) := by
  have hm := s.pos
  have hj0 : 0 < j := (Nat.zero_le _).trans_lt hj
  have hl : (m:ℝ)^(990/1000:ℝ) ≤ (2:ℝ)^j := by
    rw [← rpow_natCast,← logb_le_iff_le_rpow (by norm_num) (by positivity),
      logb_rpow_eq_mul_logb_of_pos s.pos]
    have h := Nat.lt_floor_add_one ((990/1000:ℝ)*logb 2 m)
    have hc : (cutoff m:ℝ) + 1 ≤ j := by exact_mod_cast hj
    exact h.le.trans hc
  refine s.early.trans ?_
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hl
  have h := mul_le_mul_of_nonneg_left (hj'.trans s.logSmall)
    (show 0 ≤ 6144 * (m:ℝ)^(988/1000:ℝ) by positivity)
  have g := mul_le_mul_of_nonneg_right s.power
    (show 0 ≤ (m:ℝ)^(988/1000:ℝ) * (m:ℝ)^(1/1000:ℝ) by positivity)
  rw [← mul_assoc, ← mul_assoc, ← rpow_add s.pos, ← rpow_add s.pos,
    show (1/1000:ℝ) + 988/1000 + 1/1000 = 990/1000 by norm_num] at g
  linarith only [h,g]

end Scale
#print axioms scale_eventually
#print axioms Scale.allowance
#print axioms Scale.late
end Incidence
