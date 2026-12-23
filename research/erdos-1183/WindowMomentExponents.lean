import WindowMomentMonitor
import MonitorExpDefs

/-!
# Numerical prefix caps for the deterministic schedule

At a late stage the growth of the individual row allowance costs at
most 1700 m^.985 bits. At an early stage, even adding the full bound
3080·2^j on the cubic correction leaves room in m^.992/2. The extra
m^.997 saving for the marker-poor tier therefore pays at least half
of that tier's saving. These estimates are uniform in the matrix
exponent, the step, the interval size and the number of later stages.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

open Filter Real MonitorExp
namespace Schedule

/-- The contribution of the individual row allowance above its base. -/
def allowance (m j : ℕ) : ℝ := (1 + 8 * (j : ℝ)) * r m + 3 * r m

/-- The cap can be used at every stage up to the full cubic horizon. -/
theorem allowance_bound {m j : ℕ} (hm : 1 ≤ m) (hj : (j : ℝ) ≤ logb 2 m) :
    allowance m j ≤ 1700 * (m : ℝ) ^ (0.985 : ℝ) := by
  have hl : (1 : ℝ) / 2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith only [h]
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hh : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have ha := one_le_rpow hh (by norm_num : (0 : ℝ) ≤ 0.010)
  have hlog : logb 2 (m : ℝ) ≤ 200 * (m : ℝ) ^ (0.010 : ℝ) := by
    rw [logb, div_le_iff₀ (by linarith only [hl] : (0 : ℝ) < log 2)]
    have h1 := log_le_rpow_div hp.le (by norm_num : (0 : ℝ) < 0.010)
    have h2 := mul_le_mul_of_nonneg_left hl (rpow_nonneg hp.le (0.010 : ℝ))
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.010)] at h1
    linarith only [h1, h2]
  have hsum : 1 + 8 * (j : ℝ) + 3 ≤ 1700 * (m : ℝ) ^ (0.010 : ℝ) := by
    linarith only [hj, hlog, ha]
  have h := mul_le_mul_of_nonneg_right hsum (rpow_nonneg hp.le (0.975 : ℝ))
  rw [add_mul, mul_assoc (1700 : ℝ), ← rpow_add hp,
    show (0.010 : ℝ) + 0.975 = 0.985 by norm_num] at h
  exact h

/-- A single scale cutoff makes every early correction affordable. -/
theorem early_room :
    ∀ᶠ m : ℕ in atTop,
      4780 * (m : ℝ) ^ (0.990 : ℝ) ≤ (m : ℝ) ^ (0.992 : ℝ) / 2 := by
  have hd := LocalDeletion.Marker.Scale.dominate
    (by norm_num : (0.990 : ℝ) < 0.992) 4780 (by norm_num : (0 : ℝ) < 1 / 2)
  have ht : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  simpa only [one_div, inv_mul_eq_div] using ht.eventually hd

theorem early_allowance {m j : ℕ} {D : ℝ} (hm : 1 ≤ m)
    (hroom : 4780 * (m : ℝ) ^ (0.990 : ℝ) ≤ (m : ℝ) ^ (0.992 : ℝ) / 2)
    (hj : (j : ℝ) ≤ logb 2 m) (hj' : (j : ℝ) ≤ 0.990 * logb 2 m)
    (hd : D ≤ 3080 * (2 : ℝ) ^ j) :
    allowance m j + D ≤ (m : ℝ) ^ (0.992 : ℝ) / 2 := by
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hh : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hj2 : (2 : ℝ) ^ j ≤ (m : ℝ) ^ (0.990 : ℝ) := by
    rw [← rpow_natCast, ← le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2)
      (rpow_pos_of_pos hp _), logb_rpow_eq_mul_logb_of_pos hp]
    exact hj'
  have hexp := rpow_le_rpow_of_exponent_le hh (by norm_num : (0.985 : ℝ) ≤ 0.990)
  linarith only [hroom, hj2, hexp, hd, allowance_bound hm hj]

/-- Supplying this quantity as the schedule's late cap automatically
gives the form required by the incidence comparison. -/
def lateCap (m j : ℕ) (B D : ℝ) := B + allowance m j + D

theorem lateCap_le {m j : ℕ} {C : ℝ} (hm : 1 ≤ m) (hj : (j : ℝ) ≤ logb 2 m)
    (hc : 1700 ≤ C) (B D : ℝ) :
    lateCap m j B D ≤ B + D + C * (m : ℝ) ^ (0.985 : ℝ) := by
  have he := (allowance_bound hm hj).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))
  unfold lateCap
  linarith only [he]

variable {V Q : Type} {d k : ℕ} (S : Schedule V Q d k)

/-- The initial through exponent for the regular tiers. -/
def tierBase (m : ℕ) (x : Fin d) : ℝ :=
  if S.supply x then S.B x else S.B x - (m : ℝ) ^ (0.997 : ℝ)

def incoming (m j : ℕ) (x : Fin d) : ℝ :=
  S.tierBase m x + (1 + 8 * (j : ℝ)) * r m

/-- The exact allowance from the individual monitor and the actual
cubic divisor correction suffice in all three routes. -/
theorem prefix_exponent {m j : ℕ} {D : ℝ} (x : Fin d)
    (hm : 1 ≤ m)
    (hroom : 4780 * (m : ℝ) ^ (0.990 : ℝ) ≤ (m : ℝ) ^ (0.992 : ℝ) / 2)
    (h0 : (S.i₀ : ℝ) ≤ 0.990 * logb 2 m)
    (hj : (j : ℝ) ≤ logb 2 m)
    (hd : D ≤ 3080 * (2 : ℝ) ^ j)
    (hpoor : S.poor ≤ (m : ℝ) ^ (0.997 : ℝ) / 2)
    (hv : (m : ℝ) ^ (0.992 : ℝ) ≤ S.v)
    (hlate : S.i₀ < j → lateCap m j (S.B x) D ≤ S.late x j) :
    S.incoming m j x + 3 * r m + D ≤ S.prefixCap x j := by
  have hh : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have he : S.incoming m j x + 3 * r m + D = S.tierBase m x + (allowance m j + D) := by
    unfold incoming allowance
    ring
  rw [he, prefixCap]
  split
  next h =>
    refine le_trans ?_ (hlate h)
    have hb : S.tierBase m x ≤ S.B x := by
      unfold tierBase
      split
      · exact le_rfl
      · exact sub_le_self _ (by positivity)
    unfold lateCap
    linarith only [hb]
  next h =>
    have hj' : (j : ℝ) ≤ S.i₀ := Nat.cast_le.mpr (le_of_not_gt h)
    have hcost := early_allowance hm hroom hj (hj'.trans h0) hd
    unfold tierBase
    by_cases hs : S.supply x
    · simp only [if_pos hs]
      linarith only [hcost, hv]
    · simp only [if_neg hs]
      have hgap := rpow_le_rpow_of_exponent_le hh (by norm_num : (0.992 : ℝ) ≤ 0.997)
      linarith only [hcost, hgap, hpoor]

#print axioms allowance_bound
#print axioms early_room
#print axioms lateCap_le
#print axioms prefix_exponent

end Schedule
end WindowMoment
