import PilotTransferWidth

/-!
# A finite dyadic second-moment estimate

Only the finite interval from the first usable dyadic scale to a scale
dominating the maximum possible width is required. Truncating the
square at successive scales and telescoping avoids infinite sums. This
allows the argument to apply directly to the finite pilot boxes.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real PilotTransfer
open scoped Classical
noncomputable section

def dyadic (j : ℕ) : ℝ := (2:ℝ)^j

theorem dyadic_one (j : ℕ) : 1 ≤ dyadic j := one_le_pow₀ (by norm_num)

theorem dyadic_pos (j : ℕ) : 0 < dyadic j := zero_lt_one.trans_le (dyadic_one _)

theorem dyadic_step (j : ℕ) : dyadic (j+1) = 2 * dyadic j := pow_succ' _ _

variable {P : Profile} {D T : Finset ℤ} {F : Signs → ℝ} {ν : ℝ} {j m M N : ℕ}
  {l : ℤ} {b : Bool}

private def clipped (F : Signs → ℝ) (ν : ℝ) (j : ℕ) (w : Signs) : ℝ :=
  min (F w ^ 2) ((dyadic j ^ ν)^2)

private theorem clip_step (hf : ∀ w, 0 ≤ F w) (ν : ℝ) (j : ℕ) (w : Signs) :
    clipped F ν (j+1) w ≤ clipped F ν j w +
      (dyadic (j+1) ^ ν)^2 * (if dyadic j ^ ν < F w then 1 else 0) := by
  unfold clipped
  by_cases h : dyadic j ^ ν < F w
  · rw [if_pos h,mul_one]
    exact (min_le_right _ _).trans (le_add_of_nonneg_left
      (le_min (sq_nonneg _) (sq_nonneg _)))
  · rw [if_neg h,mul_zero,add_zero,min_eq_left (pow_le_pow_left₀ (hf w) (le_of_not_gt h) 2)]
    exact min_le_left _ _

private theorem telescoping (hν : ν ≤ 1) (j : ℕ) :
    (dyadic (j+1) ^ ν)^2 * (dyadic j)^(-250:ℝ) ≤ 8 / dyadic j - 8 / dyadic (j+1) := by
  have h₀ := dyadic_pos j
  have h₁ : dyadic (j+1)^ν ≤ dyadic (j+1) :=
    (rpow_le_rpow_of_exponent_le (dyadic_one _) hν).trans_eq (rpow_one _)
  have h₂ := rpow_le_rpow_of_exponent_le (dyadic_one j) (by norm_num : (-250:ℝ) ≤ -3)
  calc
    _ ≤ (dyadic (j+1))^2 * (dyadic j)^(-3:ℝ) :=
      mul_le_mul (pow_le_pow_left₀ (rpow_nonneg (dyadic_pos _).le _) h₁ _) h₂
        (rpow_nonneg h₀.le _) (sq_nonneg _)
    _ = _ := by
      rw [dyadic_step,rpow_neg h₀.le,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast]
      field_simp
      ring

private theorem clip_mean (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1) (hf : ∀ w, 0 ≤ F w)
    (hν : ν ≤ 1) (hm : m ≤ M)
    (ht : ∀ j, m ≤ j → j < M →
      siteProb P D (fun w => dyadic j ^ ν < F w) ≤ (dyadic j)^(-250:ℝ)) :
    siteMean P D (clipped F ν M) ≤ (dyadic m ^ ν)^2 + 8 / dyadic m - 8 / dyadic M := by
  induction M,hm using Nat.le_induction with
  | base =>
    rw [add_sub_cancel_right]
    refine le_trans (siteMean_mono hP D ?_) (siteMean_const P D ((dyadic m ^ ν)^2)).le
    intro w
    exact min_le_right _ _
  | succ j hj ih =>
    have hh := ih (fun k hk hk' => ht k hk (by omega))
    have hb := siteMean_mono hP D (clip_step hf ν j)
    rw [siteMean_add, siteMean_const_mul] at hb
    have hu := (mul_le_mul_of_nonneg_left (ht j hj (by omega))
      (sq_nonneg (dyadic (j+1) ^ ν))).trans (telescoping hν j)
    unfold siteProb at hu
    linarith

/-- The total cost beyond the first threshold is at most 8/2^m. -/
theorem dyadic_second (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1) (hf : ∀ w, 0 ≤ F w)
    (hν : ν ≤ 1) (hm : m ≤ M) (hM : ∀ w, F w ≤ dyadic M ^ ν)
    (ht : ∀ j, m ≤ j → j < M →
      siteProb P D (fun w => dyadic j ^ ν < F w) ≤ (dyadic j)^(-250:ℝ)) :
    siteMean P D (fun w => F w ^ 2) ≤ (dyadic m ^ ν)^2 + 8 / dyadic m := by
  have he : (fun w => F w ^ 2) = clipped F ν M :=
    funext fun w => (min_eq_left (pow_le_pow_left₀ (hf w) (hM w) 2)).symm
  rw [he]
  exact (clip_mean hP hf hν hm ht).trans
    (sub_le_self _ (div_nonneg (by norm_num) (dyadic_pos M).le))

/-- Above N/ν the deterministic ambient width bound suffices. -/
theorem maskWidth_top (hM : (N:ℝ) ≤ M * ν) (T : Finset ℤ)
    (l : ℤ) (b : Bool) (w : Signs) :
    (maskWidth T l N b w:ℝ) ≤ dyadic M ^ ν := by
  have hx : maskWidth T l N b w ≤ 2 ^ N :=
    (maskWidth_le_maskMax _ _ _ _ _).trans ((idealMax_bound l N (masked T b w)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le N 1)))
  have hx' : (maskWidth T l N b w:ℝ) ≤ (2:ℝ)^N := by exact_mod_cast hx
  refine hx'.trans ?_
  unfold dyadic
  rw [← rpow_natCast (2:ℝ) N, ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) hM

/-- A finite list of clean-scale tail bounds suffices for a uniform
second-moment bound at the first dyadic scale. -/
theorem widthSecond_of_tails (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1)
    (hν : 0 < ν) (hν' : ν ≤ 1) (hm : m ≤ M) (hM : (N:ℝ) ≤ M * ν)
    (ht : ∀ j, m ≤ j → j < M → siteProb P (maskSites T l N)
      (fun w => dyadic j ^ ν < (maskWidth T l N b w:ℝ)) ≤ (dyadic j)^(-250:ℝ)) :
    widthSecond P T l N b ≤ 9 * (dyadic m ^ ν)^2 := by
  refine (dyadic_second hP (fun _ => Nat.cast_nonneg _) hν' hm
    (maskWidth_top hM T l b) ht).trans ?_
  have hs := one_le_pow₀ (one_le_rpow (dyadic_one m) hν.le) (n := 2)
  have hsmall : 8 / dyadic m ≤ 8 := by
    rw [div_le_iff₀ (dyadic_pos _)]
    linarith [dyadic_one m]
  linarith

end
end CarrierCount

#print axioms CarrierCount.dyadic_second
#print axioms CarrierCount.widthSecond_of_tails