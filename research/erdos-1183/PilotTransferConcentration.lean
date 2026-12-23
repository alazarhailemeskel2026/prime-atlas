import PilotTransferMaskCount
import PilotTransferDeviation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Simultaneous concentration for all added masks

For every sufficiently large real scale, all eligible intervals and all
small added shift sets can be tested on one common sign sample. Given
any deterministic pilot profile in the unit interval, the probability
that at least one test fails is at most exp(-B^0.04). The mean of each
maximum is evaluated for its fixed mask and interval before any choice
using the signs. The allowable size B^0.0005 for each of the original
and added shift sets includes B^(2ν) with ν = 10^(-10).
-/

set_option autoImplicit false
open Finset Real Filter
open scoped Classical
noncomputable section

namespace PilotTransfer

variable {P : Profile} {T D : Finset ℤ} {u : ℤ} {b : Bool} {B : ℝ}
  {w : Signs} {e : ShiftTest}

/-- A finite domain sufficient for evaluating every simultaneous test. -/
def simultaneousSites (B : ℝ) (T : Finset ℤ) (u : ℤ) : Finset ℤ :=
  (ShiftTest.family B u).biUnion fun e => maskSites (maskSum T e.U) e.l e.N

theorem ShiftTest.Valid.subset (h : e.Valid B u) (T : Finset ℤ) :
    maskSites (maskSum T e.U) e.l e.N ⊆ simultaneousSites B T u := by
  intro z hz
  exact mem_biUnion.mpr ⟨e, ShiftTest.mem_family.mpr h, hz⟩

/-- The event that some eligible test fails. -/
def exceptional (P : Profile) (T : Finset ℤ) (u : ℤ) (b : Bool)
    (hb : 1 ≤ B) (w : Signs) : Prop :=
  ∃ e : ShiftTest, e.Valid B u ∧ deviation P (maskSum T e.U) e.l e.N b hb w

/-- On the complement one may choose the test after observing all signs. -/
theorem ShiftTest.Valid.capped_bound {hb : 1 ≤ B} (h : e.Valid B u)
    (hgood : ¬ exceptional P T u b hb w) :
    cappedMax (maskSum T e.U) e.l e.N b (testCap_nonneg hb) w ≤
      maskMean P (maskSum T e.U) e.l e.N b + e.N * B ^ (-0.01 : ℝ) :=
  le_of_not_gt fun hf => hgood ⟨e, h, hf⟩

/-- A concrete candidate of admissible width may itself depend on the signs. -/
theorem ShiftTest.Valid.candidate_bound {hb : 1 ≤ B} (h : e.Valid B u)
    (hgood : ¬ exceptional P T u b hb w) {C : Candidate}
    (hc : C.Admissible e.l e.N (masked (maskSum T e.U) b w))
    (hw : (C.width : ℝ) ≤ B ^ (0.001 : ℝ)) :
    (C.size : ℝ) ≤ maskMean P (maskSum T e.U) e.l e.N b + e.N * B ^ (-0.01 : ℝ) :=
  (hc.le_cappedMax (testCap_nonneg hb) hw).trans (h.capped_bound hgood)

private theorem union_exponent (hb : 1 ≤ B) (hlarge : 200000 ≤ B ^ (0.017 : ℝ)) :
    19200 * B ^ (0.011 : ℝ) + (-(B ^ (0.057 : ℝ)) / 8) ≤ -(B ^ (0.04 : ℝ)) := by
  have hp := zero_lt_one.trans_le hb
  have h₁ : B ^ (0.011 : ℝ) ≤ B ^ (0.04 : ℝ) :=
    rpow_le_rpow_of_exponent_le hb (by norm_num)
  have h₂ : 200000 * B ^ (0.04 : ℝ) ≤ B ^ (0.057 : ℝ) := by
    apply le_trans (mul_le_mul_of_nonneg_right hlarge (rpow_nonneg hp.le _))
    rw [← rpow_add hp]
    norm_num
  linarith [rpow_pos_of_pos hp (0.04 : ℝ)]

/-- Explicit sufficient scale conditions for the simultaneous estimate. -/
theorem concentration_at (hb : 1 ≤ B) (hb' : 2 ≤ B)
    (hlarge : 200000 ≤ B ^ (0.017 : ℝ))
    (ht : (T.card : ℝ) ≤ B ^ (0.0005 : ℝ))
    (hd : simultaneousSites B T u ⊆ D) (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1) (b : Bool) :
    siteProb P D (exceptional P T u b hb) ≤ exp (-(B ^ (0.04 : ℝ))) := by
  let E := fun e : ShiftTest => deviation P (maskSum T e.U) e.l e.N b hb
  let S := ShiftTest.family B u
  have hs : ∀ e ∈ S, siteProb P D (E e) ≤ exp (-(B ^ (0.057 : ℝ)) / 8) := by
    intro e he
    have h := ShiftTest.mem_family.mp he
    exact deviation_tail hP ((h.subset T).trans hd) b hb (maskSum_small hb ht h.small) h.lower
  calc
    _ ≤ siteProb P D (fun w => ∃ e ∈ S, E e w) := by
      apply siteProb_mono hP
      rintro w ⟨e, he, hf⟩
      exact ⟨e, ShiftTest.mem_family.mpr he, hf⟩
    _ ≤ ∑ e ∈ S, siteProb P D (E e) := siteProb_union hP D S E
    _ ≤ ∑ _e ∈ S, exp (-(B ^ (0.057 : ℝ)) / 8) := sum_le_sum hs
    _ = S.card * exp (-(B ^ (0.057 : ℝ)) / 8) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ exp (19200 * B ^ (0.011 : ℝ)) * exp (-(B ^ (0.057 : ℝ)) / 8) :=
      mul_le_mul_of_nonneg_right (ShiftTest.family_card hb' u) (exp_pos _).le
    _ ≤ _ := by rw [← exp_add, exp_le_exp]; exact union_exponent hb hlarge

/-- The scale threshold is independent of the original mask, its
location, the center, the profile and the chosen sign domain. -/
theorem simultaneous_concentration :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ (B : ℝ) (_ : B₀ ≤ B) (hb : 1 ≤ B)
      (T : Finset ℤ) (u : ℤ) (D : Finset ℤ) (P : Profile) (b : Bool),
      (T.card : ℝ) ≤ B ^ (0.0005 : ℝ) →
      simultaneousSites B T u ⊆ D → (∀ z, 0 ≤ P z ∧ P z ≤ 1) →
      siteProb P D (exceptional P T u b hb) ≤ exp (-(B ^ (0.04 : ℝ))) := by
  have he := (tendsto_rpow_atTop (show (0 : ℝ) < 0.017 by norm_num)).eventually
    (eventually_ge_atTop (200000 : ℝ))
  obtain ⟨A, hA⟩ := eventually_atTop.mp he
  refine ⟨max 2 A, (show (1 : ℝ) ≤ 2 by norm_num).trans (le_max_left _ _), ?_⟩
  intro B hB hb T u D P b ht hd hp
  exact concentration_at hb ((le_max_left _ _).trans hB)
    (hA B ((le_max_right _ _).trans hB)) ht hd hp b

#print axioms ShiftTest.Valid.candidate_bound
#print axioms concentration_at
#print axioms simultaneous_concentration

end PilotTransfer
