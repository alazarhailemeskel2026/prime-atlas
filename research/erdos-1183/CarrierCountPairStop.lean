import CarrierCountPairDefs
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The last failed scale and its moments

An index lies beyond the initial scale only if the preceding
structural test failed. This gives a pointwise majorant by a finite
sum over tests. The geometric bound works for an arbitrary factor
on the tail probability and requires no independence across scales.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real PilotTransfer MaskInduction
open scoped Classical
noncomputable section

variable {S : DefectSystem} {Λ : Finset ℕ} {c ν w A : ℝ} {P : Profile}
  {T D : Finset ℤ} {a u l : ℤ} {m M i j k N d : ℕ} {z : Signs} {b : Bool}
  {H : Candidate} {J : Finset H.carrier}

theorem stop_lower : k ≤ stop u a b ν k M z := le_max_left _ _

theorem stop_passes (hj : stop u a b ν k M z ≤ j) (hj' : j < M) :
    passes u a b ν j z := by
  by_contra hn
  have hm : j ∈ (Ico k M).filter (fun i => ¬passes u a b ν i z) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨stop_lower.trans hj,hj'⟩,hn⟩
  exact (Nat.not_succ_le_self j)
    (((le_sup (f := Nat.succ) hm).trans (le_max_right _ _)).trans hj)

theorem stop_last (h : k < stop u a b ν k M z) :
    ∃ i ∈ Ico k M, ¬passes u a b ν i z ∧ stop u a b ν k M z = i+1 := by
  let I := (Ico k M).filter (fun i => ¬passes u a b ν i z)
  have hh : k < I.sup Nat.succ := by
    change k < max k (I.sup Nat.succ) at h
    exact (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  have hn : I.Nonempty := by
    obtain ⟨i,hi,_⟩ := Finset.lt_sup_iff.mp hh
    exact ⟨i,hi⟩
  obtain ⟨i,hi,he⟩ := I.exists_mem_eq_sup hn Nat.succ
  obtain ⟨hj,hb⟩ := mem_filter.mp hi
  exact ⟨i,hj,hb,(max_eq_right hh.le).trans he⟩

theorem prob_between (hp : ∀ x, 0 ≤ P x ∧ P x ≤ 1) (D : Finset ℤ) (E : Signs → Prop) :
    0 ≤ siteProb P D E ∧ siteProb P D E ≤ 1 := by
  constructor
  · refine (siteMean_const P D 0).symm.le.trans (siteMean_mono hp D ?_)
    intro w
    split <;> norm_num
  · refine (siteMean_mono hp D ?_).trans (siteMean_const P D 1).le
    intro w
    split <;> norm_num

private theorem fourth_step (j : ℕ) :
    (dyadic (j+1))^(-4:ℝ) ≤ (dyadic j)^(-4:ℝ)/2 := by
  rw [dyadic_step,mul_rpow (by norm_num) (dyadic_pos _).le]
  have h : (2:ℝ)^(-4:ℝ) ≤ 1/2 := by
    rw [rpow_neg (by norm_num), show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast]
    norm_num
  exact (mul_le_mul_of_nonneg_right h (rpow_nonneg (dyadic_pos _).le _)).trans_eq (by ring)

theorem fourth_sum (k M : ℕ) :
    (∑ i ∈ Ico k M, (dyadic i)^(-4:ℝ)) ≤ 2 * (dyadic k)^(-4:ℝ) := by
  by_cases h : k ≤ M
  · suffices he : (∑ i ∈ Ico k M, (dyadic i)^(-4:ℝ)) ≤
        2 * (dyadic k)^(-4:ℝ) - 2 * (dyadic M)^(-4:ℝ) by
      exact he.trans (sub_le_self _ (mul_nonneg (by norm_num) (rpow_nonneg (dyadic_pos _).le _)))
    induction M,h using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      rw [sum_Ico_succ_top hi]
      linarith [fourth_step i]
  · rw [Ico_eq_empty_of_le (le_of_not_ge h),sum_empty]
    exact mul_nonneg (by norm_num) (rpow_nonneg (dyadic_pos _).le _)

private def truth (E : Prop) : ℝ := if E then 1 else 0

private def lastTerm (u a : ℤ) (b : Bool) (ν t : ℝ) (i : ℕ) (z : Signs) : ℝ :=
  (dyadic (i+1))^t * truth (¬passes u a b ν i z)

private theorem term_nonneg (u a : ℤ) (b : Bool) (ν t : ℝ) (z : Signs) (i : ℕ) :
    0 ≤ lastTerm u a b ν t i z := by
  unfold lastTerm truth
  exact mul_nonneg (rpow_nonneg (dyadic_pos _).le _) (by split <;> norm_num)

private theorem last_dominates (u a : ℤ) (b : Bool) (ν t : ℝ) (k M : ℕ) (z : Signs) :
    (if k < stop u a b ν k M z then dyadic (stop u a b ν k M z)^t else 0) ≤
      ∑ i ∈ Ico k M, lastTerm u a b ν t i z := by
  split
  next h =>
    obtain ⟨i,hi,hp,he⟩ := stop_last h
    have hs := single_le_sum (f := fun j => lastTerm u a b ν t j z)
      (fun j _ => term_nonneg _ _ _ _ _ _ j) hi
    rw [he]
    simpa only [lastTerm,truth,if_pos hp,mul_one] using hs
  next => exact sum_nonneg fun i _ => term_nonneg _ _ _ _ _ _ i

private theorem last_bound {t q : ℝ} (ht : t ≤ 1) (hq : 0 ≤ q)
    (h : siteProb P D (fun z => ¬passes u a b ν i z) ≤ (dyadic i)^(-200:ℝ) * q) :
    siteMean P D (lastTerm u a b ν t i) ≤ 2 * q * (dyadic i)^(-4:ℝ) := by
  have ht' := (rpow_le_rpow_of_exponent_le (dyadic_one (i+1)) ht).trans_eq (rpow_one _)
  unfold lastTerm
  rw [siteMean_const_mul]
  refine le_trans (mul_le_mul_of_nonneg_left h (rpow_nonneg (dyadic_pos _).le _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right ht'
    (mul_nonneg (rpow_nonneg (dyadic_pos _).le _) hq)) ?_
  rw [dyadic_step]
  have hs : dyadic i * (dyadic i)^(-200:ℝ) ≤ (dyadic i)^(-4:ℝ) := by
    calc
      _ = (dyadic i)^((1:ℝ) + -200) := by rw [rpow_add (dyadic_pos _),rpow_one]
      _ ≤ _ := rpow_le_rpow_of_exponent_le (dyadic_one _) (by norm_num)
  calc
    _ = 2 * q * (dyadic i * (dyadic i)^(-200:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

/-- A tail moment with a common factor q on every failure probability. -/
theorem stop_moment {t q : ℝ} (hp : ∀ x, 0 ≤ P x ∧ P x ≤ 1)
    (ht : t ≤ 1) (hq : 0 ≤ q)
    (he : ∀ i, k ≤ i → i < M →
      siteProb P D (fun z => ¬passes u a b ν i z) ≤ (dyadic i)^(-200:ℝ) * q) :
    siteMean P D (fun z =>
      if k < stop u a b ν k M z then dyadic (stop u a b ν k M z)^t else 0) ≤
      4 * (dyadic k)^(-4:ℝ) * q := by
  refine le_trans (siteMean_mono hp D (last_dominates u a b ν t k M)) ?_
  rw [siteMean_sum]
  calc
    _ ≤ ∑ i ∈ Ico k M, 2 * q * (dyadic i)^(-4:ℝ) := by
      apply sum_le_sum
      intro i hi
      exact last_bound ht hq (he i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
    _ ≤ 2 * q * (2 * (dyadic k)^(-4:ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (fourth_sum _ _) (by positivity)
    _ = _ := by ring

private theorem last_clean_bound {t : ℝ} (ht : t ≤ 10) (hi : k ≤ i)
    (h : siteProb P D (fun z => ¬passes u a b ν i z) ≤ (dyadic i)^(-250:ℝ)) :
    siteMean P D (lastTerm u a b ν t i) ≤
      1024 * (dyadic k)^(-196:ℝ) * (dyadic i)^(-4:ℝ) := by
  have hx := dyadic_pos i
  have ht' := rpow_le_rpow_of_exponent_le (dyadic_one (i+1)) ht
  unfold lastTerm
  rw [siteMean_const_mul]
  refine le_trans (mul_le_mul_of_nonneg_left h (rpow_nonneg (dyadic_pos _).le _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right ht' (rpow_nonneg hx.le _)) ?_
  have h₂ : (2:ℝ)^(10:ℝ) = 1024 := by
    rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,rpow_natCast]
    norm_num
  rw [dyadic_step,mul_rpow (by norm_num) hx.le,h₂,mul_assoc,← rpow_add hx]
  have he := rpow_le_rpow_of_exponent_le (dyadic_one i)
    (by norm_num : (10:ℝ) + -250 ≤ -196 + -4)
  rw [rpow_add hx (-196) (-4)] at he
  have hb := rpow_le_rpow_of_nonpos (dyadic_pos _) (dyadic_mono hi)
    (by norm_num : (-196:ℝ) ≤ 0)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_right hb (rpow_nonneg hx.le _))) (by norm_num)

/-- At clean scales the stronger failure bound gives a tail moment
through exponent 10 and a power saving of 200. -/
theorem stop_clean_tail {t : ℝ} (hp : ∀ x, 0 ≤ P x ∧ P x ≤ 1)
    (ht : t ≤ 10) (he : ∀ i, k ≤ i → i < M →
      siteProb P D (fun z => ¬passes u a b ν i z) ≤ (dyadic i)^(-250:ℝ)) :
    siteMean P D (fun z =>
      if k < stop u a b ν k M z then dyadic (stop u a b ν k M z)^t else 0) ≤
      2048 * (dyadic k)^(-200:ℝ) := by
  refine le_trans (siteMean_mono hp D (last_dominates u a b ν t k M)) ?_
  rw [siteMean_sum]
  calc
    _ ≤ ∑ i ∈ Ico k M, 1024 * (dyadic k)^(-196:ℝ) * (dyadic i)^(-4:ℝ) := by
      apply sum_le_sum
      intro i hi
      exact last_clean_bound ht (mem_Ico.mp hi).1 (he i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
    _ ≤ 1024 * (dyadic k)^(-196:ℝ) * (2 * (dyadic k)^(-4:ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (fourth_sum _ _)
        (mul_nonneg (by norm_num) (rpow_nonneg (dyadic_pos _).le _))
    _ = _ := by
      rw [show (-200:ℝ) = -196 + -4 by norm_num,rpow_add (dyadic_pos _)]
      ring

end
end CarrierCount

#print axioms CarrierCount.stop_passes
#print axioms CarrierCount.stop_last
#print axioms CarrierCount.fourth_sum
#print axioms CarrierCount.stop_moment
#print axioms CarrierCount.stop_clean_tail