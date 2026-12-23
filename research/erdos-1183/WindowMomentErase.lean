import Mathlib.Tactic.Push
import WindowMomentLaw

/-!
# Deterministic bounds for the window argument

The terms retained in the sum of two replacements are chosen before
the random signs. The first scalar estimate combines the two possible
trigger cases. A separate deletion lemma charges at most a factor of
two per erased position across any set of stages, because the sign
locks only once. These are pointwise inequalities, with the numerical
cap and the triggered gain decrease supplied by the signing estimates.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

/-- Late balance test. The trigger need only imply the second
bound when the first one fails. Both terms remain on the right. -/
theorem alternatives {g B u v R R' : ℝ}
    (hR : 0 ≤ R) (hR' : 0 ≤ R') (hcap : g ≤ B + v / 2)
    (htrigger : B - u < g → R ≤ (2 : ℝ) ^ (-v) * R') :
    (2 : ℝ) ^ g * R ≤ 2 ^ (B - u) * R + 2 ^ (B - v / 2) * R' := by
  by_cases hg : g ≤ B - u
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) hR')
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hg) hR
  · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) hR) ?_
    have hv := mul_le_mul_of_nonneg_left (htrigger (lt_of_not_ge hg))
      (by positivity : 0 ≤ (2 : ℝ) ^ g)
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hR')

variable {J P : Type}

/-- A position locked at stage i contributes a nonunit factor only
at i. If the retained stages skip i, the product is one. -/
theorem locked_product (T : Finset J) (f : J → ℝ) (i : J) (r : ℝ)
    (hi : f i = r) (hother : ∀ j ∈ T, j ≠ i → f j = 1) :
    (∏ j ∈ T, f j) = if i ∈ T then r else 1 := by
  split
  next h => rw [prod_eq_single_of_mem i h hother, hi]
  next h =>
    exact prod_eq_one fun j hj => hother j hj (fun e => h (e ▸ hj))

theorem locked_bound (T : Finset J) (f : J → ℝ)
    (hu : ∀ i ∈ T, f i ≤ 2)
    (h : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → f i = 1 ∨ f j = 1) :
    (∏ j ∈ T, f j) ≤ 2 := by
  by_cases hall : ∀ j ∈ T, f j = 1
  · rw [prod_eq_one hall]
    norm_num
  push_neg at hall
  obtain ⟨i, hi, hn⟩ := hall
  have hs : ∀ j ∈ T, j ≠ i → f j = 1 :=
    fun j hj hji => (h j hj i hi hji).resolve_right hn
  rw [prod_eq_single_of_mem i hi hs]
  exact hu i hi

/-- Remove positions at all remaining stages. The loss depends on the
number of positions erased, independently of the number of stages. -/
theorem erase_locked [DecidableEq P] (U R : Finset P) (T : Finset J) (f : P → J → ℝ)
    (hr : R ⊆ U)
    (hn : ∀ p ∈ U, ∀ j ∈ T, 0 ≤ f p j)
    (hu : ∀ p ∈ R, ∀ j ∈ T, f p j ≤ 2)
    (hs : ∀ p ∈ R, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → f p i = 1 ∨ f p j = 1) :
    (∏ j ∈ T, ∏ p ∈ U, f p j) ≤ 2 ^ R.card * ∏ j ∈ T, ∏ p ∈ U \ R, f p j := by
  have hparts := prod_sdiff hr (f := fun p => ∏ j ∈ T, f p j)
  rw [prod_comm (s := T) (t := U), prod_comm (s := T) (t := U \ R), ← hparts,
    mul_comm ((2 : ℝ) ^ R.card)]
  apply mul_le_mul_of_nonneg_left
  · calc
      _ ≤ ∏ _p ∈ R, (2 : ℝ) :=
        prod_le_prod (fun p hp => prod_nonneg (hn p (hr hp)))
          (fun p hp => locked_bound T (f p) (hu p hp) (hs p hp))
      _ = _ := prod_const _
  · exact prod_nonneg fun p hp => prod_nonneg (hn p (mem_sdiff.mp hp).1)

/-- At most two erased positions cost at most four. The bound applies
both before and after deleting the test stage from the retained set. -/
theorem erase_two [DecidableEq P] (U R : Finset P) (T : Finset J) (f : P → J → ℝ)
    (hr : R ⊆ U) (hcard : R.card ≤ 2)
    (hn : ∀ p ∈ U, ∀ j ∈ T, 0 ≤ f p j)
    (hu : ∀ p ∈ R, ∀ j ∈ T, f p j ≤ 2)
    (hs : ∀ p ∈ R, ∀ i ∈ T, ∀ j ∈ T, i ≠ j → f p i = 1 ∨ f p j = 1) :
    (∏ j ∈ T, ∏ p ∈ U, f p j) ≤ 4 * ∏ j ∈ T, ∏ p ∈ U \ R, f p j := by
  refine (erase_locked U R T f hr hn hu hs).trans ?_
  apply mul_le_mul_of_nonneg_right
  · exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hcard).trans_eq (by norm_num)
  · exact prod_nonneg fun j hj =>
      prod_nonneg fun p hp => hn p (mem_sdiff.mp hp).1 j hj

#print axioms alternatives
#print axioms locked_product
#print axioms erase_two

end WindowMoment
