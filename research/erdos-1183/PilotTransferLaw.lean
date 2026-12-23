import PilotTransferDefs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Finite averaging for pilots and independent final signs

The pilot may have unequal masses. Conditional on a given profile, the
entire word has the indicated Bernoulli product law. Both colors on a
given rank word are evaluated with the same joint weights.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotTransfer

variable {N : ℕ} {X : Pilot} {θ : Params}

theorem TwoValued.inRange (h : TwoValued θ X) : InRange θ X := by
  intro ω hω x
  rcases h ω hω x with he | he <;> constructor <;> linarith [θ.p_half]

theorem InRange.unit (h : InRange θ X) {ω : X.Ω} (hω : ω ∈ X.support) (x : ℤ) :
    0 ≤ X.profile ω x ∧ X.profile ω x ≤ 1 := by
  obtain ⟨hl, hu⟩ := h ω hω x
  exact ⟨θ.p_pos.le.trans hl, hu.trans (sub_le_self _ θ.p_pos.le)⟩

namespace Pilot

theorem expect_mono {f g : Profile → ℝ}
    (h : ∀ ω ∈ X.support, f (X.profile ω) ≤ g (X.profile ω)) :
    X.expect f ≤ X.expect g :=
  sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (h ω hω) (X.nonneg ω hω)

theorem expect_nonneg {f : Profile → ℝ} (h : ∀ ω ∈ X.support, 0 ≤ f (X.profile ω)) :
    0 ≤ X.expect f := sum_nonneg fun ω hω => mul_nonneg (X.nonneg ω hω) (h ω hω)

theorem expect_const (X : Pilot) (c : ℝ) : X.expect (fun _ => c) = c := by
  unfold expect
  rw [← sum_mul, X.total, one_mul]

theorem expect_add (X : Pilot) (f g : Profile → ℝ) :
    X.expect (fun P => f P + g P) = X.expect f + X.expect g := by
  simp only [expect, mul_add, sum_add_distrib]

theorem expect_const_mul (X : Pilot) (a : ℝ) (f : Profile → ℝ) :
    X.expect (fun P => a * f P) = a * X.expect f := by
  unfold expect
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem expect_sum {α : Type} (X : Pilot) (s : Finset α) (f : α → Profile → ℝ) :
    X.expect (fun P => ∑ i ∈ s, f i P) = ∑ i ∈ s, X.expect (f i) := by
  unfold expect
  simp_rw [mul_sum]
  rw [sum_comm]

theorem prob_nonneg (X : Pilot) (E : Profile → Prop) : 0 ≤ X.prob E := by
  apply expect_nonneg
  intro ω _
  dsimp only
  split <;> norm_num

theorem prob_le_one (X : Pilot) (E : Profile → Prop) : X.prob E ≤ 1 := by
  refine le_trans ?_ (X.expect_const 1).le
  apply expect_mono
  intro ω _
  dsimp only
  split <;> norm_num

theorem prob_mono {E F : Profile → Prop}
    (h : ∀ ω ∈ X.support, E (X.profile ω) → F (X.profile ω)) :
    X.prob E ≤ X.prob F := by
  apply expect_mono
  intro ω hω
  by_cases he : E (X.profile ω)
  · simp [he, h ω hω he]
  · simp only [if_neg he]
    split <;> norm_num

theorem prob_congr {E F : Profile → Prop}
    (h : ∀ ω ∈ X.support, E (X.profile ω) ↔ F (X.profile ω)) :
    X.prob E = X.prob F :=
  le_antisymm (prob_mono fun ω hω => (h ω hω).mp) (prob_mono fun ω hω => (h ω hω).mpr)

theorem Stationary.prob_translate (h : X.Stationary) (s : ℤ) (E : Profile → Prop) :
    X.prob (fun P => E (translate s P)) = X.prob E :=
  h s fun P => if E P then 1 else 0

end Pilot

theorem wordWeight_nonneg {P : Profile} (hP : ∀ x, 0 ≤ P x ∧ P x ≤ 1) (w : Word N) :
    0 ≤ wordWeight P w := by
  apply prod_nonneg
  intro i _
  cases h : w i
  · exact sub_nonneg.mpr (hP i.val).2
  · exact (hP i.val).1

theorem colorProb_sum (p : ℝ) : ∑ b : Bool, colorProb b p = 1 := by
  rw [Fintype.sum_bool]
  simp [colorProb]

/-- Normalization uses the product of the N one-coordinate sums. -/
theorem sum_wordWeight (P : Profile) (N : ℕ) : (∑ w : Word N, wordWeight P w) = 1 := by
  have he := Fintype.prod_sum (κ := fun _ : Fin N => Bool)
    (fun i b => colorProb b (P i.val))
  simpa only [colorProb_sum, prod_const_one, wordWeight] using he.symm

/-- Factorization of arbitrary single-site observables. -/
theorem wordMean_product (P : Profile) (f : Fin N → Bool → ℝ) :
    wordMean P (fun w : Word N => ∏ i, f i (w i)) =
      ∏ i, ∑ b : Bool, colorProb b (P i.val) * f i b := by
  rw [Fintype.prod_sum (κ := fun _ : Fin N => Bool)]
  simp only [wordMean, wordWeight, prod_mul_distrib]

/-- In particular a prescribed color on any subset has its exact
conditional product probability. -/
theorem wordMean_cylinder (P : Profile) (S : Finset (Fin N)) (b : Bool) :
    wordMean P (fun w : Word N => if ∀ i ∈ S, w i = b then 1 else 0) =
      ∏ i ∈ S, colorProb b (P i.val) := by
  let f := fun (i : Fin N) (c : Bool) => if i ∈ S → c = b then (1 : ℝ) else 0
  have he : (fun w : Word N => if ∀ i ∈ S, w i = b then (1 : ℝ) else 0) =
      (fun w : Word N => ∏ i, f i (w i)) := by
    funext w
    simp only [f, Fintype.prod_boole]
    by_cases h : ∀ i ∈ S, w i = b <;> simp [h]
  rw [he, wordMean_product]
  refine Eq.trans (Finset.prod_subset (subset_univ S) ?_).symm ?_
  · intro i _ hi
    simp [f, hi, colorProb]
  · apply prod_congr rfl
    intro i hi
    cases b <;> simp [f, hi]

/-- Mass of a particular final word, averaged over the pilot. -/
def jointWeight (X : Pilot) (w : Word N) : ℝ :=
  X.expect fun P => wordWeight P w

theorem jointWeight_nonneg (h : InRange θ X) (w : Word N) : 0 ≤ jointWeight X w :=
  Pilot.expect_nonneg fun _ hω => wordWeight_nonneg (h.unit hω) w

theorem sum_jointWeight (X : Pilot) (N : ℕ) : (∑ w : Word N, jointWeight X w) = 1 := by
  unfold jointWeight
  rw [← Pilot.expect_sum]
  simp only [sum_wordWeight, Pilot.expect_const]

theorem jointMean_eq_sum (X : Pilot) (f : Word N → ℝ) :
    jointMean X f = ∑ w, jointWeight X w * f w := by
  unfold jointMean wordMean
  rw [Pilot.expect_sum]
  apply sum_congr rfl
  intro w _
  unfold jointWeight Pilot.expect
  simp only [sum_mul, mul_assoc]

theorem jointMean_add (X : Pilot) (f g : Word N → ℝ) :
    jointMean X (fun w => f w + g w) = jointMean X f + jointMean X g := by
  simp only [jointMean_eq_sum, mul_add, sum_add_distrib]

/-- A single positive-mass realization witnesses the expectation bound. -/
theorem exists_word (h : InRange θ X) {f : Word N → ℝ} {C : ℝ}
    (hm : jointMean X f ≤ C) : ∃ w, 0 < jointWeight X w ∧ f w ≤ C := by
  have hex : ∃ w : Word N, 0 < jointWeight X w := by
    by_contra hn
    have hz : ∀ w : Word N, jointWeight X w = 0 := fun w =>
      le_antisymm (le_of_not_gt (fun hp => hn ⟨w, hp⟩)) (jointWeight_nonneg h w)
    have he := sum_jointWeight X N
    simp [hz] at he
  by_contra hn
  have hgt : ∀ w : Word N, 0 < jointWeight X w → C < f w :=
    fun w hp => lt_of_not_ge fun hw => hn ⟨w, hp, hw⟩
  have hh : (∑ w : Word N, jointWeight X w * C) < ∑ w, jointWeight X w * f w := by
    apply sum_lt_sum
    · intro w _
      rcases (jointWeight_nonneg h w).eq_or_lt with he|hp
      · rw [← he, zero_mul, zero_mul]
      · exact (mul_lt_mul_of_pos_left (hgt w hp) hp).le
    · obtain ⟨w, hp⟩ := hex
      exact ⟨w, mem_univ _, mul_lt_mul_of_pos_left (hgt w hp) hp⟩
  rw [← sum_mul, sum_jointWeight, one_mul, ← jointMean_eq_sum] at hh
  exact hh.not_ge hm

#print axioms wordMean_cylinder
#print axioms sum_jointWeight
#print axioms exists_word

end PilotTransfer
