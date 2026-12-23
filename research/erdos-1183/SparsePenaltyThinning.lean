import PilotTransferDifferences
import Mathlib.Tactic.FieldSimp

/-!
# Two-stage thinning of the carrier

An independent profile bounded by r > 0 factors into a first profile
of probabilities p(x)/r and a second draw of constant probability r.
The identity is proved for arbitrary functions on sign configurations.
A uniform bound on every smaller carrier therefore gives a bound by
a constant times the sum of the original retention probabilities.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty.Thinning
open Finset PilotTransfer
open scoped Classical

def both (w v : Signs) : Signs := fun x => w x && v x

theorem both_put (w v : Signs) (x : ℤ) (a b : Bool) :
    both (putSign x a w) (putSign x b v) = putSign x (a && b) (both w v) := by
  funext y
  by_cases h : y = x <;> simp [both, putSign, h]

theorem both_signs {U V : Finset ℤ} (h : V ⊆ U) :
    both (signs U) (signs V) = signs V := by
  funext z
  by_cases hz : z ∈ V
  · simp [both, signs, hz, h hz]
  · simp [both, signs, hz]

theorem composition (p q : Profile) (D : Finset ℤ) (f : Signs → ℝ) :
    siteMean (fun x => p x * q x) D f =
      siteMean p D (fun w => siteMean q D (fun v => f (both w v))) := by
  induction D using Finset.induction_on generalizing f with
  | empty =>
    have he : both (signs ∅) (signs ∅) = signs ∅ := both_signs Subset.rfl
    simp [siteMean, siteMass, he]
  | @insert x D hx ih =>
    rw [siteMean_insert _ hx, ih, ih, siteMean_insert p hx]
    have step (a : Bool) :
        siteMean p D (fun w => siteMean q (insert x D) (fun v => f (both (putSign x a w) v))) =
        (1 - q x) * siteMean p D (fun w => siteMean q D
          (fun v => f (putSign x (a && false) (both w v)))) +
        q x * siteMean p D (fun w => siteMean q D
          (fun v => f (putSign x (a && true) (both w v)))) := by
      simp_rw [siteMean_insert q hx, both_put]
      rw [siteMean_add, siteMean_const_mul, siteMean_const_mul]
    rw [step, step]
    simp only [Bool.false_and, Bool.true_and]
    ring

theorem congr_profile {p q : Profile} {D : Finset ℤ} (f : Signs → ℝ)
    (h : ∀ x ∈ D, p x = q x) : siteMean p D f = siteMean q D f := by
  apply sum_congr rfl
  intro V _
  have he : siteMass p D V = siteMass q D V :=
    prod_congr rfl (fun x hx => congrArg (colorProb (signs V x)) (h x hx))
  rw [he]

theorem given {U D : Finset ℤ} (h : U ⊆ D) (q : Profile) (f : Signs → ℝ) :
    siteMean q D (fun v => f (both (signs U) v)) = siteMean q U f := by
  have hd : DependsOn U (fun v => f (both (signs U) v)) := by
    intro w v hw
    apply congrArg f
    funext x
    by_cases hx : x ∈ U
    · simp only [both, hw x hx]
    · simp [both, signs, hx]
  rw [hd.enlarge q h]
  apply sum_congr rfl
  intro V hv
  simp only [both_signs (mem_powerset.mp hv)]

def hits (D : Finset ℤ) (w : Signs) : ℝ :=
  ∑ x ∈ D, if w x = true then 1 else 0

theorem hits_signs {U D : Finset ℤ} (h : U ⊆ D) : hits D (signs U) = (U.card : ℝ) := by
  have h' : D.filter (fun x => signs U x = true) = U := by
    ext x
    simp only [mem_filter, signs, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨h hx, hx⟩⟩
  rw [hits, ← sum_filter, h', sum_const, nsmul_eq_mul, mul_one]

theorem hits_mean (p : Profile) (D : Finset ℤ) : siteMean p D (hits D) = ∑ x ∈ D, p x := by
  unfold hits
  rw [siteMean_sum]
  apply sum_congr rfl
  intro x hx
  have hs : ({x} : Finset ℤ) ⊆ D := singleton_subset_iff.mpr hx
  simpa [colorProb] using
    siteMean_cylinder p hs true

/-- Transfer a mean bound valid for every carrier of constant retention r.
The objective f is evaluated on the retained set alone. -/
theorem transfer (D : Finset ℤ) (f : Signs → ℝ) {r C : ℝ} (hr : 0 < r)
    (p : Profile) (hp : ∀ x ∈ D, 0 ≤ p x ∧ p x ≤ r)
    (h : ∀ U ⊆ D, siteMean (fun _ => r) U f ≤ C * U.card) :
    siteMean p D f ≤ (C / r) * ∑ x ∈ D, p x := by
  let q : Profile := fun x => if x ∈ D then p x / r else 0
  have hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1 := by
    intro x
    by_cases hx : x ∈ D
    · rw [show q x = p x / r from if_pos hx]
      exact ⟨div_nonneg (hp x hx).1 hr.le, (div_le_iff₀ hr).mpr (by simpa using (hp x hx).2)⟩
    · simp [q, hx]
  have he : ∀ x ∈ D, p x = q x * r := by
    intro x hx
    simp only [q, if_pos hx, div_mul_cancel₀ _ hr.ne']
  rw [congr_profile f he, composition q (fun _ => r)]
  refine le_trans (b := siteMean q D (fun w => C * hits D w)) ?_ ?_
  · apply sum_le_sum
    intro U hU
    have hu := mem_powerset.mp hU
    refine mul_le_mul_of_nonneg_left ?_ (siteMass_nonneg hq D U)
    dsimp only
    rw [given hu, hits_signs hu]
    exact h U hu
  · rw [siteMean_const_mul, hits_mean]
    have hs : ∑ x ∈ D, q x = (∑ x ∈ D, p x) / r := by
      rw [sum_div]
      exact sum_congr rfl (fun x hx => if_pos hx)
    rw [hs]
    exact le_of_eq (by ring)

#print axioms composition
#print axioms given
#print axioms transfer
end SparsePenalty.Thinning
