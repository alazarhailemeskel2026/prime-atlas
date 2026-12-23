import PilotRegularWeak

/-!
# Passing from the power sum of incidences to the first moment

This elementary interpolation bound avoids analytic integration.
The threshold is D times the minimum weight on the parent interval.
When D^r = 2^(3b) the exponential factor in the Carleson constant
therefore appears only with exponent 1/r in the answer.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

variable {α : Type} {r : ℕ} {c x : ℝ}

/-- The two cases compare an individual site to a positive threshold. -/
private theorem threshold (hr : 0 < r) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    c ^ r * x ≤ c * (c ^ r + x ^ r) := by
  rcases le_total x c with h | h
  · calc
      _ ≤ c ^ r * c := mul_le_mul_of_nonneg_left h (pow_nonneg hc _)
      _ = c * c ^ r := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hx _)) hc
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    calc
      _ = c * (c ^ n * x) := by rw [pow_succ]; ring
      _ ≤ c * (x ^ n * x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc h _) hx) hc
      _ ≤ _ := by
        rw [← pow_succ]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hc _)) hc

theorem incidence (T : Finset α) (K : α → Finset ℤ) {g : ℤ → ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (hg : ∀ z, 0 ≤ g z) :
    c ^ r * (∑ i ∈ T, ∑ z ∈ K i, g z) ≤
      c * ((∑ i ∈ T, ((K i).card : ℝ)) * c ^ r + ∑ i ∈ T, ∑ z ∈ K i, g z ^ r) := by
  rw [mul_sum, sum_mul, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply le_trans (sum_le_sum fun z _ => threshold hr hc (hg z))
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]

/-- Purely numerical step. The first factor 18 comes from applying
regularity to a triple. The second factor 6 is on the whole interval. -/
theorem packing_arithmetic {b n D m A P W U : ℝ} (r : ℕ)
    (hb : 0 ≤ b) (hn : 0 ≤ n) (hD : 0 < D) (hm : 0 < m)
    (hU : n*m ≤ U) (hA : A ≤ 4*(b+1)*n)
    (hP : P ≤ 18 * (196 * D ^ r) * (6 * m ^ r * n))
    (hW : (D*m) ^ r * W ≤ D*m * (A * (D*m)^r + P)) :
    W ≤ 21172 * (b+1) * D * U := by
  apply le_of_mul_le_mul_left _ (pow_pos (mul_pos hD hm) r)
  calc
    _ ≤ D*m * (A * (D*m)^r + P) := hW
    _ ≤ D*m * (4*(b+1)*n * (D*m)^r + 18 * (196 * D ^ r) * (6 * m ^ r * n)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hA (by positivity)) hP) (by positivity)
    _ = (D*m)^r * ((4*(b+1)+21168)*D*(n*m)) := by rw [mul_pow]; ring
    _ ≤ (D*m)^r * (21172 * (b+1) * D * (n*m)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hb]) hD.le) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hU (by positivity)) (by positivity)

#print axioms incidence
#print axioms packing_arithmetic
end PilotRegular
