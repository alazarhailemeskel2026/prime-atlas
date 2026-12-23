import MaskInductionBase
import MaskInductionNumbers

/-!
# Moving weights and padding

A charge list is indexed by the number of higher bands for padded
products, or by the dyadic exponent of the scale for error terms.
At index j the argument only needs O((j+1)n) padding and unit charges
and at most 4(j+1) occurrences of each moving atom. In particular the
two possible switches and the two types of product suffice. The bounds
below hold for the actual candidate after the signs are observed.
-/

set_option autoImplicit false
open Finset PilotTransfer
open scoped Classical
noncomputable section

namespace MaskInduction

variable {H : Candidate} {I : Window} {A : ℤ → Prop}

/-- Both extreme ideals are constraints, even for the empty poset. -/
theorem mass_lt_length (h : H.Admissible I.l I.n A) :
    WeightedPoset.mass H.weight univ < I.n := by
  have hl : I.l ≤ H.shift := by
    simpa [Candidate.rank, WeightedPoset.rank, WeightedPoset.mass] using
      (h ∅ WeightedPoset.empty_ideal).1
  have hu := (h univ WeightedPoset.full_ideal).2.1
  unfold Candidate.rank WeightedPoset.rank at hu
  omega

structure Charges (H : Candidate) where
  ids : Finset ℕ
  label : ℕ → ℕ
  fixed : ℕ → ℕ
  moving : ℕ → Finset H.carrier

namespace Charges

def group (Q : Charges H) (j : ℕ) := Q.ids.filter fun i => Q.label i = j

def mass (Q : Charges H) (i : ℕ) := WeightedPoset.mass H.weight (Q.moving i)

def cost (Q : Charges H) (v : ℝ) :=
  ∑ i ∈ Q.ids, decay v (Q.label i) * ((Q.fixed i : ℝ) + Q.mass i)

/-- The label bounds are before discounting or summing. -/
structure Local (Q : Charges H) (F : ℝ) (n : ℕ) : Prop where
  padding : ∀ j, (∑ i ∈ Q.group j, (Q.fixed i : ℝ)) ≤ F * ((j : ℝ) + 1) * n
  multiplicity : ∀ j (x : H.carrier),
    ((Q.group j).filter fun i => x ∈ Q.moving i).card ≤ 4 * (j+1)

variable {Q : Charges H} {F v : ℝ}

theorem Local.moving_sum (hq : Q.Local F I.n) (h : H.Admissible I.l I.n A) (j : ℕ) :
    (∑ i ∈ Q.group j, Q.mass i) ≤ 4 * (j+1) * I.n := by
  have he : ∀ i ∈ Q.group j, Q.mass i =
      ∑ x : H.carrier, if x ∈ Q.moving i then H.weight x else 0 := by
    intro i _
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rfl
  rw [sum_congr rfl he, sum_comm]
  apply le_trans _ (Nat.mul_le_mul_left _ (mass_lt_length h).le)
  rw [WeightedPoset.mass, mul_sum]
  apply sum_le_sum
  intro x _
  rw [← sum_filter, sum_const, Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (hq.multiplicity j x)

theorem Local.cost_bound (hq : Q.Local F I.n) (h : H.Admissible I.l I.n A)
    (hv : 0 < v) (hf : 0 ≤ F) :
    Q.cost v ≤ (F + 4) * series v * I.n := by
  have hmap : ∀ i ∈ Q.ids, Q.label i ∈ Q.ids.image Q.label :=
    fun _ => mem_image_of_mem Q.label
  rw [cost, ← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ j ∈ Q.ids.image Q.label, (F + 4) * envelope v j * I.n := by
      apply sum_le_sum
      intro j _
      have he : ∑ i ∈ Q.group j, decay v (Q.label i) * ((Q.fixed i : ℝ) + Q.mass i) =
          decay v j * ∑ i ∈ Q.group j, ((Q.fixed i : ℝ) + Q.mass i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
      have hm : (∑ i ∈ Q.group j, (Q.mass i : ℝ)) ≤ 4 * ((j : ℝ)+1) * I.n := by
        exact_mod_cast hq.moving_sum h j
      change (∑ i ∈ Q.group j, decay v (Q.label i) * ((Q.fixed i : ℝ) + Q.mass i)) ≤ _
      rw [he, sum_add_distrib]
      refine (mul_le_mul_of_nonneg_left (add_le_add (hq.padding j) hm)
        (decay_pos _ _).le).trans ?_
      have hj : (j : ℝ)+1 ≤ ((j : ℝ)+1)^2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      unfold envelope
      calc
        _ = (F + 4) * (((j : ℝ)+1) * decay v j) * I.n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj (decay_pos _ _).le)
            (by positivity)) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (envelope_sum hv _) (by positivity)) (Nat.cast_nonneg _)

end Charges

#print axioms mass_lt_length
#print axioms Charges.Local.moving_sum
#print axioms Charges.Local.cost_bound
end MaskInduction
