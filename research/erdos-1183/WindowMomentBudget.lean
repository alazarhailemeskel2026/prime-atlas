import WindowMomentBounds

/-!
# Paying scalar costs using incidence bounds

The class index can encode the matrix data, the collision case, the
last triple stage and the alternative branch. A base charge is paid
only once, without a factor for the number of classes. Classes may
overlap. Their frequency estimates concern the full start set.

A separate logarithmic inequality combines the conditional losses for
the sentinels and the stages into the constant in the moment bound.
The numerical inputs are finite and explicit, without using any
asymptotic estimates.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

variable {S I J : Type} [Fintype S] {t : ℕ}

/-- A fixed-prefix estimate. A nonexceptional start has cost at
most base, and exceptional starts can use any of the listed charges. -/
theorem incidence_sum (W : S → ℝ) (A : Finset I) (U : I → Finset S)
    (charge freq : I → ℝ) {base C : ℝ}
    (hW : ∀ x, W x ≤ base + ∑ a ∈ A, if x ∈ U a then charge a else 0)
    (hn : ∀ a ∈ A, 0 ≤ charge a)
    (hfreq : ∀ a ∈ A, ((U a).card : ℝ) ≤ (Fintype.card S : ℝ) * freq a)
    (hcost : base + ∑ a ∈ A, freq a * charge a ≤ C) :
    (∑ x, W x) ≤ (Fintype.card S : ℝ) * C := by
  refine (sum_le_sum (s := univ) (fun x _ => hW x)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _))
  rw [mul_add, mul_sum]
  refine add_le_add le_rfl (sum_le_sum ?_)
  intro a ha
  rw [← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hfreq a ha) (hn a ha)

/-- If there are at most 2^G classes and every class saves at least G
bits after all its losses, their combined excess cost is at most one.
Both terms of a late-test replacement may occur in this sum. -/
theorem incidence_bits (W : S → ℝ) (A : Finset I) (U : I → Finset S)
    (loss gain : I → ℝ) {base G : ℝ}
    (hW : ∀ x, W x ≤ base + ∑ a ∈ A, if x ∈ U a then (2 : ℝ) ^ loss a else 0)
    (hcount : (A.card : ℝ) ≤ (2 : ℝ) ^ G)
    (hfreq : ∀ a ∈ A, ((U a).card : ℝ) ≤ (Fintype.card S : ℝ) * (2 : ℝ) ^ (-gain a))
    (hgap : ∀ a ∈ A, loss a + G ≤ gain a) :
    (∑ x, W x) ≤ (Fintype.card S : ℝ) * (base + 1) := by
  refine incidence_sum W A U (fun a => (2 : ℝ) ^ loss a) (fun a => (2 : ℝ) ^ (-gain a))
    hW (fun _ _ => by positivity) hfreq (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ _a ∈ A, (2 : ℝ) ^ (-G) := by
      apply sum_le_sum
      intro a ha
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hgap a ha])
    _ ≤ 1 := by
      rw [sum_const, nsmul_eq_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr hcount

/-- Fresh starts are charged after fixing every possible prefix.
The finite exceptional families can be different at each prefix. -/
theorem cost_of_incidence {W : Draw t S → Fin t → ℝ} {base : ℝ}
    (h : ∀ p i, ∃ (A : Finset I) (U : I → Finset S) (loss gain : I → ℝ) (G : ℝ),
      (∀ x, W (Function.update p i x) i ≤ base +
        ∑ a ∈ A, if x ∈ U a then (2 : ℝ) ^ loss a else 0) ∧
      (A.card : ℝ) ≤ (2 : ℝ) ^ G ∧
      (∀ a ∈ A, ((U a).card : ℝ) ≤ (Fintype.card S : ℝ) * (2 : ℝ) ^ (-gain a)) ∧
      (∀ a ∈ A, loss a + G ≤ gain a)) :
    CostBound W (base + 1) := by
  intro p i
  obtain ⟨A, U, loss, gain, G, hw, hn, hf, hg⟩ := h p i
  exact incidence_bits _ A U loss gain hw hn hf hg

/-- With an aggregate logarithmic loss at most t log 2, taking twice
the scalar budget as the moment constant covers all stage overheads. -/
theorem overhead {B C b : ℝ} {D d : J → ℝ} {T : Finset J}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : ∀ j ∈ T, 0 ≤ D j)
    (hb : B ≤ Real.exp b) (hd : ∀ j ∈ T, D j ≤ Real.exp (d j))
    (hl : b + ∑ j ∈ T, d j ≤ t * Real.log 2) :
    B * (∏ j ∈ T, D j) * C ^ t ≤ (2 * C) ^ t := by
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hC _)
  calc
    _ ≤ B * ∏ j ∈ T, Real.exp (d j) := mul_le_mul_of_nonneg_left (prod_le_prod hD hd) hB
    _ ≤ Real.exp b * ∏ j ∈ T, Real.exp (d j) :=
      mul_le_mul_of_nonneg_right hb (prod_nonneg fun _ _ => (Real.exp_pos _).le)
    _ = Real.exp (b + ∑ j ∈ T, d j) := by rw [Real.exp_add, Real.exp_sum]
    _ ≤ Real.exp (t * Real.log 2) := Real.exp_monotone hl
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

#print axioms incidence_sum
#print axioms cost_of_incidence
#print axioms overhead

end WindowMoment
