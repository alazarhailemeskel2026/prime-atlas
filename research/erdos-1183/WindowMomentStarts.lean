import WindowMomentLaw

/-!
# Ordered lists of starts, sampled with replacement

The start set includes every point of the window. Nonregular starts
may receive a zero contribution. Resampling a coordinate exchanges
its value with a fresh uniform start. In a product of nonnegative
costs, an earlier cost is unchanged by this exchange, so we can bound
the last cost using only its one-step average. This includes lists
with repeated starts.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

variable {S : Type} {t : ℕ}

abbrev Draw (t : ℕ) (S : Type) := Fin t → S

/-- Exchange one coordinate and a spare start. -/
private def swapStart (i : Fin t) (p : Draw t S × S) : Draw t S × S :=
  (Function.update p.1 i p.2, p.1 i)

private theorem swapStart_involutive (i : Fin t) :
    Function.Involutive (swapStart (S := S) i) := by
  rintro ⟨p, x⟩
  simp [swapStart, Function.update_idem]

variable [Fintype S]

/-- The sum over ordered lists of a resampled statistic, without
normalization. No distinctness of the sampled coordinates is used. -/
theorem resample (i : Fin t) (G : Draw t S → ℝ) :
    (∑ p, ∑ x : S, G (Function.update p i x)) =
      Fintype.card S * ∑ p, G p := by
  have he : (∑ a : Draw t S × S, G (swapStart i a).1) =
      ∑ a : Draw t S × S, G a.1 := by
    refine sum_nbij' (swapStart i) (swapStart i)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun a _ => swapStart_involutive _ a)
      (fun a _ => swapStart_involutive _ a) ?_
    intros
    rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simpa only [swapStart, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] using he

/-- The cost sees the current draw and the ordered prefix, but no
later coordinate. It suffices to require the one-coordinate condition
appearing in the induction. -/
def PrefixCost (W : Draw t S → Fin t → ℝ) : Prop :=
  ∀ p i j, i < j → ∀ x, W (Function.update p j x) i = W p i

omit [Fintype S] in
theorem prefix_of_agree {W : Draw t S → Fin t → ℝ}
    (hp : ∀ p q i, (∀ j, j ≤ i → p j = q j) → W p i = W q i) :
    PrefixCost W := by
  intro p i j hij x
  apply hp
  intro k hk
  exact Function.update_of_ne (lt_of_le_of_lt hk hij).ne _ _

/-- The bound uses the full denominator, without conditioning on
whether the new start is regular. -/
def CostBound (W : Draw t S → Fin t → ℝ) (C : ℝ) : Prop :=
  ∀ p j, (∑ x : S, W (Function.update p j x) j) ≤ Fintype.card S * C

private theorem single_step [Nonempty S] {W : Draw t S → Fin t → ℝ} {C : ℝ}
    (hp : PrefixCost W) (hb : CostBound W C) (hn : ∀ p j, 0 ≤ W p j)
    (j : Fin t) (I : Finset (Fin t)) (hI : ∀ i ∈ I, i < j) :
    (∑ p, W p j * ∏ i ∈ I, W p i) ≤ C * ∑ p, ∏ i ∈ I, W p i := by
  have hpos : 0 < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hpos
  rw [← resample j (fun p => W p j * ∏ i ∈ I, W p i), ← mul_assoc, mul_sum]
  apply sum_le_sum
  intro p _
  calc
    _ = ∑ x : S, W (Function.update p j x) j * ∏ i ∈ I, W p i := by
      apply sum_congr rfl
      intro x _
      congr 1
      exact prod_congr rfl fun i hi => hp p i j (hI i hi) x
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hb p j) (prod_nonneg fun i _ => hn p i)

/-- Reverse averaging of the scalar costs, first for an arbitrary
subcollection of the draw numbers. -/
theorem cost_sum [Nonempty S] {W : Draw t S → Fin t → ℝ} {C : ℝ}
    (hp : PrefixCost W) (hb : CostBound W C) (hn : ∀ p j, 0 ≤ W p j)
    (hc : 0 ≤ C) (I : Finset (Fin t)) :
    (∑ p, ∏ i ∈ I, W p i) ≤ (Fintype.card S : ℝ) ^ t * C ^ I.card := by
  induction I using Finset.induction_on_max with
  | h0 => simp [Draw]
  | step j I hlt ih =>
    have hj : j ∉ I := fun h => lt_irrefl _ (hlt j h)
    simp_rw [prod_insert hj, card_insert_of_notMem hj, pow_succ]
    refine (single_step hp hb hn j I hlt).trans ?_
    exact (mul_le_mul_of_nonneg_left ih hc).trans_eq (by ring)

/-- Full product bound in the normalization for t independent draws. -/
theorem cost_total [Nonempty S] {W : Draw t S → Fin t → ℝ} {C : ℝ}
    (hp : PrefixCost W) (hb : CostBound W C) (hn : ∀ p j, 0 ≤ W p j)
    (hc : 0 ≤ C) :
    (∑ p, ∏ i, W p i) ≤ (Fintype.card S : ℝ) ^ t * C ^ t := by
  simpa only [card_univ, Fintype.card_fin] using cost_sum hp hb hn hc univ

/-- Expansion over all t-tuples, with multiplicity. -/
theorem power_sum (t : ℕ) (F : S → ℝ) :
    (∑ x, F x)^t = ∑ p : Draw t S, ∏ i, F (p i) := by
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    Fintype.prod_sum (κ := fun _ : Fin t => S) (fun _ x => F x)

#print axioms resample
#print axioms cost_total
#print axioms power_sum

end WindowMoment
