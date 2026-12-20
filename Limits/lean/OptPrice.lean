import OptWeights
import OptCancel
import OptPayBound
import OptRowT
set_option autoImplicit false

/-!
# A bound on the price of one row

Sum the chord bound over all other centers. The two endpoint weights
on each triple account for twice its contribution to this sum. This
leaves the correction term, which cancels upon summing over rows.
-/

namespace Cube.Optimal

private theorem pairPrices (C : Code) (he : EvenCode C) (hd : Distinct C)
    (i : W 4) (A B : Nat → Int) (ha : chordOK (delta C i) A B) :
    720720 * (sum 4 (fun j => ind (j≠i) * A (edge C i j)) -
      sum 4 (fun j => ind (j≠i) * (B (edge C i j) * tripleSum C i j))) ≤
      600000 * sum 4 (charge C i) := by
  rw [← sum_sub, ← mul_sum, ← mul_sum]
  apply sum_le
  intro j
  by_cases h : j = i
  · subst j
    simp [charge, ind, sum_const]
  · rw [show ind (j≠i) = 1 from if_pos h, Int.one_mul, Int.one_mul]
    exact chargeBound C he hd i j (Ne.symm h) 600000 _ _ (ha _ (validEdge C he hd i j h))

theorem priceBound (C : Code) (he : EvenCode C) (hd : Distinct C) (i : W 4)
    (A B : Nat → Int) (W : Nat → Nat → Int) (L : Nat → Nat → Nat → Int)
    (ha : chordOK (delta C i) A B) (hw : weightOK (delta C i) B W L) :
    720720 * price C i A W ≤ 1200000 * sum 4 (charge C i) + 720720 * correction C L i := by
  have term (j k : Cube.W 4) :
      onPair i j k * (W (edge C i j) (edge C i k) +
        (q (edge C i j) + q (edge C i k)) * K (delta C i) (edge C j k)) ≤
      onPair i j k * (L (edge C i j) (edge C i k) (edge C j k) -
        (B (edge C i j) + B (edge C i k)) * T3 (edge C i j) (edge C i k) (edge C j k)) := by
    by_cases h : j≠i ∧ k≠i ∧ k≠j
    · obtain ⟨a, b, c⟩ := h
      exact Int.mul_le_mul_of_nonneg_left
        (hw _ _ _ (validEdge C he hd i j a) (validEdge C he hd i k b)
          (validEdge C he hd j k c) (eligibleEdge C i j k)) ind_nonneg
    · simp [onPair, ind, h]
  have weights := sum_le (fun j => sum_le (term j))
  simp only [Int.mul_sub, sum_sub] at weights
  rw [← rowT C i B] at weights
  have pairs := pairPrices C he hd i A B ha
  unfold price correction
  omega

#print axioms priceBound
end Cube.Optimal
