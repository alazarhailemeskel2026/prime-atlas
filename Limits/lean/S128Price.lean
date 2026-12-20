import S128RowF
import S17PayBound
import S17RowT
set_option autoImplicit false

/-!
# A bound on the price of one row

Sum the chord inequalities and the triple inequalities. The two endpoint
weights on the triple intersection reproduce the chord terms. The weights
on sixth-shell overlaps use the bound for each neighbor separately. The
remaining correction cancels when summing over the centers.
-/

namespace Cube.S17.Adv

private theorem pairPrices (C : Code) (he : EvenCode C) (hd : Distinct C)
    (i : Ix) (A B : Nat → Int) (ha : chordOK (delta C i) A B) :
    12252240 * (s17 (fun j => ind (j≠i) * A (edge C i j)) -
      s17 (fun j => ind (j≠i) * (B (edge C i j) * tripleSum C i j))) ≤
      15488000 * s17 (charge C i) := by
  rw [← s17_sub, ← mul_s17, ← mul_s17]
  apply s17_le
  intro j
  by_cases h : j = i
  · subst j
    simp [charge, ind, sum_const]
  · rw [show ind (j≠i) = 1 from if_pos h, Int.one_mul, Int.one_mul]
    exact chargeBound C he hd i j (Ne.symm h) 15488000 _ _ (ha _ (validEdge C he hd i j h))

private theorem expand (x y z w : Int) : x * (y-z+w) = x*y - x*z + x*w := by
  rw [Int.mul_add, Int.mul_sub]

theorem priceBound (C : Code) (he : EvenCode C) (hd : Distinct C) (hh : holes C ≤ 127)
    (i : Ix) (A B U : Nat → Int) (W : Nat → Nat → Int) (J : Int) (L : Nat → Nat → Nat → Int)
    (ha : chordOK (delta C i) A B) (hw : weightOK (delta C i) B U W J L)
    (hu : ∀ a, valid a → 0 ≤ U a) :
    12252240 * price C i A U W J ≤ 30976000 * s17 (charge C i) + 12252240 * correction C L i := by
  have term (j k : Ix) :
      onPair i j k * (W (edge C i j) (edge C i k) +
        (q (edge C i j) + q (edge C i k)) * K (delta C i) (edge C j k) + J * q (edge C j k)) ≤
      onPair i j k * (L (edge C i j) (edge C i k) (edge C j k) -
        (B (edge C i j) + B (edge C i k)) * T3 (edge C i j) (edge C i k) (edge C j k) +
        (U (edge C i j) + U (edge C i k)) * F (edge C i j) (edge C i k) (edge C j k)) := by
    by_cases h : j≠i ∧ k≠i ∧ k≠j
    · obtain ⟨a, b, c⟩ := h
      exact Int.mul_le_mul_of_nonneg_left
        (hw _ _ _ (validEdge C he hd i j a) (validEdge C he hd i k b)
          (validEdge C he hd j k c) (eligibleEdge C i j k)) ind_nonneg
    · simp [onPair, ind, h]
  have weights := s17_le (fun j => s17_le (term j))
  simp only [expand, s17_sub, s17_add] at weights
  rw [← rowT C i B] at weights
  have pairs := pairPrices C he hd i A B ha
  have overlaps := rowF C he hd hh i U hu
  simp only [price, correction, Int.mul_sub, s17_sub]
  omega

#print axioms priceBound
end Cube.S17.Adv
