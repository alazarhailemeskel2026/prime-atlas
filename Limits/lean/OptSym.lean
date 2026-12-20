import OptCases
set_option autoImplicit false

/-!
# Counting by distance from one center

The five positive distance types partition the other indices. For pairs,
take a second copy of that partition and subtract one diagonal term per
index. Symmetry then combines the two orientations of unequal types.
-/
namespace Cube.Optimal

theorem sumOne (C : Code) (i : W 4) (hv : ∀ j, j ≠ i → valid (edge C i j))
    (f : Nat → Int) :
    sum 4 (fun j => ind (j≠i) * f (edge C i j)) =
      evalOne f (count C i 2) (count C i 4) (count C i 6) (count C i 8) (count C i 10) := by
  simp only [evalOne, count, ← sum_mul, ← sum_add]
  apply sum_congr
  intro j
  by_cases h : j = i
  · subst j
    simp [ind, edge, kind]
  · rcases hv j h with e | e | e | e | e <;> simp [ind, h, e]

private theorem orderedRow (i j : W 4) (f : W 4 → Int) :
    sum 4 (fun k => onPair i j k * f k) =
      ind (j≠i) * sum 4 (fun k => ind (k≠i) * f k) - ind (j≠i) * f j := by
  have entry (k : W 4) : onPair i j k * f k =
      ind (j≠i) * (ind (k≠i) * f k) - ind (k=j) * (ind (j≠i) * f j) := by
    by_cases h : k = j
    · subst k
      by_cases e : j = i <;> simp [ind, onPair, e]
    · rw [show ind (k=j) = 0 by simp [ind, h]]
      by_cases e : j = i <;> by_cases g : k = i <;> simp [ind, onPair, e, g, h]
  simp only [entry, sum_sub, mul_sum, sum_mul, sum_delta, Int.one_mul]

private theorem collectTwo (a b c d e : Int) (w : Nat → Nat → Int)
    (sym : ∀ r s, valid r → valid s → w r s = w s r) :
    evalOne (fun r => evalOne (w r) a b c d e) a b c d e -
      evalOne (fun r => w r r) a b c d e = evalTwo w a b c d e := by
  simp only [evalOne, evalTwo]
  rw [sym 4 2 (by decide) (by decide), sym 6 2 (by decide) (by decide),
      sym 8 2 (by decide) (by decide), sym 10 2 (by decide) (by decide),
      sym 6 4 (by decide) (by decide), sym 8 4 (by decide) (by decide),
      sym 10 4 (by decide) (by decide), sym 8 6 (by decide) (by decide),
      sym 10 6 (by decide) (by decide), sym 10 8 (by decide) (by decide)]
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.two_mul, Int.add_mul]
  simp only [Int.mul_assoc, Int.mul_left_comm]
  omega

theorem sumTwo (C : Code) (i : W 4) (hv : ∀ j, j ≠ i → valid (edge C i j))
    (w : Nat → Nat → Int) (sym : ∀ a b, valid a → valid b → w a b = w b a) :
    sum 4 (fun j => sum 4 (fun k => onPair i j k * w (edge C i j) (edge C i k))) =
      evalTwo w (count C i 2) (count C i 4) (count C i 6) (count C i 8) (count C i 10) := by
  rw [sum_congr (fun j => orderedRow i j (fun k => w (edge C i j) (edge C i k))), sum_sub]
  simp only [sumOne C i hv]
  rw [sumOne C i hv (fun r => evalOne (w r) (count C i 2) (count C i 4)
        (count C i 6) (count C i 8) (count C i 10)), sumOne C i hv (fun r => w r r)]
  exact collectTwo _ _ _ _ _ w sym

#print axioms sumOne
#print axioms sumTwo
end Cube.Optimal
