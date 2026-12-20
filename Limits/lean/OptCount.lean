import OptSym
import OptCancel
set_option autoImplicit false

/-!
# Size and weighted sum of one distance distribution

With the distance to the center omitted, the five frequencies sum to
fifteen. If all fifteen occurrences are in the distance-eight class,
truncating at ten has left every off-diagonal distance unchanged.
-/
namespace Cube.Optimal

theorem countNonneg (C : Code) (i : W 4) (d : Nat) : 0 ≤ count C i d :=
  sum_nonneg (fun _ => ind_nonneg)

theorem counts (C : Code) (he : EvenCode C) (hd : Distinct C) (i : W 4) :
    count C i 2 + count C i 4 + count C i 6 + count C i 8 + count C i 10 = 15 ∧
    delta C i = 3 * count C i 2 + 2 * count C i 4 + count C i 6 - count C i 10 := by
  have hv := validEdge C he hd i
  constructor
  · have h := sumOne C i hv (fun _ => 1)
    have off (j : W 4) : ind (j≠i) = 1 - ind (j=i) := by
      by_cases e : j = i <;> simp [ind, e]
    simp only [evalOne, Int.mul_one, off, sum_sub, sum_const, sum_delta] at h
    exact h.symm
  · have h := sumOne C i hv q
    have off (j : W 4) : ind (j≠i) * q (edge C i j) = q (edge C i j) := by
      by_cases e : j = i
      · subst j
        simp [edge, kind, q]
      · simp [ind, e]
    simp only [off, evalOne, show q 2 = 3 from rfl, show q 4 = 2 from rfl,
      show q 6 = 1 from rfl, show q 8 = 0 from rfl, show q 10 = -1 from rfl] at h
    unfold delta
    omega

theorem pure (C : Code) (he : EvenCode C) (hd : Distinct C) (i : W 4)
    (h : count C i 8 = 15) (j : W 4) (ne : i ≠ j) : dist (C i) (C j) = 8 := by
  have total := (counts C he hd i).1
  have := countNonneg C i 2
  have := countNonneg C i 4
  have := countNonneg C i 6
  have := countNonneg C i 10
  have hit : 1 ≤ count C i (edge C i j) := by
    have b := term_le_sum (f := fun k => ind (edge C i k = edge C i j))
      (fun _ => ind_nonneg) j
    rw [show ind (edge C i j = edge C i j) = 1 by simp [ind]] at b
    exact b
  have e : edge C i j = 8 := by
    rcases validEdge C he hd i j ne.symm with d | d | d | d | d <;> rw [d] at hit <;> omega
  unfold edge kind at e
  omega

#print axioms countNonneg
#print axioms counts
#print axioms pure
end Cube.Optimal
