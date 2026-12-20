import OptPSD
import OptDefs

set_option autoImplicit false
namespace Cube.Optimal

private theorem coefficient (C : Code) (he : EvenCode C) (hd : Distinct C) (i j : W 4) :
    15 - 2 * (dist (C i) (C j) : Int) ≤ 16 * ind (j=i) - 1 + 4 * q (edge C i j) := by
  have p : dist (C i) (C j) % 2 = 0 := by
    rw [dist_parity]
    have := he i
    have := he j
    omega
  by_cases h : j=i
  · subst j
    simp only [edge,dist_self,ind,if_true]
    decide
  · have nd : dist (C i) (C j) ≠ 0 :=
      fun eq => h (hd _ _ ((dist_zero _ _).mp eq)).symm
    simp only [ind, if_neg h, edge, kind, q]
    split <;> omega

/-- Weighted distance estimate. The type clipping at 10 only increases
    off-diagonal entries. Even parity removes the floor at smaller
    distances. At equal indices q vanishes, so the diagonal is 15. -/
theorem gram (C : Code) (he : EvenCode C) (hd : Distinct C)
    (bound : ∀ i, delta C i ≤ 20) : 0 ≤ sum 4 (gramTerm C) :=
  weightedGram C (fun i j => q (edge C i j)) (delta C) (coefficient C he hd) bound

end Cube.Optimal
#print axioms Cube.Optimal.gram
