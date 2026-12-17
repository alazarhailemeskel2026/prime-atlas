import S128PriceDefs
import S128Energy
set_option autoImplicit false

namespace Cube.S17.Adv

/-- Deleting the selected center from the ordered double sum removes
its row and its column. Their common diagonal entry is zero. -/
private theorem removeCenter (C : Code) (i : Ix) :
    s17 (delta C) = s17 (fun j => s17 (fun k => onPair i j k * q (edge C j k))) +
      delta C i + delta C i := by
  have diag (j : Ix) : q (edge C j j) = 0 := by
    rw [edge, dist_self]
    rfl
  have entry (j k : Ix) : q (edge C j k) =
      onPair i j k * q (edge C j k) + ind (j=i) * q (edge C i k) +
      ind (k=i) * q (edge C i j) := by
    by_cases a : j=i
    · subst j
      simp [diag, onPair, ind]
    by_cases b : k=i
    · subst k
      have h : edge C j i = edge C i j := by unfold edge; rw [dist_symm]
      simp [onPair, ind, a, h]
    by_cases c : k=j
    · subst k
      simp [diag, onPair, ind, a]
    · simp [onPair, ind, a, b, c]
  have result := s17_congr (fun j => s17_congr (entry j))
  simp only [s17_add, mul_s17, s17_mul, s17_delta, Int.one_mul] at result
  exact result

/-- Four consecutive supporting lines supply the four outer terms of
the bound. Averaging the middle two cancels the truncation adjustment. -/
theorem energyRead (C : Code) (he : EvenCode C) (hd : Distinct C) (i : Ix)
    (bound : extra C i ≤ boundExtra (count C i 4) (count C i 6) (count C i 8) (count C i 10)) :
    2 * (rowEnergy C i - delta C i) ≤
      s17 (fun j => s17 (fun k => onPair i j k * q (edge C j k))) := by
  have low : 0 ≤ extra C i := s17_nonneg (fun _ =>
    Int.add_nonneg ind_nonneg (Int.mul_nonneg (by decide) ind_nonneg))
  have six := tangent C he hd i 6
  have seven := tangent C he hd i 7
  have eight := tangent C he hd i 8
  have nine := tangent C he hd i 9
  have split := removeCenter C i
  dsimp only [rowEnergy, energy]
  omega

end Cube.S17.Adv
#print axioms Cube.S17.Adv.energyRead
