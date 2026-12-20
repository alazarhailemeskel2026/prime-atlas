import OptDefs
import Inter
set_option autoImplicit false

/-!
# Two necessary inequalities for a distance distribution

For any chosen center and set of even radii, count points at those radii
by first assigning one unit to each missed word and then counting all
incidences with covering balls. The sum of the two shell counts for
radii 8 and 10 must be bounded before merging distances 10, 12 and 14.
-/
namespace Cube.Optimal

private theorem radial_test (C : Code) (he : EvenCode C) (i : W 4)
    (p : Nat → Prop) [DecidablePred p] (pe : ∀ d, p d → d % 2 = 0)
    (cost : Nat → Int) (bound : ∀ j : Fin 16, j.val % 2 = 0 →
      inter (fun d => ind (p d)) ball 15 j.val ≤ cost (kind j.val)) :
    inter (fun d => ind (p d)) (fun _ => 1) 15 0 ≤
      sum 4 (fun j => cost (edge C i j)) + holes C := by
  calc
    _ = sum 15 (fun y => ind (p (dist y (C i)))) := by
      have h := sum_inter (fun d => ind (p d)) (fun _ => 1) (C i) (C i)
      simp only [Int.mul_one, dist_self] at h
      exact h.symm
    _ ≤ sum 15 (fun y => ind (p (dist y (C i))) * mass C y + hole C y) := by
      apply sum_le
      intro y
      by_cases h : p (dist y (C i))
      · have par := pe _ h
        rw [dist_parity] at par
        have hi := he i
        have hy : wt y % 2 = 0 := by omega
        have mn : 0 ≤ mass C y := sum_nonneg (fun _ => ind_nonneg)
        simp only [hole, ind, h, hy, ↓reduceIte, Int.one_mul, true_and]
        split <;> omega
      · simp only [ind, h, ↓reduceIte, Int.zero_mul, Int.zero_add]
        exact ind_nonneg
    _ = sum 4 (fun j =>
          inter (fun d => ind (p d)) ball 15 (dist (C i) (C j))) + holes C := by
      rw [sum_add]
      apply congrArg (· + holes C)
      simp only [mass, ← mul_sum]
      rw [sum_comm]
      exact sum_congr (fun j => sum_inter (fun d => ind (p d)) ball (C i) (C j))
    _ ≤ _ := by
      apply Int.add_le_add _ (Int.le_refl _)
      apply sum_le
      intro j
      have par : dist (C i) (C j) % 2 = 0 := by
        rw [dist_parity]
        have hi := he i
        have hj := he j
        omega
      exact bound ⟨_, Nat.lt_succ_of_le (dist_le _ _)⟩ par

private def cost6 (d : Nat) : Int :=
  715 * ind (d = 2) + 715 * ind (d = 4) + 595 * ind (d = 6) +
    420 * ind (d = 8) + 210 * ind (d = 10)

private def cost810 (d : Nat) : Int :=
  330 * ind (d = 4) + 666 * ind (d = 6) +
    946 * ind (d = 8) + 1221 * ind (d = 10)

private theorem bound6 : ∀ j : Fin 16, j.val % 2 = 0 →
    inter (fun d => ind (d = 6)) ball 15 j.val ≤ cost6 (kind j.val) := by
  decide +kernel

private theorem bound810 : ∀ j : Fin 16, j.val % 2 = 0 →
    inter (fun d => ind (d = 8 ∨ d = 10)) ball 15 j.val ≤ cost810 (kind j.val) := by
  decide +kernel

private theorem size6 :
    inter (fun d => ind (d = 6)) (fun _ => 1) 15 0 = 5005 := by decide +kernel

private theorem size810 :
    inter (fun d => ind (d = 8 ∨ d = 10)) (fun _ => 1) 15 0 = 9438 := by decide +kernel

/-- The shell bounds permit repeated centers. The distinctness hypothesis
is retained so that the inputs match the other distribution bounds. -/
theorem radial (C : Code) (he : EvenCode C) (_hd : Distinct C)
    (hh : holes C ≤ 688) (i : W 4) :
    4317 ≤ 715 * count C i 2 + 715 * count C i 4 + 595 * count C i 6 +
      420 * count C i 8 + 210 * count C i 10 ∧
    8750 ≤ 330 * count C i 4 + 666 * count C i 6 +
      946 * count C i 8 + 1221 * count C i 10 := by
  have lo := radial_test C he i (fun d => d = 6) (by intro d; omega) cost6 bound6
  have hi := radial_test C he i (fun d => d = 8 ∨ d = 10) (by intro d; omega) cost810 bound810
  simp only [size6, size810, cost6, cost810, sum_add, mul_sum] at lo hi
  unfold count
  constructor <;> omega

end Cube.Optimal
#print axioms Cube.Optimal.radial
