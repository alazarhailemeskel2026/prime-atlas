import OptCases
import OptGram
set_option autoImplicit false
namespace Cube.Optimal

private theorem zeroEdge (C : Code) (i : W 4) : q (edge C i i) = 0 := by
  simp only [edge,dist_self]
  decide

private theorem swapEdge (C : Code) (i j : W 4) : edge C i j = edge C j i := by
  simp only [edge,dist_symm (C i) (C j)]

private def single (C : Code) (i j : W 4) : Int :=
  ind (j ≠ i) * (q (edge C i j) * (4 - 3 * q (edge C i j)))

private def mixed (C : Code) (i j k : W 4) : Int :=
  onPair i j k * (q (edge C i j) * (4 - 3 * q (edge C j k)))

/- Fix i,j. The diagonal contribution k=i and the mixed terms exhaust all
   k other than j. The missing k=j term is removed on the right. -/
private theorem allocate (C : Code) (i j k : W 4) :
    ind (k=i) * single C i j + mixed C i j k =
    q (edge C i j) * ((4 - 3 * q (edge C j k)) - ind (k=j) * 4) := by
  by_cases a : j=i
  · subst j
    simp only [single,mixed,zeroEdge,Int.zero_mul,Int.mul_zero,Int.zero_add]
  by_cases b : k=i
  · subst k
    have c := Ne.symm a
    simp [single,mixed,onPair,ind,a,c,swapEdge C j i]
  by_cases c : k=j
  · subst k
    simp [single,mixed,onPair,ind,a,zeroEdge]
  · simp [single,mixed,onPair,ind,a,b,c]

private theorem collect (C : Code) (i j : W 4) :
    single C i j + sum 4 (mixed C i j) = 3 * (q (edge C i j) * (20 - delta C j)) := by
  have t := sum_congr (allocate C i j)
  rw [sum_add,sum_mul,sum_delta,Int.one_mul,mul_sum,sum_sub,sum_sub,sum_const,mul_sum,
      sum_mul,sum_delta,Int.one_mul] at t
  have z : (2:Int)^4 * 4 - 3 * delta C j - 4 = 3 * (20 - delta C j) := by omega
  rw [t, Int.mul_left_comm 3, ← z]; rfl
  

private theorem distribute (C : Code) (i j k : W 4) :
    onPair i j k * ((q (edge C i j) + q (edge C i k)) * (4 - 3 * q (edge C j k))) =
    mixed C i j k + mixed C i k j := by
  have h : onPair i j k = onPair i k j := by
    have h : (j≠i ∧ k≠i ∧ k≠j) ↔ (k≠i ∧ j≠i ∧ j≠k) :=
      ⟨fun ⟨a,b,c⟩ => ⟨b,a,Ne.symm c⟩, fun ⟨a,b,c⟩ => ⟨b,a,Ne.symm c⟩⟩
    simp only [onPair, ind, h]
  simp only [Int.add_mul,Int.mul_add,mixed,h,swapEdge C j k]

private theorem gather (C : Code) (i : W 4) :
    2 * sum 4 (single C i) +
      sum 4 (fun j => sum 4 (fun k =>
        onPair i j k * ((q (edge C i j) + q (edge C i k)) * (4 - 3 * q (edge C j k))))) =
    6 * sum 4 (fun j => q (edge C i j) * (20 - delta C j)) := by
  have z := sum_congr (collect C i)
  rw [sum_add,mul_sum 3] at z
  simp only [distribute C, sum_add]
  have t := sum_comm (mixed C i)
  rw [← t]
  change 2 * sum 4 (single C i) + (sum 4 (fun x => sum 4 (mixed C i x)) +
          sum 4 (fun x => sum 4 (mixed C i x))) = _
  omega

/-- For fixed i, express the weighted Gram estimate in the linear
    and quadratic distance data used by the profile certificate. -/
theorem gramExpand (C : Code) (i : W 4) :
    6 * gramTerm C i =
    24 * delta C i * delta C i +
      (20 - delta C i) *
      (2 * sum 4 (fun j => ind (j≠i) * (q (edge C i j) * (4 - 3 * q (edge C i j)))) +
       sum 4 (fun j => sum 4 (fun k =>
         onPair i j k * ((q (edge C i j) + q (edge C i k)) * (4 - 3 * q (edge C j k)))))) := by
  have h := gather C i
  unfold single at h
  rw [h,gramTerm,Int.mul_add,Int.mul_left_comm (20 - delta C i) 6,
      ← Int.mul_assoc 6, ← Int.mul_assoc 6]
  rfl

end Cube.Optimal
#print axioms Cube.Optimal.gramExpand
