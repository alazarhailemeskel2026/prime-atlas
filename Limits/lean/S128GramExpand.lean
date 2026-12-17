import S128Gram
set_option autoImplicit false
namespace Cube.S17.Adv

private theorem zeroEdge (C : Code) (i : Ix) : q (edge C i i) = 0 := by
  simp only [edge,dist_self]
  decide

private theorem swapEdge (C : Code) (i j : Ix) : edge C i j = edge C j i := by
  simp only [edge,dist_symm (C i) (C j)]

private def single (C : Code) (i j : Ix) : Int :=
  ind (j ≠ i) * (q (edge C i j) * (22 - 16 * q (edge C i j)))

private def mixed (C : Code) (i j k : Ix) : Int :=
  onPair i j k * (q (edge C i j) * (22 - 16 * q (edge C j k)))

/- Fix i,j. The diagonal contribution k=i and the mixed terms exhaust all
   k other than j. The missing k=j term is removed on the right. -/
private theorem allocate (C : Code) (i j k : Ix) :
    ind (k=i) * single C i j + mixed C i j k =
    q (edge C i j) * ((22 - 16 * q (edge C j k)) - ind (k=j) * 22) := by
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

private theorem collect (C : Code) (i j : Ix) :
    single C i j + s17 (mixed C i j) = 16 * (q (edge C i j) * (22 - delta C j)) := by
  have t := s17_congr (allocate C i j)
  rw [s17_add,s17_mul,s17_delta,Int.one_mul,mul_s17,s17_sub,s17_sub,s17_const,mul_s17,
      s17_mul,s17_delta,Int.one_mul] at t
  have z : 17 * 22 - 16 * delta C j - 22 = 16 * (22 - delta C j) := by omega
  rw [t, Int.mul_left_comm 16, ← z]; rfl
  

private theorem distribute (C : Code) (i j k : Ix) :
    onPair i j k * ((q (edge C i j) + q (edge C i k)) * (22 - 16 * q (edge C j k))) =
    mixed C i j k + mixed C i k j := by
  have h : onPair i j k = onPair i k j := by
    have h : (j≠i ∧ k≠i ∧ k≠j) ↔ (k≠i ∧ j≠i ∧ j≠k) :=
      ⟨fun ⟨a,b,c⟩ => ⟨b,a,Ne.symm c⟩, fun ⟨a,b,c⟩ => ⟨b,a,Ne.symm c⟩⟩
    simp only [onPair, ind, h]
  simp only [Int.add_mul,Int.mul_add,mixed,h,swapEdge C j k]

private theorem gather (C : Code) (i : Ix) :
    2 * s17 (single C i) +
      s17 (fun j => s17 (fun k =>
        onPair i j k * ((q (edge C i j) + q (edge C i k)) * (22 - 16 * q (edge C j k))))) =
    32 * s17 (fun j => q (edge C i j) * (22 - delta C j)) := by
  have z := s17_congr (collect C i)
  rw [s17_add,mul_s17 16] at z
  simp only [distribute C, s17_add]
  have t := s17_comm (mixed C i)
  rw [← t]
  change 2 * s17 (single C i) + (s17 (fun x => s17 (mixed C i x)) +
          s17 (fun x => s17 (mixed C i x))) = _
  omega

/-- For fixed i, express the weighted Gram estimate in the linear
    and quadratic distance data used by the profile certificate. -/
theorem gramExpand (C : Code) (i : Ix) :
    32 * s17 (fun j => q (edge C i j) * (22 - delta C j)) =
      2 * s17 (fun j => ind (j≠i) * (q (edge C i j) * (22 - 16 * q (edge C i j)))) +
      s17 (fun j => s17 (fun k =>
        onPair i j k * ((q (edge C i j) + q (edge C i k)) * (22 - 16 * q (edge C j k))))) :=
  (gather C i).symm

end Cube.S17.Adv
#print axioms Cube.S17.Adv.gramExpand
