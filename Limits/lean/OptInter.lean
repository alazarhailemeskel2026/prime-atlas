import OptTables
import Inter
import InterTriple
set_option autoImplicit false

/-!
# Intersections of balls of even radii

The two- and three-distance recurrences run over all binary words.
The cap indicator retains even distances at most four. Every side
larger than eight has empty intersection and can be truncated at ten.
The kernel checks the entries including all permutations of the sides.
-/

namespace Cube.Optimal

theorem capSum (a : W 15) : sum 15 (fun y => cap (dist y a)) = 1471 := by
  have h := sum_inter cap (fun _ => 1) a a
  simp only [Int.mul_one, dist_self] at h
  rw [h]
  decide +kernel

private theorem checkPair : ∀ e : Fin 16, e.val % 2 = 0 → 0 < e.val →
    inter cap cap 15 e.val = P (kind e.val) := by decide +kernel

theorem pairInter (a b : W 15) (ab : dist a b % 2 = 0) (ne : a ≠ b) :
    sum 15 (fun y => cap (dist y a) * cap (dist y b)) = P (kind (dist a b)) := by
  rw [sum_inter]
  have p : dist a b ≠ 0 := fun h => ne ((dist_zero _ _).mp h)
  exact checkPair ⟨dist a b, Nat.lt_succ_of_le (dist_le _ _)⟩ ab (Nat.pos_of_ne_zero p)

private def test (i j k : Nat) : Int := cap i * cap j * cap k

set_option maxHeartbeats 4000000 in
private theorem checkTriple : ∀ i j k : Fin 8, 0<i.val → 0<j.val → 0<k.val →
    i.val ≤ j.val+k.val → j.val ≤ i.val+k.val → k.val ≤ i.val+j.val →
    i.val+j.val+k.val ≤ 15 →
    triple test 15 (2*i.val) (2*j.val) (2*k.val) =
      T3 (kind (2*i.val)) (kind (2*j.val)) (kind (2*k.val)) := by decide +kernel

theorem tripleInter (a b c : W 15)
    (ab : dist a b % 2 = 0) (ac : dist a c % 2 = 0) (bc : dist b c % 2 = 0)
    (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) :
    sum 15 (fun y => cap (dist y a) * cap (dist y b) * cap (dist y c)) =
      T3 (kind (dist a b)) (kind (dist a c)) (kind (dist b c)) := by
  have p : dist a b ≠ 0 := fun h => nab ((dist_zero _ _).mp h)
  have q : dist a c ≠ 0 := fun h => nac ((dist_zero _ _).mp h)
  have r : dist b c ≠ 0 := fun h => nbc ((dist_zero _ _).mp h)
  have := dist_le a b
  have := dist_le a c
  have := dist_le b c
  obtain ⟨u, v, w, t⟩ := tripleBounds a b c
  have h := checkTriple ⟨dist a b/2,by omega⟩ ⟨dist a c/2,by omega⟩ ⟨dist b c/2,by omega⟩
    (by simp only; omega) (by simp only; omega) (by simp only; omega)
    (by simp only; omega) (by simp only; omega) (by simp only; omega)
    (by simp only; omega)
  apply (tripleSum test a b c).trans
  simpa only [show 2*(dist a b/2) = dist a b by omega,
    show 2*(dist a c/2) = dist a c by omega,
    show 2*(dist b c/2) = dist b c by omega] using h

#print axioms capSum
#print axioms pairInter
#print axioms tripleInter
end Cube.Optimal
