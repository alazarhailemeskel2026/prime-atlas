import S128F
set_option autoImplicit false

/-!
# Common hits on shells six and eight

A target on the shell of radius r about x is counted if the even
radius-four balls about y and z both contain it. The three-distance
recurrence counts all such targets, including at the true distances
twelve and fourteen before clipping.
-/
namespace Cube.S17.Adv

private def shellTest (r i j k : Nat) : Int := ind (i = r) * cap j * cap k

private theorem checkEight : ∀ w : Fin 9, w.val % 2 = 0 → 0 < w.val →
    36 ≤ triple (shellTest 8) 15 8 8 w.val := by decide +kernel

/-- Each adjacent pair of eighth-shell centers has at least 36 common hits. -/
theorem common8 (x y z : W 15) (hxy : dist x y = 8) (hxz : dist x z = 8)
    (hyz : dist y z % 2 = 0) (hb : dist y z ≤ 8) (ne : y ≠ z) :
    36 ≤ sum 15 (fun t => ind (dist t x = 8) * cap (dist t y) * cap (dist t z)) := by
  have nz : dist y z ≠ 0 := fun h => ne ((dist_zero _ _).mp h)
  change 36 ≤ sum 15 (fun t => shellTest 8 (dist t x) (dist t y) (dist t z))
  rw [Cube.tripleSum, hxy, hxz]
  exact checkEight ⟨_, Nat.lt_succ_of_le hb⟩ hyz (Nat.pos_of_ne_zero nz)

#print axioms common8

set_option maxHeartbeats 4000000 in
private theorem checkSix : ∀ u v w : Fin 8, 0 < u.val → 0 < v.val → 0 < w.val →
    u.val ≤ v.val + w.val → v.val ≤ u.val + w.val → w.val ≤ u.val + v.val →
    u.val + v.val + w.val ≤ 15 →
    F (kind (2*u.val)) (kind (2*v.val)) (kind (2*w.val)) ≤
      triple (shellTest 6) 15 (2*u.val) (2*v.val) (2*w.val) := by decide +kernel

/-- The clipped table gives a lower bound for every feasible actual distance triple. -/
theorem common6 (x y z : W 15) (hxy : dist x y % 2 = 0) (hxz : dist x z % 2 = 0)
    (hyz : dist y z % 2 = 0) (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z) :
    F (kind (dist x y)) (kind (dist x z)) (kind (dist y z)) ≤
      sum 15 (fun t => ind (dist t x = 6) * cap (dist t y) * cap (dist t z)) := by
  have p : dist x y ≠ 0 := fun h => nxy ((dist_zero _ _).mp h)
  have q : dist x z ≠ 0 := fun h => nxz ((dist_zero _ _).mp h)
  have r : dist y z ≠ 0 := fun h => nyz ((dist_zero _ _).mp h)
  have := dist_le x y
  have := dist_le x z
  have := dist_le y z
  obtain ⟨u, v, w, t⟩ := tripleBounds x y z
  have h := checkSix ⟨dist x y/2, by omega⟩ ⟨dist x z/2, by omega⟩ ⟨dist y z/2, by omega⟩
    (by simp only; omega) (by simp only; omega) (by simp only; omega)
    (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega)
  change _ ≤ sum 15 (fun t => shellTest 6 (dist t x) (dist t y) (dist t z))
  rw [Cube.tripleSum]
  simpa only [show 2*(dist x y/2) = dist x y by omega,
    show 2*(dist x z/2) = dist x z by omega,
    show 2*(dist y z/2) = dist y z by omega] using h

#print axioms common6
end Cube.S17.Adv
