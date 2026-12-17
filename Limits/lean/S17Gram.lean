import S17Defs
import Average
set_option autoImplicit false
namespace Cube.S17

private theorem square (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have k : 0 ≤ -x := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg k k

private def sg (b : Bool) (x : Int) := if b then x else -x

private theorem splitCoord {n : Nat} (x y : W (n+1)) (u v : Int) :
    u * (((n+1 : Nat) : Int) - 2 * (dist x y : Int)) * v =
    sg (lead x) u * sg (lead y) v +
    u * ((n : Int) - 2 * (dist (tail x) (tail y) : Int)) * v := by
  cases x with
  | cons a x =>
    cases y with
    | cons b y =>
      cases a <;> cases b <;> simp [sg,lead,tail,dist] <;>
        simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_assoc,
          Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.mul_one,Int.two_mul] <;> omega

/-- The sign representation of the binary cube has Gram matrix
    n - 2 * distance. Its quadratic form is a sum of squares, one
    per coordinate. The weights need not be positive here. -/
theorem signsPSD {n : Nat} (f : Ix → W n) (z : Ix → Int) :
    0 ≤ s17 (fun i => s17 (fun j =>
      z i * ((n : Int) - 2 * (dist (f i) (f j) : Int)) * z j)) := by
  induction n with
  | zero =>
    have h (x y : W 0) : dist x y = 0 := by cases x; cases y; rfl
    simp only [h,Int.ofNat_zero,Int.mul_zero,Int.sub_zero,Int.zero_mul,s17_const,Int.le_refl]
  | succ n ih =>
    simp only [splitCoord, s17_add]
    refine Int.add_nonneg ?_ (ih (fun i => tail (f i)))
    simp only [mul_s17, s17_mul]
    exact square _


private theorem row (z : Ix → Int) (f : Ix → Ix → Int) (i : Ix) :
    s17 (fun j => z i * (16 * ind (j=i) - 1 + 4 * f i j) * z j) =
    16 * (z i * z i) - z i * s17 z +
    4 * (z i * s17 (fun j => f i j * z j)) := by
  have entry (j : Ix) : z i * (16 * ind (j=i) - 1 + 4 * f i j) * z j =
      ind (j=i) * (16 * (z i*z i)) - z i * z j + 4 * (z i * (f i j * z j)) := by
    rw [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one,
        Int.mul_assoc (z i) (4 * f i j), Int.mul_assoc 4, Int.mul_left_comm (z i) 4]
    by_cases h : j=i
    · subst j
      simp only [ind, if_true, Int.one_mul,Int.mul_one]
      rw [Int.mul_assoc, Int.mul_left_comm _ 16]
    · simp only [ind, if_neg h, Int.mul_zero, Int.zero_mul]
  simp only [entry, s17_add, s17_sub, s17_mul, s17_delta, Int.one_mul, mul_s17]

private theorem coefficient (C : Code) (he : EvenCode C) (hd : Distinct C) (i j : Ix) :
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
    (bound : ∀ i, delta C i ≤ 20) : 0 ≤ s17 (gramTerm C) :=
by
  let z : Ix → Int := fun i => 20 - delta C i
  let f : Ix → Ix → Int := fun i j => q (edge C i j)
  have hz (i : Ix) : 0 ≤ z i := by have := bound i; unfold z; omega
  have a : 0 ≤ s17 (fun i => s17 (fun j =>
                z i * (16 * ind (j=i) - 1 + 4 * f i j) * z j)) := by
    refine Int.le_trans (signsPSD C z) (s17_le (fun i => s17_le (fun j => ?_)))
    exact Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_left (coefficient C he hd i j) (hz i)) (hz j)
  rw [s17_congr (row z f), s17_add, s17_sub, mul_s17, s17_mul,
      mul_s17 4] at a
  -- Add the nonnegative uniform-mode correction, then multiply by 17/4.
  have sq := square (s17 z - 300)
  simp only [Int.sub_mul, Int.mul_sub] at sq
  change 0 ≤ s17 (fun i => 68 * z i * z i - 2550 * z i + 22500 +
    17 * (z i * s17 (fun j => f i j * z j)))
  simp only [Int.mul_assoc 68, s17_add, s17_sub, s17_const, mul_s17 68, mul_s17 2550, mul_s17 17]
  omega

end Cube.S17
#print axioms Cube.S17.gram
