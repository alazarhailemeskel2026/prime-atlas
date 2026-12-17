import Average
set_option autoImplicit false
namespace Cube.Optimal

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
theorem signsPSD {n : Nat} (f : W 4 → W n) (z : W 4 → Int) :
    0 ≤ sum 4 (fun i => sum 4 (fun j =>
      z i * ((n : Int) - 2 * (dist (f i) (f j) : Int)) * z j)) := by
  induction n with
  | zero =>
    have h (x y : W 0) : dist x y = 0 := by cases x; cases y; rfl
    simp only [h,Int.ofNat_zero,Int.mul_zero,Int.sub_zero,Int.zero_mul,sum_const,Int.le_refl]
  | succ n ih =>
    simp only [splitCoord, sum_add]
    refine Int.add_nonneg ?_ (ih (fun i => tail (f i)))
    simp only [mul_sum, sum_mul]
    exact square _


private theorem variance (d : W 4 → Int) :
    16 * sum 4 (fun i => (20-d i) * (20-d i)) -
    sum 4 (fun i => 20-d i) * sum 4 (fun i => 20-d i) ≤
    16 * sum 4 (fun i => d i * d i) := by
  have sq (x : Int) : (20 - x) * (20 - x) = 400 - 40 * x + x*x := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub x, Int.mul_comm x 20]
    omega
  simp only [sq, sum_add, sum_sub, sum_const, mul_sum]
  have t (x : Int) : (320 - x) * (320 - x) = 102400 - 640 * x + x*x := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub x, Int.mul_comm x 320]
    omega
  rw [show (2:Int)^4 * 20 = 320 from rfl, t]
  have h := square (sum 4 d)
  omega


private theorem row (z : W 4 → Int) (f : W 4 → W 4 → Int) (i : W 4) :
    sum 4 (fun j => z i * (16 * ind (j=i) - 1 + 4 * f i j) * z j) =
    16 * (z i * z i) - z i * sum 4 z +
    4 * (z i * sum 4 (fun j => f i j * z j)) := by
  have entry (j : W 4) : z i * (16 * ind (j=i) - 1 + 4 * f i j) * z j =
      ind (j=i) * (16 * (z i*z i)) - z i * z j + 4 * (z i * (f i j * z j)) := by
    rw [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one,
        Int.mul_assoc (z i) (4 * f i j), Int.mul_assoc 4, Int.mul_left_comm (z i) 4]
    by_cases h : j=i
    · subst j
      simp only [ind, if_true, Int.one_mul,Int.mul_one]
      rw [Int.mul_assoc, Int.mul_left_comm _ 16]
    · simp only [ind, if_neg h, Int.mul_zero, Int.zero_mul]
  simp only [entry, sum_add, sum_sub, sum_mul, sum_delta, Int.one_mul, mul_sum]

/-- Clipping off-diagonal distances preserves the lower bound on the
    Gram quadratic form whenever all testing weights are nonnegative.
    The uniform-mode correction is at most 16 times the squared norm
    of d. -/
theorem weightedGram (C : Code) (f : W 4 → W 4 → Int) (d : W 4 → Int)
    (h : ∀ i j, 15 - 2 * (dist (C i) (C j) : Int) ≤ 16 * ind (j=i) - 1 + 4 * f i j)
    (bound : ∀ i, d i ≤ 20) :
    0 ≤ sum 4 (fun i => 4 * d i * d i +
       (20 - d i) * sum 4 (fun j => f i j * (20 - d j))) := by
  let z := fun i => 20 - d i
  have hz (i : W 4) : 0 ≤ z i := by have := bound i; unfold z; omega
  have a : 0 ≤ sum 4 (fun i => sum 4 (fun j =>
                z i * (16 * ind (j=i) - 1 + 4 * f i j) * z j)) := by
    refine Int.le_trans (signsPSD C z) (sum_le (fun i => sum_le (fun j => ?_)))
    exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left (h i j) (hz i)) (hz j)
  rw [sum_congr (row z f), sum_add, sum_sub, mul_sum, sum_mul,
      mul_sum 4] at a
  have v := variance d
  have e (i : W 4) : 4 * d i * d i = 4 * (d i * d i) := Int.mul_assoc _ _ _
  simp only [sum_add, e, mul_sum 4]
  unfold z at a
  omega

#print axioms weightedGram
#print axioms signsPSD
#print axioms variance
end Cube.Optimal
