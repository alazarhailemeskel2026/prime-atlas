import Sums
set_option autoImplicit false
namespace Cube
variable {n : Nat}
theorem dist_symm (x y : W n) : dist x y = dist y x := by
  induction x with
  | nil => cases y; rfl
  | cons a x ih => cases y; simp only [dist, ih, eq_comm (a:=a)]

@[simp] theorem dist_self (x : W n) : dist x x = 0 := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [dist,ih]

theorem dist_le (x y : W n) : dist x y ≤ n := by
  induction x with
  | nil => cases y; exact Nat.le_refl _
  | cons a x ih =>
    cases y with
    | cons b y =>
      have := ih y
      rw [dist]
      split <;> omega

theorem dist_zero (x y : W n) : dist x y = 0 ↔ x = y := by
  constructor
  · induction x with
    | nil => cases y; intro; rfl
    | cons a x ih =>
      cases y with
      | cons b y =>
        intro h
        rw [dist] at h
        have e : a=b := by
          split at h
          · assumption
          · omega
        have f := ih y (by omega)
        rw [e, f]
  · intro h
    rw [h, dist_self]

theorem dist_parity (x y : W n) : dist x y % 2 = (wt x + wt y) % 2 := by
  induction x with
  | nil => cases y; rfl
  | cons a x ih =>
    cases y with
    | cons b y =>
      have := ih y
      cases a <;> cases b <;> simp [dist,wt,Bool.toNat] <;> omega

theorem odd_sum : sum 15 (fun x => ind (wt x % 2 = 1)) = 16384 := by
  have go : ∀ k, sum (k+1) (fun x => ind (wt x % 2 = 1)) = (2:Int)^k := by
    intro k; rw [sum, ← sum_add]
    have aux : ∀ x : W k, ind (wt (.cons false x) % 2 = 1) + ind (wt (.cons true x) % 2 = 1) = 1 := by
      intro x; simp [wt,Bool.toNat,ind]; split <;> split <;> omega
    rw [sum_congr aux, sum_const, Int.mul_one]
  exact go 14
#print axioms dist_zero
end Cube
