import Cube
set_option autoImplicit false
namespace Cube
variable {n m : Nat}
theorem sum_congr {f g : W n → Int} (h : ∀ x, f x = g x) : sum n f = sum n g := congrArg _ (funext h)

theorem sum_le {f g : W n → Int} (h : ∀ x, f x ≤ g x) : sum n f ≤ sum n g := by
  induction n with
  | zero => exact h .nil
  | succ n ih =>
    rw [sum, sum]
    exact Int.add_le_add (ih (fun x => h (.cons false x))) (ih (fun x => h (.cons true x)))

theorem sum_nonneg {f : W n → Int} (h : ∀ x, 0 ≤ f x) : 0 ≤ sum n f := by
  induction n with
  | zero => exact h .nil
  | succ n ih =>
    rw [sum]; exact Int.add_nonneg (ih (fun x => h (.cons false x))) (ih (fun x => h (.cons true x)))

theorem sum_add (f g : W n → Int) :
   sum n (fun x => f x + g x) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, ih, ih, sum, sum]; omega

theorem sum_sub (f g : W n → Int) :
   sum n (fun x => f x - g x) = sum n f - sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, ih, ih, sum, sum]; omega

theorem sum_mul (f : W n → Int) (a : Int) :
   sum n (fun x => f x * a) = sum n f * a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, ih, ih, sum, Int.add_mul]

theorem mul_sum (a : Int) (f : W n → Int) :
   sum n (fun x => a * f x) = a * sum n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, ih, ih, sum, Int.mul_add]

theorem sum_const (n : Nat) (a : Int) : sum n (fun _ => a) = (2:Int)^n * a := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
      rw [sum, ih, Int.pow_succ, Int.mul_assoc, Int.two_mul, Int.mul_add]

theorem sum_comm (f : W n → W m → Int) :
   sum n (fun i => sum m (fun j => f i j)) = sum m (fun j => sum n (fun i => f i j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, ih, ih, ← sum_add]
    rfl

theorem sum_delta (v : W n) : sum n (fun x => ind (x=v)) = 1 := by
  induction v with
  | nil => rfl
  | cons a x ih =>
    cases a <;> simp only [sum, W.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      true_and, false_and] <;> rw [ih, sum_const] <;> simp [ind]

theorem sum_delta' (v : W n) : sum n (fun x => ind (v=x)) = 1 := by
  simp only [show ∀ x, ind (v=x) = ind (x=v) from fun x => by simp [ind, eq_comm]]
  exact sum_delta v

theorem term_le_sum {f : W n → Int} (h : ∀ x, 0 ≤ f x) (v : W n) : f v ≤ sum n f := by
  calc
    _ = sum n (fun x => ind (x = v) * f v) := by rw [sum_mul, sum_delta, Int.one_mul]
    _ ≤ sum n f := sum_le (fun x => by by_cases hx : x = v <;> simp [ind,hx,h])

theorem ind_nonneg {p : Prop} [Decidable p] : 0 ≤ ind p := by unfold ind; split <;> decide
theorem ind_le_one {p : Prop} [Decidable p] : ind p ≤ 1 := by unfold ind; split <;> decide
end Cube
