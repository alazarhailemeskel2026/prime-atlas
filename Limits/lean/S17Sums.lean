import Sums

set_option autoImplicit false
namespace Cube.S17

abbrev Ix := Option (W 4)
def s17 (f : Ix → Int) := f none + sum 4 (fun i => f (some i))

theorem s17_congr {f g : Ix → Int} (h : ∀ x, f x = g x) : s17 f = s17 g :=
  congrArg _ (funext h)

theorem s17_le {f g : Ix → Int} (h : ∀ x, f x ≤ g x) : s17 f ≤ s17 g :=
  Int.add_le_add (h none) (sum_le (fun x => h (some x)))

theorem s17_nonneg {f : Ix → Int} (h : ∀ x, 0 ≤ f x) : 0 ≤ s17 f :=
  Int.add_nonneg (h none) (sum_nonneg (fun x => h (some x)))

theorem s17_add (f g : Ix → Int) :
    s17 (fun x => f x + g x) = s17 f + s17 g := by
  simp only [s17]
  rw [sum_add]
  omega

theorem s17_sub (f g : Ix → Int) :
    s17 (fun x => f x - g x) = s17 f - s17 g := by
  simp only [s17]
  rw [sum_sub]
  omega

theorem s17_mul (f : Ix → Int) (a : Int) :
    s17 (fun x => f x * a) = s17 f * a := by
  simp only [s17]
  rw [sum_mul, Int.add_mul]

theorem mul_s17 (a : Int) (f : Ix → Int) :
    s17 (fun x => a * f x) = a * s17 f := by
  simp only [s17]
  rw [mul_sum, Int.mul_add]

theorem s17_const (a : Int) : s17 (fun _ => a) = 17 * a := by
  simp only [s17]
  rw [sum_const]
  omega

theorem s17_sum_comm {n : Nat} (f : Ix → W n → Int) :
    s17 (fun i => sum n (fun j => f i j)) = sum n (fun j => s17 (fun i => f i j)) := by
  simp only [s17]
  rw [sum_add, sum_comm (fun i => f (some i))]
  
theorem sum_s17_comm {n : Nat} (f : W n → Ix → Int) :
    sum n (fun i => s17 (fun j => f i j)) = s17 (fun j => sum n (fun i => f i j)) :=
  (s17_sum_comm (fun i j => f j i)).symm

theorem s17_comm (f : Ix → Ix → Int) :
    s17 (fun i => s17 (fun j => f i j)) = s17 (fun j => s17 (fun i => f i j)) := by
  simp only [s17]
  rw [sum_add, sum_add, sum_comm (fun i j => f (some i) (some j))]
  omega

theorem s17_delta (v : Ix) : s17 (fun x => ind (x=v)) = 1 := by
  simp only [s17]
  cases v with
  | none =>
    have h (x : W 4) : ind (some x = none) = 0 := by simp [ind]
    rw [sum_congr h, sum_const]; rfl
  | some v =>
    have h (x : W 4) : ind (some x = some v) = ind (x = v) := by simp [ind]
    rw [sum_congr h, sum_delta]; rfl

theorem s17_delta' (v : Ix) : s17 (fun x => ind (v=x)) = 1 := by
  simp only [show ∀ x, ind (v=x) = ind (x=v) from fun x => by simp [ind, eq_comm]]
  exact s17_delta v

theorem term_le_s17 {f : Ix → Int} (h : ∀ x, 0 ≤ f x) (v : Ix) : f v ≤ s17 f := by
  calc
    _ = s17 (fun x => ind (x = v) * f v) := by rw [s17_mul, s17_delta, Int.one_mul]
    _ ≤ s17 f := s17_le (fun x => by by_cases hx : x = v <;> simp [ind,hx,h])

end Cube.S17
#print axioms Cube.S17.s17_sum_comm
#print axioms Cube.S17.s17_comm
#print axioms Cube.S17.s17_delta
#print axioms Cube.S17.term_le_s17
