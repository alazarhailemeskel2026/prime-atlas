import OptFast
set_option autoImplicit false
set_option Elab.async false
namespace Cube.Optimal

/- Natural-number evaluation is cheaper for the kernel. We add the same
   offset to all five linear and fifteen quadratic coefficients. The
   combined offset is always 10^9 times the square of the row length. -/

def describes (v : Form) (f : Nat → Int) (w : Nat → Nat → Int) : Prop :=
  (v.f0 : Int) = 2 * f 2 + 1000000000 ∧
  (v.f1 : Int) = 2 * f 4 + 1000000000 ∧
  (v.f2 : Int) = 2 * f 6 + 1000000000 ∧
  (v.f3 : Int) = 2 * f 8 + 1000000000 ∧
  (v.f4 : Int) = 2 * f 10 + 1000000000 ∧
  (v.f5 : Int) = w 2 2 + 1000000000 ∧
  (v.f6 : Int) = w 2 4 + 1000000000 ∧
  (v.f7 : Int) = w 2 6 + 1000000000 ∧
  (v.f8 : Int) = w 2 8 + 1000000000 ∧
  (v.f9 : Int) = w 2 10 + 1000000000 ∧
  (v.f10 : Int) = w 4 4 + 1000000000 ∧
  (v.f11 : Int) = w 4 6 + 1000000000 ∧
  (v.f12 : Int) = w 4 8 + 1000000000 ∧
  (v.f13 : Int) = w 4 10 + 1000000000 ∧
  (v.f14 : Int) = w 6 6 + 1000000000 ∧
  (v.f15 : Int) = w 6 8 + 1000000000 ∧
  (v.f16 : Int) = w 6 10 + 1000000000 ∧
  (v.f17 : Int) = w 8 8 + 1000000000 ∧
  (v.f18 : Int) = w 8 10 + 1000000000 ∧
  (v.f19 : Int) = w 10 10 + 1000000000

instance (v : Form) (f : Nat → Int) (w : Nat → Nat → Int) : Decidable (describes v f w) := by
  unfold describes
  infer_instance

private theorem diagCast (a : Nat) :
    ((a:Int) * ((a-1 : Nat) : Int)) = (a:Int)*((a:Int)-1) := by
  cases a with
  | zero => decide
  | succ a =>
    rw [Int.natCast_sub (by omega)]
    rfl

private theorem linear (f : Nat → Int) (a b c d e : Int) :
    evalOne (fun r => 2 * f r + 1000000000) a b c d e =
      2 * evalOne f a b c d e + 1000000000 * (a+b+c+d+e) := by
  simp only [evalOne,Int.mul_add]
  ac_rfl

private theorem quadratic (w : Nat → Nat → Int) (a b c d e : Int) :
    evalTwo (fun r s => w r s + 1000000000) a b c d e =
      evalTwo w a b c d e + 1000000000 * evalTwo (fun _ _ => 1) a b c d e := by
  simp only [evalTwo,Int.mul_add,Int.mul_one]
  ac_rfl

private theorem square (a b c d e : Int) :
    a+b+c+d+e + evalTwo (fun _ _ => 1) a b c d e = (a+b+c+d+e) * (a+b+c+d+e) := by
  simp only [evalTwo,Int.mul_one,Int.mul_add,Int.mul_sub,← Int.mul_assoc, Int.mul_comm]
  omega

theorem poly_eq (v : Form) (f : Nat → Int) (w : Nat → Nat → Int)
    (h : describes v f w) (a b c d e : Nat) :
    (poly v a b c d e : Int) =
       2 * evalOne f a b c d e + evalTwo w a b c d e +
       1000000000 * ((a:Int)+b+c+d+e) * ((a:Int)+b+c+d+e) := by
  rw [Int.mul_assoc 1000000000, ← square, Int.mul_add 1000000000]
  have first := linear f a b c d e
  have last := quadratic w a b c d e
  have rearrange (x y z t : Int) : x + y + (z+t) = x+z+(y+t) := by omega
  rw [rearrange, ← first, ← last]
  cases v
  simp only [describes] at h
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19⟩ := h
  simp only [poly,Int.natCast_add,Int.natCast_mul,diagCast,
    show ((2:Nat):Int) = 2 from rfl, e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,evalOne,evalTwo]
  simp only [← Int.add_assoc]

theorem allN_ok (n : Nat) (f : Nat → Bool) (h : allN n f = true) (i : Nat) (hi : i ≤ n) :
    f i = true := by
  induction n with
  | zero => have e : i = 0 := by omega
            rw [e]
            exact h
  | succ n ih =>
    change (f (n+1) && allN n f) = true at h
    rw [Bool.and_eq_true] at h
    by_cases eq : i=n+1
    · rw [eq]
      exact h.1
    · exact ih h.2 (by omega)

#print axioms poly_eq
end Cube.Optimal
