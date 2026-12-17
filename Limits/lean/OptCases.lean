import OptDefs
set_option autoImplicit false
namespace Cube.Optimal
def valid (a : Nat) : Prop := a=2 ∨ a=4 ∨ a=6 ∨ a=8 ∨ a=10
instance (a : Nat) : Decidable (valid a) := by unfold valid; infer_instance
def eligible (a b c : Nat) : Prop := a ≤ b+c ∧ b ≤ a+c ∧ c ≤ a+b
instance (a b c : Nat) : Decidable (eligible a b c) := by unfold eligible; infer_instance
def onPair (i j k : W 4) : Int := ind (j≠i ∧ k≠i ∧ k≠j)
def evalOne (f : Nat → Int) (a b c d e : Int) : Int :=
  a * f 2 + b * f 4 + c * f 6 + d * f 8 + e * f 10
def evalTwo (w : Nat → Nat → Int) (a b c d e : Int) : Int :=
  a * (a - 1) * w 2 2 +
  2 * a * b * w 2 4 +
  2 * a * c * w 2 6 +
  2 * a * d * w 2 8 +
  2 * a * e * w 2 10 +
  b * (b - 1) * w 4 4 +
  2 * b * c * w 4 6 +
  2 * b * d * w 4 8 +
  2 * b * e * w 4 10 +
  c * (c - 1) * w 6 6 +
  2 * c * d * w 6 8 +
  2 * c * e * w 6 10 +
  d * (d - 1) * w 8 8 +
  2 * d * e * w 8 10 +
  e * (e - 1) * w 10 10
end Cube.Optimal
