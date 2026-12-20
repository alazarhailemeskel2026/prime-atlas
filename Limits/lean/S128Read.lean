import S17Sym
import S17Cancel
import S128GramExpand
import S128PriceDefs
set_option autoImplicit false
namespace Cube.S17.Adv

private theorem extract (s b g : Int) (a : Nat) :
    s * (b * K g a) = 101000 * (22-g) * (s * (b * (22-16*q a))) := by
  rw [K,Int.mul_left_comm b,Int.mul_left_comm s]

private theorem first (C : Code) (i : Ix) (A U : Nat → Int) (j : Ix) :
    ind (j≠i) * (A (edge C i j) - q (edge C i j) * K (delta C i) (edge C i j) -
      U (edge C i j) * row6 C i) =
    ind (j≠i) * (A (edge C i j) - U (edge C i j) * row6 C i) -
    101000 * (22 - delta C i) * (ind (j≠i) * (q (edge C i j) * (22-16*q (edge C i j)))) := by
  rw [Int.mul_sub, Int.mul_sub, extract, Int.mul_sub (ind (j≠i))]
  omega

private theorem second (C : Code) (i j k : Ix) (W : Nat → Nat → Int) (J : Int) :
    onPair i j k * (W (edge C i j) (edge C i k) +
       (q (edge C i j) + q (edge C i k)) * K (delta C i) (edge C j k) + J * q (edge C j k)) =
    onPair i j k * W (edge C i j) (edge C i k) +
    101000 * (22 - delta C i) *
      (onPair i j k * ((q (edge C i j) + q (edge C i k)) * (22-16*q (edge C j k)))) +
      J * (onPair i j k * q (edge C j k)) := by
  rw [Int.mul_add, Int.mul_add, extract, Int.mul_left_comm _ J]

private theorem combine (a b x y g p J w E : Int) (h : 32 * p = 2 * x + y)
    (bound : 2 * (E - g) ≤ w) (hj : 0 ≤ J) :
    (17 * (2 * (a - 101000 * (22 - g) * x) + b + 2*J*(E-g)) - 3232000 * shiftCost g) +
      3232000 * (shiftCost g + 17 * ((22-g) * p)) ≤
    17 * (2 * a + (b + 101000 * (22 - g) * y + J * w)) := by
  have t := congrArg (fun u => (22-g) * u) h
  change (22-g) * (32*p) = (22-g) * (2*x+y) at t
  rw [Int.mul_left_comm _ 32, Int.mul_add (22-g), Int.mul_left_comm _ 2] at t
  have hw := Int.mul_le_mul_of_nonneg_left bound hj
  rw [Int.mul_left_comm J 2] at hw
  rw [Int.mul_assoc 101000, Int.mul_assoc 101000, Int.mul_assoc 2 J]
  omega

/-- Read a lower bound on the charged price from the profile. The energy
    inequality enters once, after the Gram terms have been extracted. -/
theorem readPrice (C : Code) (he : EvenCode C) (hd : Distinct C) (i : Ix)
    (A U : Nat → Int) (W : Nat → Nat → Int) (J : Int)
    (hw : ∀ a b, valid a → valid b → W a b = W b a) (hj : 0 ≤ J)
    (bound : 2 * (rowEnergy C i - delta C i) ≤
      s17 (fun j => s17 (fun k => onPair i j k * q (edge C j k)))) :
    scoreRow (delta C i) A U W J (count C i 2) (count C i 4) (count C i 6)
      (count C i 8) (count C i 10) + 3232000 * gramTerm C i ≤ 17 * price C i A U W J := by
  have hv := validEdge C he hd i
  rw [scoreRow, ← sumOne C i hv, ← sumTwo C i hv W hw, price]
  rw [show R6 (count C i 2) (count C i 4) (count C i 6) (count C i 8) (count C i 10) =
      row6 C i from rfl]
  simp only [first,second,s17_sub,s17_add,mul_s17 (101000 * (22-delta C i)),mul_s17 J]
  exact combine _ _ _ _ _ _ _ _ _ (gramExpand C i) bound hj

end Cube.S17.Adv
#print axioms Cube.S17.Adv.readPrice
