import S17Sym
import S17Cancel
import S17GramExpand
set_option autoImplicit false
namespace Cube.S17

private theorem extract (s b g : Int) (a : Nat) :
    s * (b * K g a) = 3060 * (20-g) * (s * (b * (5-4*q a))) := by
  rw [K,Int.mul_left_comm b,Int.mul_left_comm s]

private theorem first (C : Code) (i : Ix) (A : Nat → Int) (j : Ix) :
    ind (j≠i) * (A (edge C i j) - q (edge C i j) * K (delta C i) (edge C i j)) =
    ind (j≠i) * A (edge C i j) -
    3060 * (20 - delta C i) * (ind (j≠i) * (q (edge C i j) * (5-4*q (edge C i j)))) := by
  rw [Int.mul_sub, extract]

private theorem second (C : Code) (i j k : Ix) (F : Nat → Nat → Int) :
    onPair i j k * (F (edge C i j) (edge C i k) +
       (q (edge C i j) + q (edge C i k)) * K (delta C i) (edge C j k)) =
    onPair i j k * F (edge C i j) (edge C i k) +
    3060 * (20 - delta C i) *
      (onPair i j k * ((q (edge C i j) + q (edge C i k)) * (5-4*q (edge C j k)))) := by
  rw [Int.mul_add, extract]

private theorem combine (a b x y g p : Int) (h : 8 * p = 2 * x + y) :
    17 * (2 * a + (b + 3060 * (20 - g) * y)) =
    (17 * (2 * (a - 3060 * (20 - g) * x) + b) - 24480 * shiftCost g) +
      24480 * (shiftCost g + 17 * ((20-g) * p)) := by
  have t := congrArg (fun u => (20-g) * u) h
  change (20-g) * (8*p) = (20-g) * (2*x+y) at t
  rw [Int.mul_left_comm _ 8, Int.mul_add (20-g), Int.mul_left_comm _ 2] at t
  rw [Int.mul_assoc 3060, Int.mul_assoc 3060]
  omega

/-- The evaluated certificate score for one center differs from the real
    price by exactly the Gram correction. -/
theorem readPrice (C : Code) (he : EvenCode C) (hd : Distinct C) (i : Ix)
    (A : Nat → Int) (W : Nat → Nat → Int)
    (hw : ∀ a b, valid a → valid b → W a b = W b a) :
    17 * price C i A W =
      scoreRow (delta C i) A W (count C i 2) (count C i 4) (count C i 6)
        (count C i 8) (count C i 10) + 24480 * gramTerm C i := by
  have hv := validEdge C he hd i
  rw [scoreRow, ← sumOne C i hv, ← sumTwo C i hv W hw,price]
  simp only [first,second,s17_sub,s17_add,mul_s17 (3060 * (20-delta C i))]
  exact combine _ _ _ _ _ _ (gramExpand C i)

end Cube.S17
#print axioms Cube.S17.readPrice
