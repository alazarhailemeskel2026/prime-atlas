import OptWeights
import OptSym
import OptCancel
import OptGramExpand
set_option autoImplicit false
namespace Cube.Optimal

private theorem extract (s b g : Int) (a : Nat) :
    s * (b * K g a) = 26000 * (20-g) * (s * (b * (4-3*q a))) := by
  rw [K,Int.mul_left_comm b,Int.mul_left_comm s]

private theorem first (C : Code) (i : W 4) (A : Nat → Int) (j : W 4) :
    ind (j≠i) * (A (edge C i j) - q (edge C i j) * K (delta C i) (edge C i j)) =
    ind (j≠i) * A (edge C i j) -
    26000 * (20 - delta C i) * (ind (j≠i) * (q (edge C i j) * (4-3*q (edge C i j)))) := by
  rw [Int.mul_sub, extract]

private theorem second (C : Code) (i j k : W 4) (F : Nat → Nat → Int) :
    onPair i j k * (F (edge C i j) (edge C i k) +
       (q (edge C i j) + q (edge C i k)) * K (delta C i) (edge C j k)) =
    onPair i j k * F (edge C i j) (edge C i k) +
    26000 * (20 - delta C i) *
      (onPair i j k * ((q (edge C i j) + q (edge C i k)) * (4-3*q (edge C j k)))) := by
  rw [Int.mul_add, extract]

private theorem combine (a b x y g p : Int)
    (h : 6 * p = 24 * g * g + (20 - g) * (2 * x + y)) :
    2 * a + (b + 26000 * (20 - g) * y) =
    2 * (a - 26000 * (20 - g) * x) + b - 624000 * g * g + 156000 * p := by
  rw [Int.mul_add (20-g), Int.mul_left_comm _ 2, Int.mul_assoc 24] at h
  rw [Int.mul_assoc 26000, Int.mul_assoc 26000, Int.mul_assoc 624000]
  omega

/-- The evaluated certificate score for one center differs from the real
    price by exactly the Gram correction. -/
theorem readPrice (C : Code) (he : EvenCode C) (hd : Distinct C) (i : W 4)
    (A : Nat → Int) (W : Nat → Nat → Int)
    (hw : ∀ a b, valid a → valid b → W a b = W b a) :
    price C i A W =
      scoreRow (delta C i) A W (count C i 2) (count C i 4) (count C i 6)
        (count C i 8) (count C i 10) + 156000 * gramTerm C i := by
  have hv := validEdge C he hd i
  rw [scoreRow, ← sumOne C i hv, ← sumTwo C i hv W hw,price]
  simp only [first,second,sum_sub,sum_add,mul_sum (26000 * (20-delta C i))]
  exact combine _ _ _ _ _ _ (gramExpand C i)

end Cube.Optimal
#print axioms Cube.Optimal.readPrice
