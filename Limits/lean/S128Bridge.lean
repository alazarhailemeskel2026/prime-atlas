import S17Charge
import S17Count
import S128Price
import S128Read
import S128Radial
import S128Eight
import S128EnergyRead
set_option autoImplicit false
namespace Cube.S17.Adv

/-!
# The proof from the finite checks

All coefficients may depend on the row parameter except the cyclic
correction L. The only finite checks used below are chord inequalities,
triple inequalities, symmetry, sign tests, cyclic cancellation and a lower bound for
each admitted distance distribution. None depend on the code itself.
-/

theorem bridge
    (A B U : Int → Nat → Int) (W : Int → Nat → Nat → Int)
    (J : Int → Int) (L : Nat → Nat → Nat → Int)
    (chords : ∀ {z : Int}, -8 ≤ z → z ≤ 19 → chordOK z (A z) (B z))
    (weights : ∀ {z : Int}, -8 ≤ z → z ≤ 19 → weightOK z (B z) (U z) (W z) (J z) L)
    (symmetry : ∀ {z : Int}, -8 ≤ z → z ≤ 19 →
      ∀ a b, valid a → valid b → W z a b = W z b a)
    (nonneg : ∀ {z : Int}, -8 ≤ z → z ≤ 19 → 0 ≤ J z ∧ ∀ a, valid a → 0 ≤ U z a)
    (zero : ∀ a b c, valid a → valid b → valid c → eligible a b c →
      L a b c + L c a b + L b c a = 0)
    (rowCheck : ∀ a b c d e z : Int, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e →
      a+b+c+d+e = 16 → z = 3*a + 2*b + c - e → admitted a b c d e →
      -8 ≤ z ∧ z ≤ 19 ∧ 2 * 17500 * 15488000 < scoreRow z (A z) (U z) (W z) (J z) a b c d e)
    (C : Code) (he : EvenCode C) (hd : Distinct C) : 128 ≤ holes C := by
  by_cases hh : holes C ≤ 127
  · have data (i : Ix) := radial C he hd hh i (shell8 C he hd hh i)
    have checked (i : Ix) :=
      rowCheck _ _ _ _ _ _ (countNonneg C i 2) (countNonneg C i 4)
        (countNonneg C i 6) (countNonneg C i 8) (countNonneg C i 10)
        (counts C he hd i).1 (counts C he hd i).2 (data i).1
    have hg := gram C he hd (fun i => by have := (checked i).2.1; omega)
    have hc : s17 (correction C L) = 0 := cancel C he hd L zero
    have row (i : Ix) :
        12252240 * (2 * 17500 * 15488000 + 1 + 3232000 * gramTerm C i) ≤
        17 * (30976000 * s17 (charge C i) + 12252240 * correction C L i) := by
      obtain ⟨lo,hi,score⟩ := checked i
      have upper := priceBound C he hd hh i _ _ _ _ _ _ (chords lo hi) (weights lo hi)
        (nonneg lo hi).2
      have identity := readPrice C he hd i (A (delta C i)) (U (delta C i)) _ _
        (symmetry lo hi) (nonneg lo hi).1 (energyRead C he hd i (data i).2)
      omega
    have all := s17_le row
    rw [mul_s17, s17_add, s17_const, mul_s17 3232000, mul_s17 17, s17_add,
        mul_s17 30976000, mul_s17 12252240, hc] at all
    have total : s17 (fun i => s17 (charge C i)) =
        2 * 12252240 * (8623 + holes C) := totalCharge C he hd
    rw [total] at all
    omega
  · omega

end Cube.S17.Adv
#print axioms Cube.S17.Adv.bridge
