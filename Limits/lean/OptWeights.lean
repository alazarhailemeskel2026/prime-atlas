import OptPay
import OptCases
set_option autoImplicit false
namespace Cube.Optimal

def K (g : Int) (c : Nat) : Int := 26000 * (20-g) * (4-3*q c)
def scoreRow (g : Int) (A : Nat → Int) (W : Nat → Nat → Int) (a b c d e : Int) : Int :=
  2 * evalOne (fun r => A r - q r * K g r) a b c d e + evalTwo W a b c d e - 624000 * g * g

def correction (C : Code) (L : Nat → Nat → Nat → Int) (i : W 4) : Int :=
  sum 4 (fun j => sum 4 (fun k => onPair i j k * L (edge C i j) (edge C i k) (edge C j k)))

def price (C : Code) (i : W 4) (A : Nat → Int) (W : Nat → Nat → Int) : Int :=
  2 * sum 4 (fun j => ind (j≠i) * A (edge C i j)) +
  sum 4 (fun j => sum 4 (fun k => onPair i j k *
    (W (edge C i j) (edge C i k) +
      (q (edge C i j) + q (edge C i k)) * K (delta C i) (edge C j k))))

def chordOK (_g : Int) (A B : Nat → Int) : Prop :=
  ∀ a, valid a → ∀ t : Int, 2 ≤ t → t ≤ 16 →
    A a * t ≤ P a * (2 * 600000 + t * (t - 2) * B a)

def weightOK (g : Int) (B : Nat → Int) (W : Nat → Nat → Int) (L : Nat → Nat → Nat → Int) : Prop :=
  ∀ a b c, valid a → valid b → valid c → eligible a b c →
    W a b + (q a + q b) * K g c ≤ L a b c - (B a + B b) * T3 a b c

end Cube.Optimal
