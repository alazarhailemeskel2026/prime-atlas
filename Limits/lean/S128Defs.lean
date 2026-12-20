import S128Guard
import S128F
set_option autoImplicit false
namespace Cube.S17.Adv

def K (g : Int) (c : Nat) : Int := 101000 * (22-g) * (22-16*q c)
def shiftCost (g : Int) := 68 * (22 - g) * (22 - g) - 2805 * (22 - g) + 27225

def scoreRow (g : Int) (A U : Nat → Int) (W : Nat → Nat → Int) (J a b c d e : Int) : Int :=
  17 * (2 * evalOne (fun r => A r - q r * K g r - U r * R6 a b c d e) a b c d e +
    evalTwo W a b c d e + 2 * J * (energy g b c d e - g)) - 3232000 * shiftCost g

def chordOK (_g : Int) (A B : Nat → Int) : Prop :=
  ∀ a, valid a → ∀ t : Int, 2 ≤ t → t ≤ 17 →
    A a * t ≤ P a * (2 * 15488000 + t * (t - 2) * B a)

def weightOK (g : Int) (B U : Nat → Int) (W : Nat → Nat → Int)
    (J : Int) (L : Nat → Nat → Nat → Int) : Prop :=
  ∀ a b c, valid a → valid b → valid c → eligible a b c →
    W a b + (q a + q b) * K g c + J * q c ≤
      L a b c - (B a + B b) * T3 a b c + (U a + U b) * F a b c

def gramTerm (C : Code) (i : Ix) : Int :=
  shiftCost (delta C i) +
    17 * ((22 - delta C i) * s17 (fun j => q (edge C i j) * (22 - delta C j)))

end Cube.S17.Adv
