import S17Sums
import OptInter
import OptCases
set_option autoImplicit false
namespace Cube.S17

export Cube.Optimal (kind q cap P T3 capSum pairInter tripleInter valid eligible evalOne evalTwo)

abbrev Code := Ix → W 15
def EvenCode (C : Code) : Prop := ∀ i, wt (C i) % 2 = 0
def Distinct (C : Code) : Prop := ∀ i j, C i = C j → i = j
def mass (C : Code) (y : W 15) : Int := s17 (fun i => ball (dist y (C i)))
def hole (C : Code) (y : W 15) : Int := ind (wt y % 2 = 0 ∧ mass C y = 0)
def holes (C : Code) : Int := sum 15 (hole C)

def edge (C : Code) (i j : Ix) := kind (dist (C i) (C j))
def delta (C : Code) (i : Ix) := s17 (fun j => q (edge C i j))
def shiftCost (g : Int) := 68 * (20 - g) * (20 - g) - 2550 * (20 - g) + 22500
def gramTerm (C : Code) (i : Ix) : Int :=
  shiftCost (delta C i) +
    17 * ((20 - delta C i) * s17 (fun j => q (edge C i j) * (20 - delta C j)))
def count (C : Code) (i : Ix) (a : Nat) : Int := s17 (fun j => ind (edge C i j = a))
def onPair (i j k : Ix) : Int := ind (j≠i ∧ k≠i ∧ k≠j)

def m (C : Code) (y : W 15) : Int := s17 (fun i => cap (dist y (C i)))
def charge (C : Code) (i j : Ix) : Int :=
  sum 15 (fun y => ind (i≠j) * cap (dist y (C i)) * cap (dist y (C j)) * ((2 * 12252240) / m C y))
def tripleSum (C : Code) (i j : Ix) : Int :=
  s17 (fun k => ind (k≠i ∧ k≠j) * T3 (edge C i j) (edge C i k) (edge C j k))

def K (g : Int) (c : Nat) : Int := 3060 * (20-g) * (5-4*q c)
def scoreRow (g : Int) (A : Nat → Int) (W : Nat → Nat → Int) (a b c d e : Int) : Int :=
  17 * (2 * evalOne (fun r => A r - q r * K g r) a b c d e + evalTwo W a b c d e) -
    24480 * shiftCost g

def correction (C : Code) (L : Nat → Nat → Nat → Int) (i : Ix) : Int :=
  s17 (fun j => s17 (fun k => onPair i j k * L (edge C i j) (edge C i k) (edge C j k)))

def price (C : Code) (i : Ix) (A : Nat → Int) (W : Nat → Nat → Int) : Int :=
  2 * s17 (fun j => ind (j≠i) * A (edge C i j)) +
  s17 (fun j => s17 (fun k => onPair i j k *
    (W (edge C i j) (edge C i k) +
      (q (edge C i j) + q (edge C i k)) * K (delta C i) (edge C j k))))

def chordOK (_g : Int) (A B : Nat → Int) : Prop :=
  ∀ a, valid a → ∀ t : Int, 2 ≤ t → t ≤ 17 →
    A a * t ≤ P a * (2 * 96000 + t * (t - 2) * B a)

def weightOK (g : Int) (B : Nat → Int) (W : Nat → Nat → Int) (L : Nat → Nat → Nat → Int) : Prop :=
  ∀ a b c, valid a → valid b → valid c → eligible a b c →
    W a b + (q a + q b) * K g c ≤ L a b c - (B a + B b) * T3 a b c
end Cube.S17
