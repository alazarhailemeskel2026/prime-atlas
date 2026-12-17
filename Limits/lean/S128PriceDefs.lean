import S128Defs
set_option autoImplicit false
namespace Cube.S17.Adv

def row6 (C : Code) (i : Ix) : Int :=
  R6 (count C i 2) (count C i 4) (count C i 6) (count C i 8) (count C i 10)

def rowEnergy (C : Code) (i : Ix) : Int :=
  energy (delta C i) (count C i 4) (count C i 6) (count C i 8) (count C i 10)

def price (C : Code) (i : Ix) (A U : Nat → Int) (W : Nat → Nat → Int) (J : Int) : Int :=
  2 * s17 (fun j => ind (j≠i) * (A (edge C i j) - U (edge C i j) * row6 C i)) +
  s17 (fun j => s17 (fun k => onPair i j k *
    (W (edge C i j) (edge C i k) +
      (q (edge C i j) + q (edge C i k)) * K (delta C i) (edge C j k) + J * q (edge C j k))))

end Cube.S17.Adv
