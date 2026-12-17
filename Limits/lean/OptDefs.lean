import ExtendHoles
set_option autoImplicit false
namespace Cube.Optimal

def kind (d : Nat) : Nat := min d 10
def q (a : Nat) : Int := if a=0 then 0 else (8-(a:Int))/2
def cap (d : Nat) : Int := ind (d%2=0 ∧ d≤4)
def edge (C : Code) (i j : W 4) := kind (dist (C i) (C j))
def delta (C : Code) (i : W 4) := sum 4 (fun j => q (edge C i j))
def gramTerm (C : Code) (i : W 4) : Int :=
  4 * delta C i * delta C i +
    (20 - delta C i) * sum 4 (fun j => q (edge C i j) * (20 - delta C j))
def count (C : Code) (i : W 4) (a : Nat) : Int := sum 4 (fun j => ind (edge C i j = a))

end Cube.Optimal
