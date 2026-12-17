import Dist
set_option autoImplicit false
namespace Cube
def mass (C : Code) (y : W 15) : Int :=
  sum 4 (fun i => ball (dist y (C i)))
def hole (C : Code) (y : W 15) : Int := ind (wt y % 2 = 0 ∧ mass C y = 0)
def holes (C : Code) : Int := sum 15 (hole C)
def missing (C : Code) (x : W 15) : Int :=
  sum 15 (fun y => near (dist y x) * hole C y)

def holes14 (f : W 4 → W 14) : Int :=
  sum 14 (fun x => ind (sum 4 (fun i => ball (dist x (f i))) = 0))
end Cube
