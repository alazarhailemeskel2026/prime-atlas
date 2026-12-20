import OptInter
set_option autoImplicit false
namespace Cube.Optimal

def m (C : Code) (y : W 15) : Int := sum 4 (fun i => cap (dist y (C i)))
def charge (C : Code) (i j : W 4) : Int :=
  sum 15 (fun y => ind (i≠j) * cap (dist y (C i)) * cap (dist y (C j)) * ((2 * 720720) / m C y))
def tripleSum (C : Code) (i j : W 4) : Int :=
  sum 4 (fun k => ind (k≠i ∧ k≠j) * T3 (edge C i j) (edge C i k) (edge C j k))
end Cube.Optimal
