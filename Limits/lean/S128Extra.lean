import S17Defs
set_option autoImplicit false
namespace Cube.S17.Adv

/-- Summed distance lost at this row by truncation, in units of two. -/
def extra (C : Code) (i : Ix) : Int :=
  s17 (fun j => ind (dist (C i) (C j) = 12) + 2 * ind (dist (C i) (C j) = 14))

end Cube.S17.Adv
