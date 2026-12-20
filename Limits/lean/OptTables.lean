import OptDefs
set_option autoImplicit false

namespace Cube.Optimal

/-- Number of common points of two radius-four balls in the even half. -/
def P : Nat → Int
  | 2 => 756
  | 4 => 426
  | 6 => 210
  | 8 => 70
  | _ => 0

/-- Three-way intersection by the three distance types, in any order.
Infeasible types and any type containing a side of size ten give zero. -/
def T3 : Nat → Nat → Nat → Int
  | 2, 2, 2 => 536
  | 2, 2, 4 => 371
  | 2, 4, 2 => 371
  | 2, 4, 4 => 281
  | 2, 4, 6 => 173
  | 2, 6, 4 => 173
  | 2, 6, 6 => 125
  | 2, 6, 8 => 55
  | 2, 8, 6 => 55
  | 2, 8, 8 => 35
  | 4, 2, 2 => 371
  | 4, 2, 4 => 281
  | 4, 2, 6 => 173
  | 4, 4, 2 => 281
  | 4, 4, 4 => 191
  | 4, 4, 6 => 123
  | 4, 4, 8 => 53
  | 4, 6, 2 => 173
  | 4, 6, 4 => 123
  | 4, 6, 6 => 75
  | 4, 6, 8 => 35
  | 4, 8, 4 => 53
  | 4, 8, 6 => 35
  | 4, 8, 8 => 15
  | 6, 2, 4 => 173
  | 6, 2, 6 => 125
  | 6, 2, 8 => 55
  | 6, 4, 2 => 173
  | 6, 4, 4 => 123
  | 6, 4, 6 => 75
  | 6, 4, 8 => 35
  | 6, 6, 2 => 125
  | 6, 6, 4 => 75
  | 6, 6, 6 => 42
  | 6, 6, 8 => 17
  | 6, 8, 2 => 55
  | 6, 8, 4 => 35
  | 6, 8, 6 => 17
  | 6, 8, 8 => 5
  | 8, 2, 6 => 55
  | 8, 2, 8 => 35
  | 8, 4, 4 => 53
  | 8, 4, 6 => 35
  | 8, 4, 8 => 15
  | 8, 6, 2 => 55
  | 8, 6, 4 => 35
  | 8, 6, 6 => 17
  | 8, 6, 8 => 5
  | 8, 8, 2 => 35
  | 8, 8, 4 => 15
  | 8, 8, 6 => 5
  | 8, 8, 8 => 1
  | _, _, _ => 0

end Cube.Optimal
