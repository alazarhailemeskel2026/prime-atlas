import S17Defs
set_option autoImplicit false
namespace Cube.S17.Adv

def R6 (a b c d e : Int) : Int :=
  715 * a + 715 * b + 595 * c + 420 * d + 210 * e - 4878

def slack8 (b c d e : Int) : Int :=
  330 * b + 540 * c + 645 * d + 645 * e - 6308

def boundExtra (b c d e : Int) : Int :=
  min (2 * e) (min (slack8 b c d e / 150) ((slack8 b c d e + 345 * e) / 495))

/-- Four integer supporting lines for the column-count bound, plus
    the average of the two central lines. -/
def energy (g b c d e : Int) : Int :=
  let p := boundExtra b c d e
  max (-3 - 2*g) (max 4 (max g (max (2*g - 4 - p) (4*g - 27 - 3*p))))

def admitted (a b c d e : Int) : Prop :=
  4878 ≤ 715 * a + 715 * b + 595 * c + 420 * d + 210 * e ∧
  328 ≤ 35 * d + 455 * e ∧
  6308 ≤ 330 * b + 540 * c + 645 * d + 645 * e ∧
  2876 ≤ 126 * c + 301 * d + 1001 * e ∧
  9311 - 330 * b - 666 * c - 946 * d - 1146 * e ≤
    75 * ((330 * b + 540 * c + 645 * d + 645 * e - 6308) / 150) ∧
  9311 - 330 * b - 666 * c - 946 * d - 1146 * e ≤
    75 * ((126 * c + 301 * d + 1001 * e - 2876) / 275) ∧
  6308 + 36 * (d-3) ≤ 330 * b + 540 * c + 645 * d + 645 * e

instance (a b c d e : Int) : Decidable (admitted a b c d e) := by
  unfold admitted; infer_instance

end Cube.S17.Adv
