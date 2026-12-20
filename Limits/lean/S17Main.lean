import S17Bridge
import S17Cert
import S17Pad
set_option autoImplicit false
namespace Cube.S17

/-- Any seventeen distinct even words of length fifteen leave at least
    fifty-seven even words at distance greater than four. -/
theorem holes57 : ∀ (C : Code), EvenCode C → Distinct C → 57 ≤ holes C :=
  bridge coeffA coeffB coeffW coeffL chords weights symmetry zero rowCheck

/-- Every list of at most seventeen binary words of length fourteen
    misses at least fifty-seven binary words at radius four. -/
theorem uncovered14 (L : List (W 14)) (h : L.length ≤ 17) :
    57 ≤ listHoles L := listTransfer 57 holes57 L h

/-- The binary covering number K₂(14,4) is at least 18. -/
theorem covering14 (L : List (W 14))
    (cover : ∀ x : W 14, ∃ y, y ∈ L ∧ dist x y ≤ 4) : 18 ≤ L.length :=
  coveringTransfer (fun C he hd => by have := holes57 C he hd; omega) L cover

end Cube.S17
#print axioms Cube.S17.holes57
#print axioms Cube.S17.uncovered14
#print axioms Cube.S17.covering14
