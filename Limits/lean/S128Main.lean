import S128Bridge
import S128Cert
import S17Pad
set_option autoImplicit false
namespace Cube.S17.Adv

/-- Any seventeen distinct even words of length fifteen leave at least
    128 even words at distance greater than four. -/
theorem holes128 : ∀ (C : Code), EvenCode C → Distinct C → 128 ≤ holes C :=
  bridge coeffA coeffB coeffU coeffW coeffJ coeffL
    chords weights symmetry nonneg zero rowCheck

/-- Any list of at most seventeen guesses misses at least 1/128 of all
    binary words of length fourteen at Hamming radius four. -/
theorem uncovered14 (L : List (W 14)) (h : L.length ≤ 17) :
    128 ≤ listHoles L := listTransfer 128 holes128 L h

/-- The binary covering number K₂(14,4) is at least 18. -/
theorem covering14 (L : List (W 14))
    (cover : ∀ x : W 14, ∃ y, y ∈ L ∧ dist x y ≤ 4) : 18 ≤ L.length := by
  by_cases h : L.length ≤ 17
  · have bad := uncovered14 L h
    rw [noListHoles L cover] at bad
    omega
  · omega

end Cube.S17.Adv
#print axioms Cube.S17.Adv.holes128
#print axioms Cube.S17.Adv.uncovered14
#print axioms Cube.S17.Adv.covering14
