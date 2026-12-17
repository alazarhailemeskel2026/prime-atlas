import ExtendUpper
set_option autoImplicit false
namespace Cube

/- List size lets us express K₂(14,4) ≥ 17 directly.
   Repeated words in the list are allowed and count toward its length. -/

def binaryValue : {n : Nat} → W n → Nat
 | _, .nil => 0
 | n+1, .cons b x => (if b then 2^n else 0) + binaryValue x

theorem binaryValue_surjective {n i : Nat} (hi : i < 2^n) : ∃ x : W n, binaryValue x = i := by
  induction n generalizing i with
  | zero =>
    exact ⟨.nil,by rw [binaryValue]; omega⟩
  | succ n ih =>
    by_cases lo : i < 2^n
    · obtain ⟨x,hx⟩ := ih lo
      exact ⟨.cons false x,by simp [binaryValue,hx]⟩
    · rw [Nat.pow_succ] at hi
      obtain ⟨x,hx⟩ := ih (i:=i-2^n) (by omega)
      exact ⟨.cons true x,by simp [binaryValue,hx]; omega⟩

theorem coverLength
    (h : ∀ f : W 4 → W 14, ∃ x, ∀ i, 5 ≤ dist x (f i))
    (L : List (W 14))
    (cover : ∀ x : W 14, ∃ y, y ∈ L ∧ dist x y ≤ 4) : 17 ≤ L.length := by
  by_cases small : L.length ≤ 16
  · let f : W 4 → W 14 := fun i => (L[binaryValue i]?).getD (repeatBit false 14)
    obtain ⟨x,hx⟩ := h f
    obtain ⟨y,hy,d⟩ := cover x
    obtain ⟨i,hi,hiy⟩ := List.mem_iff_getElem.mp hy
    obtain ⟨w,hw⟩ := binaryValue_surjective (n:=4) (i:=i) (by omega)
    have eq : f w = y := by simp [f,hw,hi,hiy]
    have v := hx w
    rw [eq] at v
    omega
  · omega

/- If all 14-bit words are realized, a decoder that gets only a four-bit
   message has sharp worst-case loss five, even with an informed sender. -/
theorem informedLower {P : Type}
    (h : ∀ f : W 4 → W 14, ∃ x, ∀ i, 5 ≤ dist x (f i))
    (sites : P → W 14) (allWords : ∀ x, ∃ p, sites p = x)
    (write : P → W 4) (read : W 4 → W 14) :
    ∃ p, 5 ≤ dist (sites p) (read (write p)) := by
  obtain ⟨x,hx⟩ := h read
  obtain ⟨p,hp⟩ := allWords x
  refine ⟨p,?_⟩
  rw [hp]
  exact hx _

theorem informedUpper {P : Type} (sites : P → W 14) :
    ∃ (write : P → W 4) (read : W 4 → W 14), ∀ p, dist (sites p) (read (write p)) ≤ 5 :=
  ⟨fun p => encode14 (sites p),forecast14,fun p => encode14_bound (sites p)⟩

#print axioms Cube.coverLength
#print axioms Cube.informedLower
#print axioms Cube.informedUpper
end Cube

