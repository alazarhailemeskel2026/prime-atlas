import ExtendHoles
import ExtendList
set_option autoImplicit false

namespace Cube.S17
attribute [local instance] Cube.decExistsWord

/- Keep the 16 "some" slots, using the previously proved 16-row padding
   result on these slots. If the distinguished last word is already
   present, any word outside the padded sublist works in the extra slot.
   The construction is independent of the code's covering radius. -/
theorem padTable (f : Option (W 4) → W 14) :
    ∃ g : Option (W 4) → W 14, Function.Injective g ∧ ∀ i, ∃ j, g j = f i := by
  obtain ⟨g,hg,sub⟩ := Padding.extend (fun i => f (some i))
  obtain ⟨a,ha,first⟩ :
      ∃ a, (∀ j, g j ≠ a) ∧ (a = f none ∨ ∃ j, g j = f none) := by
    by_cases h : ∃ j, g j = f none
    · obtain ⟨a,ha⟩ := Padding.outside g
      exact ⟨a,fun j e => ha ⟨j,e⟩,Or.inr h⟩
    · exact ⟨f none,fun j e => h ⟨j,e⟩,Or.inl rfl⟩
  let next : Option (W 4) → W 14
      | none => a
      | some j => g j
  refine ⟨next,?_,?_⟩
  · intro j k h
    cases j with
    | none =>
      cases k with
      | none => rfl
      | some k => exact False.elim (ha k h.symm)
    | some j =>
      cases k with
      | none => exact False.elim (ha j h)
      | some k => exact congrArg some (hg h)
  · intro i
    cases i with
    | none =>
      rcases first with h | ⟨j,h⟩
      · exact ⟨none,h⟩
      · exact ⟨some j,h⟩
    | some i =>
      obtain ⟨j,h⟩ := sub i
      exact ⟨some j,h⟩

private def slot : Option (W 4) → Nat
  | none => 16
  | some w => binaryValue w

private theorem slot_surjective {i : Nat} (h : i < 17) :
    ∃ j, slot j = i := by
  by_cases h' : i=16
  · exact ⟨none,h'.symm⟩
  · obtain ⟨w,hw⟩ := binaryValue_surjective (n:=4) (i:=i) (by omega)
    exact ⟨some w,hw⟩

/-- Any list of at most seventeen length-14 binary words embeds in the
    image of a 17-row table. Repetitions are allowed in the input. -/
theorem padList (L : List (W 14)) (h : L.length ≤ 17) :
    ∃ g : Option (W 4) → W 14, Function.Injective g ∧ ∀ y ∈ L, ∃ j, g j = y := by
  let f : Option (W 4) → W 14 := fun i => (L[slot i]?).getD (repeatBit false 14)
  obtain ⟨g,hg,sub⟩ := padTable f
  refine ⟨g,hg,?_⟩
  intro y hy
  obtain ⟨i,hi,hiy⟩ := List.mem_iff_getElem.mp hy
  obtain ⟨j,hj⟩ := slot_surjective (i:=i) (by omega)
  obtain ⟨k,hk⟩ := sub j
  refine ⟨k,?_⟩
  rw [hk]
  simp [f,hj,hi,hiy]

def listHoles (L : List (W 14)) : Int :=
  sum 14 (fun x => ind (∀ y ∈ L, 5 ≤ dist x y))

#print axioms padTable
#print axioms padList
#print axioms listHoles
end Cube.S17
