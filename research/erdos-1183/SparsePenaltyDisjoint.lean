import SparsePenaltyRuns
import SparsePenaltyCuts
import LevelProductExceptions

/-!
# Disjoint cut ranges along a chain

We realize the span of a finite set as the cardinality of the cuts it
straddles. Disjoint ranges of ordinary levels on a nested chain give
disjoint sets of cuts for every inclusion-monotone location map. No
strictness is required.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel LevelProduct
open scoped Classical

section Spans
variable {α : Type} {f : α → ℕ} {C D : Finset α} {k : ℕ}

def cutSet (f : α → ℕ) (C : Finset α) : Finset ℕ :=
  (range (C.sup f)).filter fun k => ∃ x ∈ C, ∃ y ∈ C, f x ≤ k ∧ k < f y

theorem mem_cutSet :
    k ∈ cutSet f C ↔ ∃ x ∈ C, ∃ y ∈ C, f x ≤ k ∧ k < f y := by
  refine ⟨fun h => (mem_filter.mp h).2, ?_⟩
  rintro ⟨x, hx, y, hy, h₁, h₂⟩
  exact mem_filter.mpr ⟨mem_range.mpr (h₂.trans_le (le_sup hy)), x, hx, y, hy, h₁, h₂⟩

theorem cutSet_card (f : α → ℕ) (C : Finset α) : (cutSet f C).card = cuts f C := by
  rcases C.eq_empty_or_nonempty with he | hn
  · simp [he, cutSet, cuts]
  obtain ⟨x, hx, hm⟩ := C.exists_min_image f hn
  obtain ⟨y, hy, hM⟩ := C.exists_max_image f hn
  have h : cutSet f C = Ico (f x) (f y) := by
    ext k
    rw [mem_cutSet, mem_Ico]
    constructor
    · rintro ⟨a, ha, b, hb, h₁, h₂⟩
      exact ⟨(hm _ ha).trans h₁, h₂.trans_le (hM _ hb)⟩
    · exact fun hk => ⟨x, hx, y, hy, hk⟩
  rw [h, Nat.card_Ico]
  exact (cuts_eq hx hy (fun z hz => ⟨hm z hz, hM z hz⟩)).symm

theorem cutSet_ordered (h : ∀ x ∈ C, ∀ y ∈ D, f x ≤ f y) :
    Disjoint (cutSet f C) (cutSet f D) := by
  apply disjoint_left.mpr
  intro k hk hk'
  obtain ⟨_, _, y, hy, _, h₁⟩ := mem_cutSet.mp hk
  obtain ⟨x, hx, _, _, h₂, _⟩ := mem_cutSet.mp hk'
  exact h₁.not_ge ((h y hy x hx).trans h₂)

theorem cutSet_mono (f : α → ℕ) (h : D ⊆ C) : cutSet f D ⊆ cutSet f C := by
  intro k hk
  obtain ⟨x, hx, y, hy, hw⟩ := mem_cutSet.mp hk
  exact mem_cutSet.mpr ⟨x, h hx, y, h hy, hw⟩

end Spans

variable {P : Type} [PartialOrder P] [Fintype P]
variable {C : Finset (Finset P)} {f : Finset P → ℕ} {T : Finset (Run P)}

theorem strand_ordered (hc : Nested C) (hf : Ordered f) {u v : Run P}
    (h : u.cell.hi < v.cell.lo) :
    Disjoint (cutSet f (u.strand C)) (cutSet f (v.strand C)) := by
  apply cutSet_ordered
  intro I hi K hk
  obtain ⟨hI, h₁⟩ := Run.mem_strand.mp hi
  obtain ⟨hK, h₂⟩ := Run.mem_strand.mp hk
  exact hf (ordered hc hI hK (h₁.2.trans (h.le.trans h₂.1)))

theorem strand_cuts (hc : Nested C) (hf : Ordered f) (hs : Separated T Run.cell) :
    (∑ u ∈ T, cuts f (u.strand C)) ≤ cuts f C := by
  let g := fun u : Run P => cutSet f (u.strand C)
  have hd : (T : Set (Run P)).PairwiseDisjoint g := by
    intro u hu v hv hne
    rcases hs u hu v hv hne with h | h
    · exact strand_ordered hc hf h
    · exact (strand_ordered hc hf h).symm
  have h : T.biUnion g ⊆ cutSet f C := by
    intro x hx
    obtain ⟨u, _, hu⟩ := mem_biUnion.mp hx
    exact cutSet_mono f (Run.Traced.strand_sub C u) hu
  have hcard := card_le_card h
  rw [card_biUnion hd] at hcard
  simpa only [g, cutSet_card] using hcard

#print axioms cutSet_card
#print axioms strand_cuts
end SparsePenalty
