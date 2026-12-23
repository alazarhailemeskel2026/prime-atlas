import PilotRegularFamily
import MaskInductionCells

/-!
# Grouped packing for selected leaves

The level overlap in Cells.Data follows from the occupied-band estimate
for a terminal selection. Nonempty moving factors have length at least
two. The remaining structural inputs specify the projections, the
number of weights set aside, and the band condition for each group.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

open PilotTransfer MaskInduction LevelProduct

namespace Cells

variable {H : Candidate} {d : ℕ} {B : MaskInduction.Cells H d} {S D : Finset ℕ}
    {b : ℕ} {F G : Profile → ℝ} {Q : Profile} {I : Window} {θ : Params} {c : Scale}
    {L : Family} {label : ℕ → ℕ} {A : ℤ → Prop}

/-- From the band condition to both overlap and weight control. -/
theorem selection_data (R : Selection B S) (hD : D ⊆ S) (hw : R.Within D b)
    (ht : ∀ i ∈ D, (R.choice i).isSome = true)
    (hq : ∀ i ∈ D, (R.cell i).Q.Nonempty)
    (ha : ∀ i ∈ D, ∃ E : Finset H.carrier, E.card ≤ b ∧
      WeightedPoset.mass H.weight ((R.cell i).H \ E) ≤ len H.weight (R.cell i)) :
    Data H.weight D R.cell b := by
  refine ⟨?_, R.terminal_overlap hD hw ht, ha⟩
  intro i hi
  obtain ⟨x,hx⟩ := hq i hi
  have hh := (H.positive x).trans_le (one_mass H.weight hx)
  unfold len
  omega

/-- For an admissible original candidate, a single pilot weight covers
all groups of selected terminal cells. -/
theorem grouped_selection (R : Selection B S) (hS : L.ids ⊆ S)
    (hH : H.Admissible I.l I.n A)
    (hg : RegularAt F G (r₀ θ) Q) (hC : 21172 ≤ c.C)
    (hJ : ∀ i ∈ L.ids, (L.atId i).J = moving H.weight H.shift (R.cell i))
    (hU : ∀ i ∈ L.ids, supp (L.atId i).F.H ⊆ supportZ H.weight (R.cell i).H)
    (ht : ∀ i ∈ L.ids, (R.choice i).isSome = true)
    (hq : ∀ i ∈ L.ids, (R.cell i).Q.Nonempty)
    (ha : ∀ i ∈ L.ids, ∃ E : Finset H.carrier, E.card ≤ label i ∧
      WeightedPoset.mass H.weight ((R.cell i).H \ E) ≤ len H.weight (R.cell i))
    (hw : ∀ b, R.Within (L.ids.filter fun i => label i = b) b) :
    L.grouped θ c I (orbit G Q) label := by
  have hl : I.l ≤ H.shift := by
    simpa [Candidate.rank, WeightedPoset.rank, WeightedPoset.mass] using
      (hH ∅ WeightedPoset.empty_ideal).1
  have hu : H.shift + WeightedPoset.mass H.weight univ < I.l + I.n :=
    (hH univ WeightedPoset.full_ideal).2.1
  apply grouped hl hu hg hC hJ hU
  intro b
  apply selection_data R ((filter_subset _ _).trans hS) (hw b)
    (fun i hi => ht i (mem_filter.mp hi).1) (fun i hi => hq i (mem_filter.mp hi).1)
  intro i hi
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  rw [← he]
  exact ha i hi

#print axioms selection_data
#print axioms grouped_selection
end Cells
end PilotRegular
