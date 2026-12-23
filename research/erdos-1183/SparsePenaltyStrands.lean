import SparsePenaltyRuns
import LevelProductExceptions

/-!
# Maximal runs of a chain on a terminal piece

Intersect each member of the chain with the persistent set. Equal
intersections occur on an interval of levels because the chain is
nested. Each possible intersection is a local ideal, so a terminal
piece splits into at most D runs. The construction below gives a
finite set of runs and proves coverage and separation.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel LevelProduct
open scoped Classical

namespace Run

variable {P : Type} [PartialOrder P] [Fintype P]
variable {C : Finset (Finset P)} {c : Cell P} {u : Run P}

def labels (C : Finset (Finset P)) (c : Cell P) : Finset (Finset P) :=
  (C.filter fun I => c.At I.card).image fun I => I ∩ c.H

def fiberLevels (C : Finset (Finset P)) (c : Cell P) (X : Finset P) : Finset ℕ :=
  (C.filter fun I => c.At I.card ∧ I ∩ c.H = X).image Finset.card

theorem mem_labels {X : Finset P} :
    X ∈ labels C c ↔ ∃ I ∈ C, c.At I.card ∧ I ∩ c.H = X := by
  unfold labels
  simp only [mem_image, mem_filter, and_assoc]

theorem mem_fiberLevels {X : Finset P} {t : ℕ} :
    t ∈ fiberLevels C c X ↔ ∃ I ∈ C, c.At I.card ∧ I ∩ c.H = X ∧ I.card = t := by
  unfold fiberLevels
  simp only [mem_image, mem_filter, and_assoc]

theorem label_fiber (X : labels C c) : (fiberLevels C c X.val).Nonempty := by
  obtain ⟨I, hi, ht, he⟩ := mem_labels.mp X.property
  exact ⟨_, mem_fiberLevels.mpr ⟨I, hi, ht, he, rfl⟩⟩

theorem fiber_inside {X : Finset P} {t : ℕ} (ht : t ∈ fiberLevels C c X) : c.At t := by
  obtain ⟨I, _, h, _, rfl⟩ := mem_fiberLevels.mp ht
  exact h

theorem label_local (hc : Nested C) (X : labels C c) : X.val ∈ localIdeals c.H := by
  obtain ⟨I, hi, _, he⟩ := mem_labels.mp X.property
  rw [← he]
  refine mem_local.mpr ⟨inter_subset_right, ?_⟩
  intro x y hx hy hxy
  exact mem_inter.mpr ⟨mem_ideals.mp (hc.1 hi) (mem_inter.mp hy).1 hxy, hx⟩

/-- First and last occurrence of the same persistent ideal. -/
def ofLabel (C : Finset (Finset P)) (c : Cell P) (X : labels C c) : Run P :=
  let F := fiberLevels C c X.val
  let hn := label_fiber X
  let l := F.min' hn
  let j := F.max' hn
  let hj : j ∈ F := max'_mem _ (label_fiber X)
  ⟨c, ⟨l, j, min'_le _ _ hj, (fiber_inside hj).bound⟩, X.val⟩

def runs (C : Finset (Finset P)) (c : Cell P) : Finset (Run P) :=
  (labels C c).attach.image (ofLabel C c)

theorem mem_runs :
    u ∈ runs C c ↔ ∃ X : labels C c, ofLabel C c X = u := by
  simp only [runs, mem_image, mem_attach, true_and]

theorem parent_eq (hu : u ∈ runs C c) : u.parent = c := by
  obtain ⟨X, rfl⟩ := mem_runs.mp hu
  rfl

theorem lo_fiber (X : labels C c) :
    (ofLabel C c X).cell.lo ∈ fiberLevels C c X.val :=
  min'_mem _ (label_fiber X)

theorem hi_fiber (X : labels C c) :
    (ofLabel C c X).cell.hi ∈ fiberLevels C c X.val :=
  max'_mem _ (label_fiber X)

theorem ofLabel_inside (X : labels C c) : (ofLabel C c X).cell.Inside c :=
  ⟨(fiber_inside (lo_fiber X)).1, (fiber_inside (hi_fiber X)).2⟩

theorem traced_ofLabel (hc : Nested C) (ht : c.Terminal) (hcov : Covered C c)
    (X : labels C c) : Traced C (ofLabel C c X) := by
  refine ⟨⟨ofLabel_inside X, ht, label_local hc X⟩, ?_, ?_⟩
  · exact fun t h => hcov t ((ofLabel_inside X).at_parent h)
  intro I hi hat
  obtain ⟨L, hl, _, e₁, hl'⟩ := mem_fiberLevels.mp (lo_fiber X)
  obtain ⟨R, hr, _, e₂, hr'⟩ := mem_fiberLevels.mp (hi_fiber X)
  have hlI := ordered hc hl hi (hl'.le.trans hat.1)
  have hIr := ordered hc hi hr (hat.2.trans hr'.ge)
  change I ∩ c.H = X.val
  refine Subset.antisymm ?_ ?_
  · intro x hx
    rw [← e₂]
    exact mem_inter.mpr ⟨hIr (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
  · intro x hx
    rw [← e₁] at hx
    exact mem_inter.mpr ⟨hlI (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩

theorem traced (hc : Nested C) (ht : c.Terminal) (hcov : Covered C c)
    (hu : u ∈ runs C c) : Traced C u := by
  obtain ⟨X, rfl⟩ := mem_runs.mp hu
  exact traced_ofLabel hc ht hcov X

theorem runs_card (hc : Nested C) (c : Cell P) : (runs C c).card ≤ D P := by
  have h₁ : labels C c ⊆ localIdeals c.H := fun X hx => label_local hc ⟨X, hx⟩
  exact card_image_le.trans (card_attach.le.trans ((card_le_card h₁).trans
    ((local_card c.H).le.trans c.H_count_le_D)))

theorem runs_cover (hcov : Covered C c) {t : ℕ} (ht : c.At t) :
    ∃ u ∈ runs C c, u.cell.At t := by
  obtain ⟨I, hi, rfl⟩ := hcov _ ht
  let X : labels C c := ⟨I ∩ c.H, mem_labels.mpr ⟨I, hi, ht, rfl⟩⟩
  have h : I.card ∈ fiberLevels C c X.val := mem_fiberLevels.mpr ⟨I, hi, ht, rfl, rfl⟩
  exact ⟨ofLabel C c X, mem_runs.mpr ⟨X, rfl⟩, min'_le _ _ h, le_max' _ _ h⟩

theorem runs_unique (hc : Nested C) (ht : c.Terminal) (hcov : Covered C c)
    {v : Run P} (hu : u ∈ runs C c) (hv : v ∈ runs C c) {t : ℕ}
    (hu' : u.cell.At t) (hv' : v.cell.At t) : u = v := by
  obtain ⟨X, rfl⟩ := mem_runs.mp hu
  obtain ⟨Y, rfl⟩ := mem_runs.mp hv
  obtain ⟨I, hi, rfl⟩ := hcov _ ((ofLabel_inside X).at_parent hu')
  have hx : I ∩ c.H = X.val := (traced_ofLabel hc ht hcov X).agrees I hi hu'
  have hy : I ∩ c.H = Y.val := (traced_ofLabel hc ht hcov Y).agrees I hi hv'
  exact congrArg (ofLabel C c) (Subtype.ext (hx.symm.trans hy))

theorem runs_separated (hc : Nested C) (ht : c.Terminal) (hcov : Covered C c) :
    Separated (runs C c) Run.cell := by
  intro u hu v hv hne
  by_contra hn
  obtain ⟨h₁, h₂⟩ := not_or.mp hn
  have hu' := u.cell.ordered
  have hv' := v.cell.ordered
  exact hne (runs_unique hc ht hcov hu hv (t := max u.cell.lo v.cell.lo)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)

end Run

#print axioms Run.traced
#print axioms Run.runs_card
#print axioms Run.runs_cover
#print axioms Run.runs_separated
end SparsePenalty
