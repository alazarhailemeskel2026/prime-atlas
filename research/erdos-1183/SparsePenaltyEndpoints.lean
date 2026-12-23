import SparsePenaltyRuns
import SparsePenaltyComparison
import LevelProductEmbedding

/-!
# The selected copy stays between the endpoints of the chain

Excluding moving atoms from the two endpoint active sets puts the
entire copy in the cut range of the chain. The length of its smallest
carrier interval can then be charged to its moving atoms. This is the
finite interval comparison of Section 5.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel LevelProduct
open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]
variable {C : Finset (Finset P)} {L R : Finset P}

/-- A chain equipped with its two endpoint ideals. -/
structure Ends (C : Finset (Finset P)) (L R : Finset P) : Prop where
  nested : Nested C
  left : L ∈ C
  right : R ∈ C
  between : ∀ I ∈ C, L ⊆ I ∧ I ⊆ R

theorem ends_exist (hc : Nested C) (hn : C.Nonempty) : ∃ L R, Ends C L R := by
  obtain ⟨L, hl, R, hr, hb⟩ := chain_endpoints hc hn
  exact ⟨L, R, hc, hl, hr, hb⟩

theorem Ends.cut_eq (he : Ends C L R) {f : Finset P → ℕ} (hf : Ordered f) :
    cuts f C = f R - f L :=
  cuts_eq he.left he.right (fun _ hi =>
    ⟨hf (he.between _ hi).1, hf (he.between _ hi).2⟩)

omit [PartialOrder P] [Fintype P] in
theorem loc_ordered (A : Finset ℤ) (s : ℤ) (a : P → ℕ) : Ordered (loc A s a) :=
  fun _ _ h => loc_mono A s a h

namespace Run

variable {u : Run P} {A : Finset ℤ} {s : ℤ} {a : P → ℕ}

/-- The carrier for the smaller problem. -/
def sites (u : Run P) (A : Finset ℤ) (s : ℤ) (a : P → ℕ) :=
  carrier A s a u.lower u.upper

def weights (u : Run P) (a : P → ℕ) : ↥u.moving → ℕ := fun p => a p.val

def runPenalty (u : Run P) (A : Finset ℤ) (s : ℤ) (a : P → ℕ) (θ : ℝ) :=
  penalty (u.sites A s a) (rank s a u.lower) (u.weights a) θ

theorem Valid.fits (hu : u.Valid) (ha : Fits A s a) :
    Fits (u.sites A s a) (rank s a u.lower) (u.weights a) :=
  carrier_fits ha hu.lower_ideal hu.upper_ideal hu.lower_upper hu.gap

theorem Valid.sites_pos (hu : u.Valid) (ha : Fits A s a) : 0 < (u.sites A s a).card :=
  card_pos.mpr ⟨_, hu.fits ha _ empty_ideal⟩

theorem width_bound_run (u : Run P) :
    WeightedDeletion.width (ideals u.moving) ≤ D P :=
  (width_le_ambient _).trans (width_bound P)

namespace Traced

/-- The atom x in the lower chain endpoint but outside the bottom of
    the copy would have to be both moving and active at the endpoint. -/
theorem lower_contains (hu : Traced C u) (he : Ends C L R)
    (h₀ : Disjoint u.moving (U P L.card)) : L ⊆ u.lower := by
  obtain ⟨I, hi, heq⟩ := hu.covers _ u.cell.lo_at
  have hli := (he.between _ hi).1
  have hi' := hu.strand_interval he.nested (mem_strand.mpr ⟨hi, heq.symm ▸ u.cell.lo_at⟩)
  have hl : L ∈ level P L.card := mem_level.mpr ⟨he.nested.1 he.left, rfl⟩
  have hlo : L.card ≤ u.cell.lo := (card_le_card hli).trans heq.le
  intro x hx
  by_contra hn
  have hxq := (hu.gap x).mpr ⟨(mem_interval.mp hi').2.2 (hli hx), hn⟩
  have hxA : x ∉ WeightedLevel.A P L.card := fun h =>
    hn ((mem_hull.mp hu.lower_mem).2.1 (A_mono hlo u.cell.lo_at.bound h))
  exact disjoint_left.mp h₀ hxq (mem_U.mpr ⟨subset_B hl hx, hxA⟩)

/-- The symmetric argument uses the top endpoint active set. -/
theorem upper_contained (hu : Traced C u) (he : Ends C L R)
    (h₁ : Disjoint u.moving (U P R.card)) : u.upper ⊆ R := by
  obtain ⟨I, hi, heq⟩ := hu.covers _ u.cell.hi_at
  have hir := (he.between _ hi).2
  have hi' := hu.strand_interval he.nested (mem_strand.mpr ⟨hi, heq.symm ▸ u.cell.hi_at⟩)
  have hr : R ∈ level P R.card := mem_level.mpr ⟨he.nested.1 he.right, rfl⟩
  have hhi : u.cell.hi ≤ R.card := heq.ge.trans (card_le_card hir)
  intro x hx
  by_contra hn
  have hxq := (hu.gap x).mpr ⟨hx, fun h => hn (hir ((mem_interval.mp hi').2.1 h))⟩
  have hxB := B_mono hhi R.card_le_univ ((mem_hull.mp hu.upper_mem).2.2 hx)
  exact disjoint_left.mp h₁ hxq (mem_U.mpr ⟨hxB, fun h => hn (A_subset hr h)⟩)

theorem charged (hu : Traced C u) (he : Ends C L R)
    (h₀ : Disjoint u.moving (U P L.card)) (h₁ : Disjoint u.moving (U P R.card))
    (ha : Fits A s a) :
    (u.sites A s a).card ≤ 1 + ∑ x ∈ u.moving,
      SparsePenalty.charge (loc A s a) (loc A s a L) (loc A s a R) x :=
  carrier_charge ha hu.lower_ideal hu.upper_ideal hu.lower_upper hu.gap
    (loc_mono _ _ _ (hu.lower_contains he h₀)) (loc_mono _ _ _ (hu.upper_contained he h₁))

theorem comparison (hu : Traced C u) (hc : Nested C) (A : Finset ℤ) (s : ℤ) (a : P → ℕ)
    {θ T : ℝ} (hθ : 0 ≤ θ) (hT : θ ≤ T) :
    u.runPenalty A s a θ ≤ (cuts (loc A s a) (u.strand C) : ℝ) + T * ↑(2 * D P) :=
  interval_penalty_le A s a hθ hT hu.gap (strand_nested hc u) hu.strand_nonempty
    (hu.strand_interval hc) (hu.missed hc)

end Traced
end Run

#print axioms Run.Traced.lower_contains
#print axioms Run.Traced.upper_contained
#print axioms Run.Traced.charged
#print axioms Run.Traced.comparison
end SparsePenalty
