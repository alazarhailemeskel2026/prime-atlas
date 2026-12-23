import PilotRegularCells

/-!
# Heavy atoms in a family of separated cells

A modified list contains only heavy persistent atoms that have not yet
been removed. The common translated interval is represented by pairwise
upper bounds on the modified centers, so deleting a common atom
preserves the bounds without changing the original poset.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

open WeightedPoset WeightedLevel LevelProduct
namespace Cells

variable {P : Type} [Fintype P] [PartialOrder P]
  {a : P → ℕ} {f : ℕ → Cell P} {S D : Finset ℕ} {δ w k : ℕ}
  {L : ℕ → Finset P} {R : Finset P}

/-- Successive representatives are disjoint and separated by δ in center. -/
def Spaced (a : P → ℕ) (f : ℕ → Cell P) (S : Finset ℕ) (δ : ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → center a (f i) ≤ center a (f j) →
    (f i).hi < (f j).lo ∧ center a (f i) + δ ≤ center a (f j)

theorem Spaced.restrict (h : Spaced a f S δ) (hs : D ⊆ S) : Spaced a f D δ :=
  fun i hi j hj => h i (hs hi) j (hs hj)

/-- The initial ordering of representatives follows just from endpoint
motion, before any atoms are removed. -/
theorem spaced_of_gap
    (hgap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → center a (f i) ≤ center a (f j) →
      center a (f i) + δ ≤ center a (f j)) (hr : ∀ i ∈ S, len a (f i) ≤ δ) :
    Spaced a f S δ := by
  intro i hi j hj hne hle
  have h := hgap i hi j hj hne hle
  refine ⟨lt_of_not_ge ?_, h⟩
  intro hbad
  have hs : A P (f j).lo ⊆ A P (f i).hi := A_mono hbad (f i).bound
  have ha := mass_mono a hs
  have he := ((f i).endpoint_rank a 0).2
  have hd := hr i hi
  unfold center at h
  unfold len at hd
  unfold rank at he
  omega

/-- Pairwise spread of lower centers after adding each truncated list. -/
def Spread (a : P → ℕ) (f : ℕ → Cell P) (S : Finset ℕ) (L : ℕ → Finset P) (w : ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, center a (f i) + mass a (L i) ≤ center a (f j) + mass a (L j) + w

/-- R is the common set of still-eligible heavy atoms. The whole
eligible count, rather than only the chosen list size, controls the
recursion depth. -/
structure Lists (a : P → ℕ) (f : ℕ → Cell P) (S : Finset ℕ) (L : ℕ → Finset P)
    (R : Finset P) (k w : ℕ) : Prop where
  subset : ∀ i ∈ S, L i ⊆ (f i).H ∩ R
  count : ∀ i ∈ S, ((f i).H ∩ R).card ≤ k
  common : Spread a f S L w

/-- At least one earlier list member remains free at the penultimate
representative, since the last center still has to fit. -/
theorem Lists.free (h : Lists a f S L R k w) (hd : w < δ)
    {i p q : ℕ} (hi : i ∈ S) (hq : q ∈ S)
    (hl : (f i).lo ≤ (f p).lo) (hsep : center a (f p) + δ ≤ center a (f q)) :
    ∃ x ∈ L i, x ∉ A P (f p).lo := by
  by_contra! hall
  have hs : L i ⊆ (f i).whole :=
    (h.subset i hi).trans (inter_subset_left.trans (f i).H_whole)
  have hu : (A P (f i).lo ∪ L i) ⊆ A P (f p).lo :=
    union_subset (A_mono hl (f p).lo_at.bound) (fun x hx => hall x hx)
  have hw := mass_mono a hu
  have he : mass a (A P (f i).lo ∪ L i) = center a (f i) + mass a (L i) :=
    sum_union (disjoint_base hs)
  have hc := h.common q hq i hi
  change _ ≤ center a (f p) at hw
  omega

/-- When a selected atom persists throughout the intermediate cells,
deleting it lowers the eligible count on both branches. -/
theorem Lists.peel (h : Lists a f S L R (k+1) w)
    {x : P} (hx : x ∈ R) (hs : D ⊆ S) (hp : ∀ i ∈ D, x ∈ (f i).H)
    (hside : ∀ i ∈ D, ∀ j ∈ D, x ∈ L i ↔ x ∈ L j) :
    Lists a f D (fun i => (L i).erase x) (R.erase x) k w := by
  constructor
  · intro i hi y hy
    obtain ⟨hn,hy⟩ := mem_erase.mp hy
    obtain ⟨hy', hy''⟩ := mem_inter.mp (h.subset _ (hs hi) hy)
    exact mem_inter.mpr ⟨hy',mem_erase.mpr ⟨hn,hy''⟩⟩
  · intro i hi
    have hlt : (f i).H ∩ R.erase x ⊂ (f i).H ∩ R := by
      refine ⟨inter_subset_inter (fun _ hy => hy) (erase_subset _ _), fun hbad => ?_⟩
      have hm := hbad (mem_inter.mpr ⟨hp i hi, hx⟩)
      exact (mem_erase.mp (mem_inter.mp hm).2).1 rfl
    exact Nat.le_of_lt_succ ((card_lt_card hlt).trans_le (h.count _ (hs hi)))
  intro i hi j hj
  have hc := h.common i (hs hi) j (hs hj)
  by_cases hxi : x ∈ L i
  · have hxj := (hside i hi j hj).mp hxi
    have he : mass a ((L i).erase x) + a x = mass a (L i) := sum_erase_add _ a hxi
    have he' : mass a ((L j).erase x) + a x = mass a (L j) := sum_erase_add _ a hxj
    dsimp only
    omega
  · have hxj := mt (hside i hi j hj).mpr hxi
    simpa only [erase_eq_of_notMem hxi, erase_eq_of_notMem hxj] using hc

#print axioms spaced_of_gap
#print axioms Lists.free
#print axioms Lists.peel
end Cells
end PilotRegular
