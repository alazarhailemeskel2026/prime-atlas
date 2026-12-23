import MaskInductionCells
import LevelProductSwitch

/-!
# Cutting ordinary levels at every heavy switch

For any positive integer d we realize the cells at relative cutoff
1/d using the actual switch construction and charged partitions.
The natural identifiers enumerate just the occupied cells and their
central and terminal products. Empty collections are allowed.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel LevelProduct
open scoped Classical
noncomputable section

namespace MaskInduction

private theorem enumerate {α : Type} (S : Finset α) (a : α) :
    ∃ (I : Finset ℕ) (f : ℕ → α), (∀ i ∈ I, f i ∈ S) ∧ I.toSet.InjOn f ∧
      ∀ x ∈ S, ∃ i ∈ I, f i = x := by
  let e : ↥S ≃ Fin S.card := equivFinOfCardEq (show S.card = S.card from rfl)
  let f := fun i : ℕ => if hi : i < S.card then (e.symm ⟨i,hi⟩).val else a
  refine ⟨range S.card, f, ?_, ?_, ?_⟩
  · intro i hi
    unfold f
    rw [dif_pos (mem_range.mp hi)]
    exact Subtype.property _
  · intro i hi j hj he
    unfold f at he
    rw [dif_pos (mem_range.mp hi), dif_pos (mem_range.mp hj)] at he
    exact congrArg Fin.val (e.symm.injective (Subtype.ext he))
  · intro x hx
    let y : S := ⟨x,hx⟩
    refine ⟨(e y).val, mem_range.mpr (e y).isLt, ?_⟩
    simp only [f, dif_pos (e y).isLt, Fin.eta, Equiv.symm_apply_apply, y]

variable {H : Candidate} {d : ℕ}

def fullCell (H : Candidate) : Cell H.carrier :=
  ⟨0, Fintype.card H.carrier, Nat.zero_le _, le_rfl⟩

def initialCells (H : Candidate) (d : ℕ) : Finset (ℕ × Cell H.carrier) :=
  (univ.image fun x => Nat.log 2 (H.weight x)).biUnion fun j =>
    (((fullCell H).cut (heavy H d j)).filter fun c => Occupied H j c.H).image
      (fun c => (j,c))

theorem mem_initial {j : ℕ} {c : Cell H.carrier} :
    (j,c) ∈ initialCells H d ↔ c ∈ (fullCell H).cut (heavy H d j) ∧ Occupied H j c.H := by
  constructor
  · intro h
    obtain ⟨j', _, he⟩ := mem_biUnion.mp h
    obtain ⟨c', hc, e⟩ := mem_image.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact mem_filter.mp hc
  · rintro ⟨hc, ho⟩
    obtain ⟨x, hx, hl, hu⟩ := ho
    refine mem_biUnion.mpr ⟨j, ?_, mem_image.mpr ⟨c,mem_filter.mpr ⟨hc,⟨x,hx,hl,hu⟩⟩,rfl⟩⟩
    exact mem_image.mpr ⟨x, mem_univ _, Nat.log_eq_of_pow_le_of_lt_pow hl hu⟩

/-- Every occupied band at a level has exactly one initial cell there. -/
def Cells.Complete (B : Cells H d) : Prop :=
  ∀ j t, t ≤ Fintype.card H.carrier → Occupied H j (U H.carrier t) →
    ∃! i, i ∈ B.ids ∧ B.band i = j ∧ (B.base i).At t

theorem complete_cells (H : Candidate) (hd : 1 ≤ d) :
    ∃ B : Cells H d, B.Complete := by
  obtain ⟨S, f, hf, hinj, hall⟩ := enumerate (initialCells H d) (0, fullCell H)
  have h (i : ℕ) (hi : i ∈ S) := mem_initial.mp (hf i hi)
  have hu (i : ℕ) (hi : i ∈ S) (k : ℕ) (hk : k ∈ S) (he : (f i).1 = (f k).1)
      (t : ℕ) (hit : (f i).2.At t) (hkt : (f k).2.At t) : i = k := by
    apply hinj hi hk
    apply Prod.ext he
    have h₁ := (h i hi).1
    rw [he] at h₁
    exact (Cell.mem_cut.mp h₁).unique (Cell.mem_cut.mp (h k hk).1) hit hkt
  let B : Cells H d :=
    { ids := S
      base := fun i => (f i).2
      band := fun i => (f i).1
      leaves := fun i => LevelProduct.leaves (f i).2
      positive := hd
      occupied := fun i hi => (h i hi).2
      persistent := fun i hi _ hx _ ht ha => Cell.cut_persistent (h i hi).1 hx ht ha
      starts := fun i hi => Cell.cut_lo (h i hi).1
      unique := hu
      partition := fun i _ => leaves_charged (f i).2 }
  refine ⟨B, ?_⟩
  intro j t ht ho
  obtain ⟨c,⟨hc, hct⟩, _⟩ := Cell.cut_cover (heavy H d j)
    (show (fullCell H).At t from ⟨Nat.zero_le _, ht⟩)
  obtain ⟨x, hx, hl, hu⟩ := ho
  have hh : x ∈ heavy H d j :=
    mem_filter.mpr ⟨mem_univ _, hl.trans (Nat.le_mul_of_pos_left _ hd)⟩
  have hocc : Occupied H j c.H := ⟨x, Cell.cut_persistent hc hh hct hx, hl, hu⟩
  obtain ⟨i,hi,he⟩ := hall (j,c) (mem_initial.mpr ⟨hc,hocc⟩)
  have hi' : B.band i = j := congrArg Prod.fst he
  have hit : (B.base i).At t := by
    change (f i).2.At t
    rw [he]
    exact hct
  refine ⟨i, ⟨hi, hi', hit⟩, ?_⟩
  rintro k ⟨hk,hk',hkt⟩
  exact B.unique k hk i hi (hk'.trans hi'.symm) t hkt hit

/-- A single enumeration includes all central products and all leaves
    of the chosen partitions. Any subset may be used for charging. -/
theorem complete_selection (B : Cells H d) :
    ∃ (S : Finset ℕ) (L : Selection B S), ∀ i ∈ B.ids, ∀ p ∈ B.options i,
      ∃ k ∈ S, L.parent k = i ∧ L.choice k = p := by
  let T := B.ids.biUnion fun i => (B.options i).image fun p => (i,p)
  obtain ⟨S, f, hf, hinj, hall⟩ := enumerate T (0, none)
  have hp (i : ℕ) (hi : i ∈ S) : (f i).1 ∈ B.ids ∧ (f i).2 ∈ B.options (f i).1 := by
    obtain ⟨k,hk,he⟩ := mem_biUnion.mp (hf i hi)
    obtain ⟨p,hp,e⟩ := mem_image.mp he
    rw [← e]
    exact ⟨hk,hp⟩
  let L : Selection B S :=
    { parent := fun i => (f i).1
      choice := fun i => (f i).2
      belongs := fun i hi => (hp i hi).1
      valid := fun i hi => (hp i hi).2
      unique := fun _ hi _ hj h₁ h₂ => hinj hi hj (Prod.ext h₁ h₂) }
  refine ⟨S, L, ?_⟩
  intro i hi p hp
  obtain ⟨k,hk,he⟩ := hall (i,p) (mem_biUnion.mpr
    ⟨i, hi, mem_image.mpr ⟨p, hp, rfl⟩⟩)
  exact ⟨k,hk,congrArg Prod.fst he,congrArg Prod.snd he⟩

#print axioms complete_cells
#print axioms complete_selection
end MaskInduction
