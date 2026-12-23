import LabelPrefixLift
import ForcedWordStage

/-!
# From the retained slow positions to the actual light word

The positions of a realized segment may have a separate finite type.
Their coordinate map identifies the retained positions exactly with
the light indices of the tested progression. A single total row map
works at all stages, and both the row sizes and the products transfer
to distinct stage sites with no missing or duplicated factors.
-/

set_option autoImplicit false
open Finset LocalDeletion LocalDeletion.Marker.Data
open scoped Classical
noncomputable section
namespace LabelPrefix.Layout

variable {L V D X : Type} {N : ℕ} {K : Keys L V N} {F : Family K D X}
  {S : D → Segment L} (P : Layout F S)

def light (a : X) := ForcedWord.light K.slow (S (F.base a)).scale
  (F.start a) (F.step a) (F.len (F.base a))

/-- Count with the same equality test as ForcedWord.heavy. -/
def tested (a : X) (u : L) :=
  ((range (F.len (F.base a))).filter fun z => K.slow (F.pos a z) = u).card

variable [DecidableEq L]

include P in
theorem occurrences (a : X) (u : L) :
    tested (F := F) a u = (S (F.base a)).multiplicity u := by
  rw [tested,filter_congr_decidable (range (F.len (F.base a)))
    (fun z => K.slow (F.pos a z) = u) (fun _ => Classical.propDecidable _),
    ← P.image_idx,filter_image,card_image_of_injOn (P.idx_inj _).injOn]
  unfold Segment.multiplicity
  apply congrArg card
  ext j
  simp only [mem_filter,P.slow a j]

theorem kept (a : X) (j : (S (F.base a)).I) :
    P.idx _ j ∈ light (S := S) (F := F) a ↔ j ∈ (S (F.base a)).keep := by
  have h := mem_range.mpr (P.within _ j)
  rw [light,ForcedWord.light,mem_sdiff,and_iff_right h,ForcedWord.heavy,mem_filter,
    and_iff_right h,not_lt,Segment.keep,mem_filter,and_iff_right (mem_univ _),
    ← P.occurrences a,← P.slow a j]
  rfl

def coord (d : D) (j : ↥(S d).keep) := P.idx _ j.val

theorem coord_inj (d : D) : Function.Injective (P.coord d) :=
  fun _ _ h => Subtype.ext (P.idx_inj _ h)

theorem light_eq (a : X) :
    light (S := S) (F := F) a = univ.image (P.coord (F.base a)) := by
  ext z
  constructor
  · intro hz
    have hr := (mem_sdiff.mp hz).1
    rw [← P.image_idx] at hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    exact mem_image.mpr ⟨⟨j,(P.kept a j).mp hz⟩,mem_univ _,rfl⟩
  · intro hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact (P.kept a j.val).mpr j.property

variable (f : ∀ d, ↥(S d).keep → Fin (S d).M)

def rowMap (d : D) (hm : 0 < (S d).M) (z : ℕ) : Fin (S d).M :=
  if h : ∃ j, P.coord d j = z then f d h.choose else ⟨0,hm⟩

theorem rowMap_coord {d : D} (hm : 0 < (S d).M) (j : ↥(S d).keep) :
    P.rowMap f d hm (P.coord d j) = f d j := by
  have h : ∃ t, P.coord d t = P.coord d j := ⟨j,rfl⟩
  rw [rowMap,dif_pos h,P.coord_inj _ h.choose_spec]

def part (a : X) (hm : 0 < (S (F.base a)).M) (u : Fin (S (F.base a)).M) :=
  (light (S := S) (F := F) a).filter fun z => P.rowMap f _ hm z = u

theorem part_eq (a : X) (hm : 0 < (S (F.base a)).M) (u : Fin (S (F.base a)).M) :
    P.part f a hm u = (Partition.row (f (F.base a)) u).image (P.coord _) := by
  rw [part,P.light_eq a,filter_image]
  exact congrArg (fun T : Finset ↥(S (F.base a)).keep => T.image (P.coord _)) (filter_congr fun j _ => by
    rw [P.rowMap_coord])

theorem part_inj (hf : ∀ d, (S d).Good (f d)) (i : ℕ) (a : X)
    (hm : 0 < (S (F.base a)).M) (u : Fin (S (F.base a)).M) :
    Set.InjOn (fun z => K.site i (F.pos a z)) (P.part f a hm u) := by
  rw [P.part_eq]
  intro x hx y hy he
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  have hst : (S (F.base a)).label s = (S (F.base a)).label t :=
    (P.slow a s.val).symm.trans ((K.drop _ _).symm.trans
      ((congrArg K.forget he).trans ((K.drop _ _).trans (P.slow a t.val))))
  have e := (hf _).1 s t hst ((Partition.mem_row.mp hs).trans (Partition.mem_row.mp ht).symm)
  rw [e]

variable [Fintype X] [DecidableEq V]

theorem part_row (i : ℕ) (a : X) (hm : 0 < (S (F.base a)).M) (u : Fin (S (F.base a)).M) :
    ∃ j : Row (S := S) (F := F) i, j.1 = F.read i a ∧
      (P.lift i).row f j = (P.part f a hm u).image (fun z => K.site i (F.pos a z)) := by
  obtain ⟨j,hj,h⟩ := P.read_row f i a u
  refine ⟨j,hj,?_⟩
  rw [h,P.part_eq,image_image]
  rfl

theorem part_transfer (hf : ∀ d, (S d).Good (f d)) (i : ℕ) (a : X)
    (hm : 0 < (S (F.base a)).M) (u : Fin (S (F.base a)).M) :
    ∃ j : Row (S := S) (F := F) i, j.1 = F.read i a ∧
      ((P.lift i).row f j).card = (P.part f a hm u).card ∧
      ∀ g : V → ℝ, (∏ v ∈ (P.lift i).row f j, g v) =
        ∏ z ∈ P.part f a hm u, g (K.site i (F.pos a z)) := by
  obtain ⟨j,hj,h⟩ := P.part_row f i a hm u
  refine ⟨j,hj,?_,?_⟩
  · rw [h,card_image_of_injOn (P.part_inj f hf _ _ _ _)]
  · intro g
    rw [h,prod_image (P.part_inj f hf _ _ _ _)]

#print axioms kept
#print axioms part_eq
#print axioms part_transfer
end LabelPrefix.Layout
