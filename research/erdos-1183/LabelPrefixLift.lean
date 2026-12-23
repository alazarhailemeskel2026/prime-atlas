import LabelPrefixPaths
import LocalDeletionSection

/-!
# Light segments at every cubic stage

The layout identifies the finite site type of each segment with its
ordered coordinates. The cyclic row allocation is fixed on slow data.
Each full record uses precisely that allocation, with the same row
present for every witnessing progression. One-site incidence follows
from the residue-pair injection. Four-site estimates are reduced to the
ordered records, and only the selected side of a split word is needed.
-/

set_option autoImplicit false
open Finset LocalDeletion LocalDeletion.Marker.Data
open scoped Classical
noncomputable section
namespace LabelPrefix

variable {L V D X : Type} {N : ℕ} {K : Keys L V N} {F : Family K D X}
  {S : D → Segment L}

structure Layout (F : Family K D X) (S : D → Segment L) where
  order : ∀ d, (S d).I ≃ Fin (F.len d)
  agree : ∀ d j, F.letter d (order d j).val = (S d).letter j

namespace Layout
variable (P : Layout F S)

def idx (d : D) (j : (S d).I) : ℕ := (P.order d j).val

theorem idx_inj (d : D) : Function.Injective (P.idx d) :=
  fun _ _ e => (P.order d).injective (Fin.ext e)

theorem within (d : D) (j : (S d).I) : P.idx d j < F.len d := (P.order d j).isLt

theorem image_idx (d : D) : univ.image (P.idx d) = range (F.len d) := by
  ext z
  constructor
  · intro hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (P.within d j)
  · intro hz
    let v : Fin (F.len d) := ⟨z,mem_range.mp hz⟩
    exact mem_image.mpr ⟨(P.order d).symm v,mem_univ _,
      congrArg Fin.val ((P.order d).apply_symm_apply v)⟩

theorem slow (a : X) (j : (S (F.base a)).I) :
    K.slow (F.pos a (P.idx _ j)) = (S (F.base a)).letter j :=
  (F.agrees _ _ (P.within _ _)).trans (P.agree _ _)

variable [DecidableEq L] [Fintype X]

/-- The prefix observation has a canonical projection and residue path
even if different start-step pairs realize the same record. -/
def lift (i : ℕ) : Lift S (K.slot i) (F.Record i) V where
  base := F.root
  codes := F.paths
  unique := F.paths_inj
  label w j := F.value w (P.idx _ j.val)
  proj := K.forget
  compatible _ _ := (F.forget_value _ (P.within _ _)).trans (P.agree _ _)

abbrev Row (i : ℕ) := Σ w : F.Record i, Fin (S (F.root w)).M

variable [DecidableEq V]

def extended (i m : ℕ) (T : Finset V) :=
  univ.filter fun w : F.Record i => (S (F.root w)).scale = m ∧
    T ⊆ (range (F.len (F.root w))).image (F.value w)

variable (f : ∀ d, ↥(S d).keep → Fin (S d).M)
  {i m : ℕ}

theorem copy {w : F.Record i} {d : D} (h : F.root w = d) (u : Fin (S d).M) :
    ∃ j : Row (S := S) (F := F) i, j.1 = w ∧
      (P.lift i).row f j =
        (Partition.row (f d) u).image (fun t => F.value w (P.idx d t.val)) := by
  subst d
  exact ⟨⟨w,u⟩,rfl,rfl⟩

theorem read_row (i : ℕ) (a : X) (u : Fin (S (F.base a)).M) :
    ∃ j : Row (S := S) (F := F) i, j.1 = F.read i a ∧
      (P.lift i).row f j = (Partition.row (f (F.base a)) u).image
        (fun t => K.site i (F.pos a (P.idx _ t.val))) := by
  obtain ⟨j,hj,he⟩ := P.copy f (F.root_read i a) u
  refine ⟨j,hj,he.trans (image_congr ?_)⟩
  intro t _
  exact F.value_read i a (P.within _ _)

theorem one [Fintype D] {p : Constants} {n₀ : ℕ} (h : Segments S p n₀) (v : V)
    (hm : 1 ≤ (m:ℝ)) {C : ℝ}
    (hv : ∑ l ∈ Icc 1 i, Real.logb 2 (K.Q l) ≤ C * (2:ℝ)^i) :
    (((P.lift i).rows f {v} m).card:ℝ) ≤ bits ((p.K + 1 / Real.log 2) * segment m +
      6 * C * (2:ℝ)^i) :=
  (P.lift i).one f h v hm K.slot_pos (by rwa [K.slot_sum])

theorem records_sub (i m : ℕ) (T : Finset V) :
    (P.lift i).records T m ⊆ extended (F := F) (S := S) i m T := by
  intro w hw
  obtain ⟨h,h'⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨mem_univ _,h',?_⟩
  intro v hv
  obtain ⟨j,hj⟩ := (mem_filter.mp h).2 v hv
  exact mem_image.mpr ⟨_,mem_range.mpr (P.within _ j.val),hj⟩

theorem four_general (hm : 1 ≤ (m:ℝ)) {T : Finset V} {s : ℝ} (hs : 4/100 ≤ s)
    {C : ℝ} (h : ((extended (F := F) (S := S) i m T).card:ℝ) ≤ bits (C * (m:ℝ)^s)) :
    (((P.lift i).rows f T m).card:ℝ) ≤ bits ((C + 1 / Real.log 2) * (m:ℝ)^s) := by
  have h' := (Nat.cast_le.mpr (card_le_card (P.records_sub i m T))).trans h
  exact ((P.lift i).row_count f T m).trans ((mul_le_mul_of_nonneg_left h'
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (mult_bits hm hs))

theorem four (hm : 1 ≤ (m:ℝ)) {T : Finset V} (hT : T.card = 4)
    {C : ℝ} (h : ∀ B : Finset V, B.card = 4 →
      ((extended (F := F) (S := S) i m B).card:ℝ) ≤ bits (C * (m:ℝ)^(30/100:ℝ))) :
    (((P.lift i).rows f T m).card:ℝ) ≤ bits ((C + 1 / Real.log 2) * (m:ℝ)^(30/100:ℝ)) :=
  (P.lift i).four f hm hT (fun B hB =>
    (Nat.cast_le.mpr (card_le_card (P.records_sub i m B))).trans (h B hB))

#print axioms lift
#print axioms read_row
#print axioms one
#print axioms four
end Layout
end LabelPrefix
