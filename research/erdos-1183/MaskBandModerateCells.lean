import MaskBandCells
import MaskBandModerateData
import MaskBandModerateRows

/-!
# Realization of the moderate rows on actual switch cells

The finite enumeration records all occupied switch cells of the
capped weights. We retain the disjointness of the moving atoms from
the cut set, even for atoms whose switches coincide. The original
weights then give the row, higher-band and light-weight bounds
needed in both the primary and secondary products.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel LevelProduct MaskInduction
open scoped Classical
noncomputable section

namespace SumsetModerate.Bands

private theorem number {α : Type} (Y : Finset α) (a : α) :
    ∃ f : ℕ → α, (∀ i ∈ range Y.card, f i ∈ Y) ∧ (range Y.card).toSet.InjOn f ∧
      ∀ x ∈ Y, ∃ i ∈ range Y.card, f i = x := by
  let e : ↥Y ≃ Fin Y.card := equivFinOfCardEq (show Y.card = Y.card from rfl)
  let f := fun i : ℕ => if hi : i < Y.card then (e.symm ⟨i,hi⟩).val else a
  refine ⟨f,?_,?_,?_⟩
  · intro i hi
    unfold f
    rw [dif_pos (mem_range.mp hi)]
    exact Subtype.property _
  · intro i hi j hj he
    unfold f at he
    rw [dif_pos (mem_range.mp hi),dif_pos (mem_range.mp hj)] at he
    exact congrArg Fin.val (e.symm.injective (Subtype.ext he))
  intro x hx
  let y : Y := ⟨x,hx⟩
  refine ⟨(e y).val,mem_range.mpr (e y).isLt,?_⟩
  simp only [f,dif_pos (e y).isLt,Fin.eta,Equiv.symm_apply_apply,y]

/-- Retaining the cut set gives a bound on every moving atom, including
a chain atom which is never active at an ordinary level. -/
theorem actual_cells (P : Candidate) {r : ℕ} (hr : 0 < r) :
    ∃ B : MaskInduction.Cells P r, B.Complete ∧
      ∀ i ∈ B.ids, Disjoint (B.base i).Q (heavy P r (B.band i)) := by
  let S := range (initialCells P r).card
  obtain ⟨f,hf,hinj,hall⟩ := number (initialCells P r) (0,fullCell P)
  have h (i : ℕ) (hi : i ∈ S) := mem_initial.mp (hf i hi)
  have hu (i : ℕ) (hi : i ∈ S) (k : ℕ) (hk : k ∈ S) (he : (f i).1 = (f k).1)
      (t : ℕ) (hit : (f i).2.At t) (hkt : (f k).2.At t) : i = k := by
    apply hinj hi hk
    apply Prod.ext he
    have h₁ := (h i hi).1
    rw [he] at h₁
    exact (Cell.mem_cut.mp h₁).unique (Cell.mem_cut.mp (h k hk).1) hit hkt
  let B : MaskInduction.Cells P r :=
    { ids := S
      base := fun i => (f i).2
      band := fun i => (f i).1
      leaves := fun i => LevelProduct.leaves (f i).2
      positive := hr
      occupied := fun i hi => (h i hi).2
      persistent := fun i hi _ hx _ ht ha => Cell.cut_persistent (h i hi).1 hx ht ha
      starts := fun i hi => Cell.cut_lo (h i hi).1
      unique := hu
      partition := fun i _ => leaves_charged (f i).2 }
  refine ⟨B,?_,fun i hi => Cell.cut_disjoint (h i hi).1⟩
  intro j t ht ho
  obtain ⟨c,⟨hc,hct⟩,_⟩ := Cell.cut_cover (heavy P r j)
    (show (fullCell P).At t from ⟨Nat.zero_le _,ht⟩)
  obtain ⟨x,hx,hl,hu⟩ := ho
  have hh : x ∈ heavy P r j :=
    mem_filter.mpr ⟨mem_univ _,hl.trans (Nat.le_mul_of_pos_left _ hr)⟩
  have hocc : Occupied P j c.H := ⟨x,Cell.cut_persistent hc hh hct hx,hl,hu⟩
  obtain ⟨i,hi,he⟩ := hall (j,c) (mem_initial.mpr ⟨hc,hocc⟩)
  have hj : B.band i = j := congrArg Prod.fst he
  have hit : (B.base i).At t := by
    change (f i).2.At t
    rw [he]
    exact hct
  refine ⟨i,⟨hi,hj,hit⟩,?_⟩
  rintro k ⟨hk,hk',hkt⟩
  exact B.unique k hk i hi (hk'.trans hj.symm) t hkt hit

/-- One central identifier per initial cell, for switch counting. -/
def central {P : Candidate} {r : ℕ} (B : MaskInduction.Cells P r) :
    MaskInduction.Selection B B.ids where
  parent := id
  choice := fun _ => none
  belongs := fun _ hi => hi
  valid := fun _ _ => mem_insert_self _ _
  unique := fun _ _ _ _ he _ => he

structure Table (P : Candidate) (d r : ℕ) where
  scale : 0 < d
  cells : MaskInduction.Cells (trim P d) r
  complete : cells.Complete
  cut : ∀ i ∈ cells.ids, Disjoint (cells.base i).Q (heavy (trim P d) r (cells.band i))

namespace Table

variable {P : Candidate} {d r t i : ℕ} {κ : ℝ} (A : Table P d r)

theorem exists_table (P : Candidate) (hd : 0 < d) (hr : 0 < r) :
    Nonempty (Table P d r) := by
  obtain ⟨B,hb,hcut⟩ := actual_cells (trim P d) hr
  exact ⟨⟨hd,B,hb,hcut⟩⟩

def size (i : ℕ) := rowCount P d (A.cells.base i).lo (A.cells.band i)

def above (i : ℕ) := (higher (trim P d) (A.cells.band i) (A.cells.base i).lo).card

theorem size_eq (hi : i ∈ A.cells.ids) (ht : (A.cells.base i).At t) :
    A.size i = rowCount P d t (A.cells.band i) := by
  have eq (s : ℕ) : Band.row (trim P d) s (A.cells.band i) =
      (Band.tail (trim P d) s (A.cells.band i)).filter
        (fun x => (trim P d).weight x < 2^(A.cells.band i+1)) := by
    ext x
    simp only [Band.row,Band.tail,mem_filter,and_assoc]
  have he : Band.tail (trim P d) (A.cells.base i).lo (A.cells.band i) =
      Band.tail (trim P d) t (A.cells.band i) :=
    Band.tail_const (R := central A.cells) hi (A.cells.base i).lo_at ht
  unfold size rowCount
  rw [eq,eq,he]

theorem above_eq (hi : i ∈ A.cells.ids) (ht : (A.cells.base i).At t) :
    A.above i = (higher (trim P d) (A.cells.band i) t).card :=
  congrArg Finset.card (Band.higher_const (R := central A.cells) hi
    (A.cells.base i).lo_at ht)

theorem band_le (hi : i ∈ A.cells.ids) : 2^(A.cells.band i) ≤ d := by
  obtain ⟨x,_,hl,_⟩ := A.cells.occupied i hi
  exact hl.trans (trim_scale P A.scale x)

theorem heavy_mem (hi : i ∈ A.cells.ids) {x : P.carrier}
    (hw : 2^(A.cells.band i) ≤ r*P.weight x) :
    x ∈ heavy (trim P d) r (A.cells.band i) := by
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) (A.band_le hi)
  have hu : 2^(A.cells.band i) ≤ 2^(Nat.log 2 d) := Nat.pow_le_pow_right (by decide) hl
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change 2^(A.cells.band i) ≤ r * min (P.weight x) (2^(Nat.log 2 d))
  rcases le_total (P.weight x) (2^(Nat.log 2 d)) with h | h
  · rwa [min_eq_left h]
  rw [min_eq_right h]
  exact hu.trans (Nat.le_mul_of_pos_left _ A.cells.positive)

theorem moving_lt (hi : i ∈ A.cells.ids) {x : P.carrier} (hx : x ∈ (A.cells.base i).Q) :
    r*P.weight x < 2^(A.cells.band i) :=
  lt_of_not_ge fun h => disjoint_left.mp (A.cut i hi) hx (A.heavy_mem hi h)

theorem row_data (hi : i ∈ A.cells.ids) :
    ∃ X ⊆ (A.cells.base i).H, X.card = A.size i ∧ ∀ x ∈ X,
      2^(A.cells.band i) ≤ P.weight x ∧
      (P.weight x < 2*2^(A.cells.band i) ∨ d < 2*2^(A.cells.band i)) := by
  let j := A.cells.band i
  let V := Band.row (trim P d) (A.cells.base i).lo j
  refine ⟨V,?_,rfl,?_⟩
  · intro x hx
    obtain ⟨hx,hl,_⟩ := mem_filter.mp hx
    exact Band.tail_in_base (R := central A.cells) hi (A.cells.base i).lo_at
      (mem_filter.mpr ⟨hx,hl⟩)
  intro x hx
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hx
  refine ⟨hl.trans (trim_le P d x),?_⟩
  rw [mul_comm (2:ℕ),← pow_succ]
  rcases lt_or_ge d (2^(j+1)) with h | h
  · exact .inr h
  have hle := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  exact .inl (lt_of_not_ge (fun h' =>
    hu.not_ge (le_min h' (Nat.pow_le_pow_right (by decide) hle))))

theorem above_data (hi : i ∈ A.cells.ids) :
    ∃ X ⊆ (A.cells.base i).H, X.card = A.above i ∧
      ∀ x ∈ X, 2*2^(A.cells.band i) ≤ P.weight x := by
  refine ⟨_,(central A.cells).higher_subset hi (A.cells.base i).lo_at,rfl,?_⟩
  intro x hx
  rw [mul_comm (2:ℕ),← pow_succ]
  exact (mem_filter.mp hx).2.trans (trim_le P d x)

theorem above_top (h : d < 2 * 2^(A.cells.band i)) : A.above i = 0 := by
  rw [mul_comm (2:ℕ),← pow_succ] at h
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact h.not_ge ((mem_filter.mp hx).2.trans (trim_scale P A.scale x))

theorem cluster {α : Type} {V : Finset α} {lev : α → ℕ}
    (hi : i ∈ A.cells.ids) (hv : V.Nonempty)
    (ht : ∀ x ∈ V, (A.cells.base i).At (lev x))
    (he : ∀ x ∈ V, Best P d (lev x) (A.cells.band i)) :
    Cluster P d r V lev (A.cells.base i) (2^(A.cells.band i)) (A.size i) (A.above i) := by
  obtain ⟨x,hx⟩ := hv
  have hh := (he x hx).eligible
  have hm := A.size_eq hi (ht _ hx)
  refine ⟨⟨x,hx⟩,ht,by positivity,A.band_le hi,hm.symm ▸ hh.many A.scale,
    by rw [hm]; exact hh,A.row_data hi,A.above_data hi,fun h => A.above_top h,?_,
    fun _ h => A.moving_lt hi h⟩
  intro y hy u hu hw
  exact A.cells.persistent _ hi u (A.heavy_mem hi hw) _ (ht y hy) hu

theorem primary {V : Finset (Finset P.carrier)}
    (hi : i ∈ A.cells.ids) (hv : V.Nonempty)
    (ht : ∀ J ∈ V, (A.cells.base i).At J.card)
    (he : ∀ J ∈ V, Best P d J.card (A.cells.band i))
    (hcut : 800 ≤ κ * Real.sqrt r) :
    Primary P d r κ V (A.cells.base i) (2^(A.cells.band i)) (A.size i) (A.above i) := by
  refine ⟨A.cluster (lev := Finset.card) hi hv ht he,?_,?_⟩
  · intro J hJ
    rw [A.size_eq hi (ht J hJ),Nat.cast_pow,Nat.cast_ofNat]
    exact (he J hJ).light A.scale A.cells.positive hcut
  intro J hJ X hX D v hD heq hv' hw
  rw [A.size_eq hi (ht J hJ)]
  exact (he J hJ).maximal A.scale hX hD heq hv' hw

end Table

#print axioms actual_cells
#print axioms Table.moving_lt
#print axioms Table.cluster
#print axioms Table.primary
end SumsetModerate.Bands
