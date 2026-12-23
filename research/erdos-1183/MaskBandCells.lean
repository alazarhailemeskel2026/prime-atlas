import MaskBandRows
import MaskInductionStep

/-!
# Band data on selected cells

Completeness of the enumeration gives the terminal identifier at
every occupied band and level. The entire upper tail belongs to
the base persistent set, hence is constant throughout the base
cell and every leaf. This proves consistency of both the largest
scale and the test distinguishing the two starting cases.

The atoms outside the base persistent set are light. The K-th
largest band controls the progression step for any selected leaf
at the given level.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel LevelProduct
open scoped Classical
noncomputable section

namespace MaskInduction.Band

variable {H : Candidate} {t u j k d i j₀ : ℕ} {κ : ℝ}
    {B : Cells H d} {S : Finset ℕ} {R : Selection B S}
    {F : MaskInduction.Factor} {p : ℕ → MaskInduction.Factor} {c : Scale}

/-- The enumeration in complete_selection includes every option. -/
def Full (R : Selection B S) : Prop :=
  ∀ a ∈ B.ids, ∀ q ∈ B.options a, ∃ i ∈ S, R.parent i = a ∧ R.choice i = q

theorem Full.leaf (hr : Full R) (hb : B.Complete) (ht : t ≤ Fintype.card H.carrier)
    (hj : Occupied H j (U H.carrier t)) :
    ∃ i ∈ S, (R.choice i).isSome = true ∧ (R.cell i).At t ∧ R.band i = j := by
  obtain ⟨a,⟨ha,hj,hat⟩,_⟩ := hb j t ht hj
  obtain ⟨q,hq,hqt⟩ := (B.partition a ha).covers t hat
  have ho : some q ∈ B.options a := mem_insert_of_mem (mem_image_of_mem _ hq)
  obtain ⟨i,hi,hpa,hc⟩ := hr a ha (some q) ho
  refine ⟨i,hi,by rw [hc]; rfl,?_,?_⟩
  · simpa only [Selection.cell,hc] using hqt
  rw [Selection.band,hpa,hj]

theorem tail_in_base (hi : i ∈ S) (ht : (R.cell i).At t) :
    tail H t (R.band i) ⊆ (B.base (R.parent i)).H := by
  intro x hx
  obtain ⟨hx,hw⟩ := mem_filter.mp hx
  exact B.persistent _ (R.belongs _ hi) x
    (mem_filter.mpr ⟨mem_univ _, hw.trans (Nat.le_mul_of_pos_left _ B.positive)⟩)
    _ ((R.inside hi).at_parent ht) hx

theorem tail_in_cell (hi : i ∈ S) (ht : (R.cell i).At t) :
    tail H t (R.band i) ⊆ (R.cell i).H :=
  (tail_in_base hi ht).trans (R.inside hi).persistent

theorem extra_light (hi : i ∈ S) (ht : (R.cell i).At t) :
    (R.cell i).H \ (B.base (R.parent i)).H ⊆ lightAtoms H t d (R.band i) := by
  intro x hx
  obtain ⟨hx,hno⟩ := mem_sdiff.mp hx
  have ha := Cell.H_active ht hx
  exact mem_filter.mpr ⟨ha,lt_of_not_ge (fun hw =>
    hno (B.persistent _ (R.belongs _ hi) x (mem_filter.mpr ⟨mem_univ _,hw⟩)
      _ ((R.inside hi).at_parent ht) ha))⟩

theorem free_mass (hi : i ∈ S) (ht : (R.cell i).At t)
    (hl : Light H t d κ (R.band i)) :
    (WeightedPoset.mass H.weight (Free (R.cell i).H (B.base (R.parent i)).H) : ℝ) ≤
      κ * (2:ℝ)^(R.band i) * count H t (R.band i) := by
  refine le_trans (Nat.cast_le.mpr (WeightedPoset.mass_mono H.weight ?_)) hl
  intro x hx
  exact extra_light hi ht (mem_sdiff.mpr ⟨(mem_Free.mp hx).1,free_not_mem hx⟩)

/-- On all levels of an initial cell every tail starting at or above
its band is fixed. This includes comparisons between different leaves. -/
theorem base_tail_const {a : ℕ} (ha : a ∈ B.ids) (ht : (B.base a).At t)
    (hu : (B.base a).At u) (hj : B.band a ≤ j) : tail H t j = tail H u j := by
  have aux {s r : ℕ} (hs : (B.base a).At s) (hr : (B.base a).At r) :
      tail H s j ⊆ tail H r j := by
    intro x hx
    obtain ⟨hx,hw⟩ := mem_filter.mp hx
    have hh : x ∈ heavy H d (B.band a) :=
      mem_filter.mpr ⟨mem_univ _,(Nat.pow_le_pow_right (by decide) hj).trans
        (hw.trans (Nat.le_mul_of_pos_left _ B.positive))⟩
    exact mem_filter.mpr ⟨Cell.H_active hr (B.persistent _ ha x hh _ hs hx),hw⟩
  exact Subset.antisymm (aux ht hu) (aux hu ht)

theorem tail_const (hi : i ∈ S) (ht : (R.cell i).At t) (hu : (R.cell i).At u) :
    tail H t (R.band i) = tail H u (R.band i) :=
  base_tail_const (R.belongs _ hi) ((R.inside hi).at_parent ht)
    ((R.inside hi).at_parent hu) le_rfl

theorem higher_const (hi : i ∈ S) (ht : (R.cell i).At t) (hu : (R.cell i).At u) :
    higher H (R.band i) t = higher H (R.band i) u :=
  base_tail_const (R.belongs _ hi) ((R.inside hi).at_parent ht)
    ((R.inside hi).at_parent hu) (Nat.le_succ _)

theorem count_const (hi : i ∈ S) (ht : (R.cell i).At t) (hu : (R.cell i).At u) :
    count H t (R.band i) = count H u (R.band i) :=
  congrArg Finset.card (tail_const hi ht hu)

theorem base_top_const {a : ℕ} (ha : a ∈ B.ids) (ht : (B.base a).At t)
    (hu : (B.base a).At u) (hk : Top H t k) : Top H u k := by
  have hj : B.band a ≤ k := by
    obtain ⟨x,hx,hw⟩ := B.occupied a ha
    exact hk.maximal ⟨x,Cell.H_active ht hx,hw⟩
  obtain ⟨x,hx,hlo,hup⟩ := hk.1
  have hm : x ∈ tail H u k := by
    rw [← base_tail_const ha ht hu hj]
    exact mem_filter.mpr ⟨hx,hlo⟩
  have he : higher H k t = higher H k u :=
    base_tail_const ha ht hu (hj.trans (Nat.le_succ _))
  exact ⟨⟨x,(mem_filter.mp hm).1,hlo,hup⟩,he ▸ hk.2⟩

theorem top_const (hi : i ∈ S) (ht : (R.cell i).At t) (hu : (R.cell i).At u)
    (hk : Top H t k) : Top H u k :=
  base_top_const (R.belongs _ hi) ((R.inside hi).at_parent ht)
    ((R.inside hi).at_parent hu) hk

theorem Top.index (h : Top H t k) : Nat.log 2 ((U H.carrier t).sup H.weight) = k := by
  obtain ⟨x,hx,_⟩ := h.1
  have h' := top_of_sup (H := H) (t := t) ⟨x,hx⟩
  exact le_antisymm (h.maximal h'.1) (h'.maximal h.1)

theorem cell_size (ha : F.H = persistent H (R.cell i).H) :
    (R.cell i).H.card + 1 ≤ F.z ∧ F.z ≤ J (R.cell i).H := by
  rw [MaskInduction.Factor.z,ha,supp_persistent]
  exact supportZ_bounds H.weight H.positive _

theorem count_lt_z (hi : i ∈ S) (ht : (R.cell i).At t)
    (ha : F.H = persistent H (R.cell i).H) : count H t (R.band i) < F.z :=
  Nat.lt_of_le_of_lt (card_le_card (tail_in_cell hi ht)) (cell_size ha).1

theorem z_le_active (ht : (R.cell i).At t) (ha : F.H = persistent H (R.cell i).H) :
    F.z ≤ J (U H.carrier t) :=
  (cell_size ha).2.trans (J_mono (Cell.H_active ht))

theorem First.step (h : First H t c.K j₀) (ht : (R.cell i).At t)
    (ha : F.H = persistent H (R.cell i).H) (hl : c.threshold ≤ F.l) :
    F.d ≤ 2 * 2^j₀ * F.z := by
  apply F.step_le (g := 2^j₀) (by positivity) _ hl
  rw [ha]
  let W := (univ : Finset ↥(R.cell i).H).filter fun x => 2*2^j₀ ≤ H.weight x.val
  change W.card < c.K
  rw [← spread_card W]
  refine lt_of_le_of_lt (card_le_card ?_) h.2
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_spread.mp hx
  have hw : 2*2^j₀ ≤ H.weight x := (mem_filter.mp hx').2
  rw [mul_comm] at hw
  exact mem_filter.mpr ⟨Cell.H_active ht hx, by rwa [pow_succ]⟩

theorem Stop.step (h : Stop R p c κ t k i j₀)
    (ha : (p i).H = persistent H (R.cell i).H) (hl : c.threshold ≤ (p i).l) :
    (p i).d ≤ 2 * 2^j₀ * (p i).z := h.first.step h.level ha hl

#print axioms Full.leaf
#print axioms free_mass
#print axioms base_tail_const
#print axioms base_top_const
#print axioms Stop.step
end MaskInduction.Band
