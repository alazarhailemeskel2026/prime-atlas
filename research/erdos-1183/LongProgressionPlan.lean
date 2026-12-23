import MaskInductionSites
import MaskBandPadding
import MaskBandFactors

/-!
# Top-band schedules for a specified progression

Use only terminal cells of the heaviest occupied dyadic band.
The decision to recurse depends on the moving interval alone.
No selection is made on the basis of a pilot sample in a subwindow.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction WeightedLevel LevelProduct
open scoped Classical
noncomputable section
namespace LongProgression

variable {H : Candidate} {i j k d : ℕ} {B : Cells H 1} {S : Finset ℕ}
    {R : Selection B S} {I : Window} {J : Finset H.carrier}
    {Y : Finset (Finset H.carrier)} {θ : Params}
    {P : Profile} {T : Finset ℤ} {a : ℤ} {b : Bool} {w : Signs}

structure Kept (H : Candidate) (J : Finset H.carrier) (j : ℕ)
    (θ : Params) (T : Finset ℤ) (a : ℤ) (k d : ℕ) (P : Profile) (b : Bool)
    (w : Signs) : Prop where
  top : Band.Top H J.card j
  big : 200 ≤ j
  heavy : d^25 ≤ largest H J
  eligible : ((2^j:ℕ):ℝ)^(-0.001:ℝ) ≤ progCost θ k T.card
  mask : (T.card:ℝ) ≤ ((2^j:ℕ):ℝ)^(0.0005:ℝ)
  small : (LevelProduct.J (U H.carrier J.card):ℝ) ≤ ((2^j:ℕ):ℝ)^(0.0005:ℝ)
  good : GoodSite P T b w a (center H J) (2^j)

theorem Kept.end_upper (h : Kept H J j θ T a k d P b w) :
    largest H J < 2*2^j := by
  rw [mul_comm,← pow_succ]
  unfold largest
  rw [← h.top.index]
  exact Nat.lt_pow_succ_log_self (by decide) _

def stage (L n : ℕ) : Mode :=
  if (n:ℝ) < (L:ℝ)^(0.2:ℝ) then .discarded else .recursive

structure Plan (Z : Schedule R) (Y : Finset (Finset H.carrier))
    (θ : Params) (T : Finset ℤ) (a : ℤ) (k d : ℕ) (P : Profile)
    (b : Bool) (w : Signs) : Prop where
  used : Z.ids ⊆ S
  covered : Y ⊆ Z.ids.biUnion Z.ideals
  nonempty : ∀ i ∈ Z.ids, (Z.ideals i).Nonempty
  actual : ∀ i ∈ S, (Z.factor i).H = persistent H (R.cell i).H
  terminal : ∀ i ∈ Z.ids, (R.choice i).isSome = true
  band : ∀ i ∈ Z.ids, Z.index i = R.band i
  assigned : ∀ i ∈ Z.ids, ∀ K ∈ Z.ideals i,
    K ∈ WeightedPoset.ideals H.carrier ∧ (R.cell i).At K.card ∧
      Kept H K (Z.index i) θ T a k d P b w
  mode : ∀ i, Z.mode i = stage (Z.scale i) (Z.length i)

theorem plan (hy : Y ⊆ WeightedPoset.ideals H.carrier)
    (h : ∀ J ∈ Y, ∃ j, Kept H J j θ T a k d P b w)
    (hb : B.Complete) (hr : Band.Full R) :
    ∃ Z : Schedule R, Plan Z Y θ T a k d P b w := by
  obtain ⟨p,hp⟩ := Band.factors R
  let D := fun i => Y.filter (fun K => (R.choice i).isSome = true ∧
    (R.cell i).At K.card ∧ Kept H K (R.band i) θ T a k d P b w)
  let f := fun i => max 1 (R.band i)
  let Z : Schedule R := {
    ids := S.filter fun i => (D i).Nonempty
    ideals := D
    index := f
    positive := fun _ => le_max_left _ _
    factor := p
    mode := fun i => stage (2^f i)
      (WeightedPoset.mass H.weight (R.mobile i)+1) }
  have he (i : ℕ) (hi : i ∈ Z.ids) :
      (R.choice i).isSome = true ∧ Z.index i = R.band i := by
    obtain ⟨K,hK⟩ : (D i).Nonempty := (mem_filter.mp hi).2
    obtain ⟨_,ht,_,hk⟩ := mem_filter.mp hK
    exact ⟨ht,max_eq_right (le_trans (by decide) hk.big)⟩
  refine ⟨Z,filter_subset _ _,?_,fun _ hi => (mem_filter.mp hi).2,hp,
    fun i hi => (he i hi).1,fun i hi => (he i hi).2,?_,?_⟩
  · intro J hJ
    obtain ⟨j,hs⟩ := h _ hJ
    obtain ⟨i,hi,hq,ht,hj⟩ := hr.leaf hb (card_le_univ J) hs.top.1
    have hi' : J ∈ D i := mem_filter.mpr ⟨hJ,hq,ht,by rwa [hj]⟩
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,J,hi'⟩,hi'⟩
  · intro i hi J hJ
    change J ∈ D i at hJ
    obtain ⟨hy',_,hat,hk⟩ := mem_filter.mp hJ
    rw [(he i hi).2]
    exact ⟨hy hy',hat,hk⟩
  intro i
  rw [Schedule.length,Z.grid_base]
  rfl

namespace Plan
variable {Z : Schedule R} (h : Plan Z Y θ T a k d P b w)
include h

theorem chosen (hi : i ∈ Z.ids) :
    Chosen H (R.bottom i) (R.top i) (R.cell i).H (R.mobile i) (Z.ideals i) := by
  refine ⟨R.factor (h.used hi),?_,h.nonempty _ hi,?_⟩
  · intro K hK
    obtain ⟨h₁,h₂,_⟩ := h.assigned i hi K hK
    simp only [Selection.bottom,Selection.top,h.terminal i hi,if_true]
    exact Cell.ideal_hull h₂ h₁
  intro K hK
  exact Cell.H_active (h.assigned _ hi K hK).2.1

theorem recursing (hi : i ∈ Z.ids) (hm : Z.mode i = .recursive) :
    Z.UnpaddedAt i := by
  refine ⟨h.terminal i hi,le_of_not_gt ?_⟩
  intro he
  rw [h.mode,stage,if_pos he] at hm
  contradiction

theorem pad (i : ℕ) : Z.padding i = 1 := by
  unfold Schedule.padding
  rw [h.mode,stage]
  split <;> rfl

theorem geometry {c : Scale} (hc : 6 ≤ c.C) :
    R.Geometry (Z.family .recursive) c := by
  have hp (i : ℕ) (hi : i ∈ (Z.family .recursive).ids) :
      i ∈ Z.ids ∧ Z.mode i = .recursive := mem_filter.mp hi
  have hq (i : ℕ) (hi : i ∈ (Z.family .recursive).ids) : Z.UnpaddedAt i :=
    h.recursing (hp i hi).1 (hp i hi).2
  refine ⟨fun i hi => h.used (hp i hi).1, fun i hi => (hq i hi).1,
    fun i hi => h.actual i (h.used (hp i hi).1), ?_, ?_, ?_, ?_⟩
  · intro i hi
    change (Z.grid i).base = _
    rw [Z.grid_base]
    simp only [Selection.bottom, Selection.mobile, (hq i hi).1, if_true]
    rfl
  · intro i hi
    have h₁ := (hq i hi).nonempty
    simpa only [Selection.mobile, (hq i hi).1, if_true] using h₁
  · intro i hi
    have hs : (Z.grid i).used (Z.slots i) := Grid.uses rfl _
    apply hs.cover _ hc
    have h₁ : Z.padding i = 1 := h.pad i
    change Z.padding i ≤ (Z.grid i).base.n
    rw [h₁]
    exact (Z.grid i).positive
  intro i hi j _
  exact (Z.grid i).length_pos

end Plan

#print axioms plan
#print axioms Plan.chosen
#print axioms Plan.geometry
end LongProgression
