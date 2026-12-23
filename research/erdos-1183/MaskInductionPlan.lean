import MaskInductionSites
import MaskInductionRouting
import MaskBandFactors

/-!
# Constructing the schedule from the unmarked levels

The index of a product is recovered from the largest active weight at
its lower endpoint. Each product uses one longest progression. We may
pool every permitted assignment, since an upper bound needs coverage
and charges each identifier only once. The four cases are determined
by the progression length, step and moving length.
-/

set_option autoImplicit false
open Finset LevelProduct WeightedLevel PilotTransfer
open scoped Classical
noncomputable section

namespace MaskInduction

variable {H : Candidate} {d i k : ℕ} {B : Cells H d} {S : Finset ℕ}
    {R : Selection B S} {I : Window} {J : Finset H.carrier}
    {A : DefectSystem} {Λ : Finset ℕ} {c s : Scale} {E : Exceptions}
    {κ M : ℝ} {P : Profile} {T : Finset ℤ} {w : Signs}

def stage (c : Scale) (F : MaskInduction.Factor) (L n : ℕ) : Mode :=
  if c.threshold ≤ F.l ∧ (L:ℝ)^(0.06:ℝ) ≤ F.d then .padded
  else if (n:ℝ) < (L:ℝ)^(0.2:ℝ) then .discarded
  else if F.l < c.threshold then .recursive else .weighted

def Selection.index (R : Selection B S) (i : ℕ) :=
  max 1 (Nat.log 2 ((U H.carrier (R.cell i).lo).sup H.weight))

theorem Selection.index_eq (hi : i ∈ S) (ht : (R.cell i).At J.card)
    (hs : Site A Λ d P T w H J k) : R.index i = k := by
  have he := Band.top_const hi ht (R.cell i).lo_at hs.top
  rw [index,he.index,max_eq_right (le_trans (by decide) hs.big)]

/-- Pointwise data on all the retained ideals, with no selection or
    pooling requirement. -/
def Retained (A : DefectSystem) (Λ : Finset ℕ) (c : Scale) (d : ℕ)
    (P : Profile) (T : Finset ℤ) (E : Exceptions) (w : Signs) (H : Candidate) : Prop :=
  ∀ J ∈ E.kept H c.K w, ∃ k, Site A Λ d P T w H J k

structure Plan (Z : Schedule R) (A : DefectSystem) (Λ : Finset ℕ) (c : Scale)
    (κ : ℝ) (P : Profile) (T : Finset ℤ) (E : Exceptions) (w : Signs) : Prop where
  used : Z.ids ⊆ S
  covered : E.kept H c.K w ⊆ Z.ids.biUnion Z.ideals
  nonempty : ∀ i ∈ Z.ids, (Z.ideals i).Nonempty
  factors : ∀ i ∈ S, (Z.factor i).H = persistent H (R.cell i).H
  assigned : ∀ i ∈ Z.ids, ∀ K ∈ Z.ideals i,
    K ∈ WeightedPoset.ideals H.carrier ∧ Site A Λ d P T w H K (Z.index i) ∧
      Band.Sends R Z.factor c κ K (Z.index i) i
  mode : ∀ i, Z.mode i = stage c (Z.factor i) (Z.scale i) (Z.length i)


theorem Retained.plan (h : Retained A Λ c d P T E w H)
    (hb : B.Complete) (hr : Band.Full R) (hcut : 800 ≤ κ * Real.sqrt d) :
    ∃ Z : Schedule R, Plan Z A Λ c κ P T E w := by
  obtain ⟨p,hp⟩ := Band.factors R
  let D := fun i => (E.kept H c.K w).filter
    (fun K => Band.Sends R p c κ K (R.index i) i)
  let Z : Schedule R := {
    ids := S.filter fun i => (D i).Nonempty
    ideals := D
    index := R.index
    positive := fun _ => le_max_left _ _
    factor := p
    mode := fun i => stage c (p i) (2^R.index i)
      (WeightedPoset.mass H.weight (R.mobile i)+1) }
  refine ⟨Z,filter_subset _ _,?_,fun _ hi => (mem_filter.mp hi).2,hp,?_,?_⟩
  · intro J hJ
    obtain ⟨k,hs⟩ := h _ hJ
    have hK := (mem_filter.mp (mem_filter.mp hJ).1).2
    obtain ⟨i,hi,he⟩ := hr.cover hb hp hK hs.top hs.big hs.small hcut
    have hi' : J ∈ D i := mem_filter.mpr ⟨hJ,by
      rw [Selection.index_eq hi he.level hs]
      exact he⟩
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi,J,hi'⟩,hi'⟩
  · intro i hi J hJ
    have hi' : i ∈ S := (mem_filter.mp hi).1
    change J ∈ D i at hJ
    obtain ⟨hJ,he⟩ := mem_filter.mp hJ
    obtain ⟨k,hs⟩ := h _ hJ
    refine ⟨(mem_filter.mp (mem_filter.mp hJ).1).1,?_,he⟩
    change Site A Λ d P T w H J (R.index i)
    rwa [Selection.index_eq hi' he.level hs]
  intro i
  rw [Schedule.length,Z.grid_base]
  rfl

namespace Plan
variable {Z : Schedule R} (h : Plan Z A Λ c κ P T E w)
include h

theorem chosen (hi : i ∈ Z.ids) :
    Chosen H (R.bottom i) (R.top i) (R.cell i).H (R.mobile i) (Z.ideals i) := by
  refine ⟨R.factor (h.used hi),?_, h.nonempty _ hi, ?_⟩
  · intro K hK
    obtain ⟨h₁,_,h₂⟩ := h.assigned i hi K hK
    exact h₂.belongs h₁
  intro K hK
  exact Cell.H_active (h.assigned _ hi K hK).2.2.level

theorem pad (hi : i ∈ Z.ids) : (Z.scale i:ℝ)^(0.95:ℝ) ≤ R.pad i ∧
    R.pad i ≤ (Z.scale i)^2 := by
  obtain ⟨J,hJ⟩ := h.nonempty i hi
  obtain ⟨_,hs,he⟩ := h.assigned i hi J hJ
  exact he.pad hs.big


theorem terminal (hi : i ∈ Z.ids) (hm : Z.mode i ≠ .padded) :
    (R.choice i).isSome = true := by
  cases e : R.choice i with
  | some q => rfl
  | none =>
    obtain ⟨J,hJ⟩ := h.nonempty i hi
    obtain ⟨_,hs,he⟩ := h.assigned i hi J hJ
    obtain ⟨hl,_,hw⟩ := he.central h.factors (h.used hi) e
    have hd := Band.large_step hs.fit he.high hw
    exact (hm (by rw [h.mode,stage,if_pos ⟨hl,hd⟩])).elim

theorem paid (hi : i ∈ Z.ids) (hk : Calibrated A.θ c κ)
    (hl : c.threshold ≤ (Z.factor i).l) :
    Paid A.θ c 22 (Z.factor i) (projected (H := H) (R.cell i).H (Z.ideals i)).card
      (R.pad i) (R.above i) := by
  obtain ⟨I,hI⟩ := h.nonempty i hi
  have hn : (projected (H := H) (R.cell i).H (Z.ideals i)).card ≤ (Z.factor i).H.size := by
    rw [h.factors i (h.used hi)]
    exact (h.chosen hi).restricted.1
  exact Band.paid_pool (k := Z.index i) h.factors (h.used hi) hI
    (fun J hJ => ⟨(h.assigned i hi J hJ).1,(h.assigned i hi J hJ).2.2⟩) hk hl hn

theorem padded (hi : i ∈ Z.ids) (hm : Z.mode i = .padded)
    (hk : Calibrated A.θ c κ) (ha : H.Admissible I.l I.n (masked T A.b w))
    (ht : 0 ∈ T) (hb : I.n^200 ≤ A.R)
    (hs : Stability A.θ s) (hu : 0 ≤ M)
    (hc : CleanProgressions A Λ P c.K M)
    (hx : 12 * stepFactor A.θ s c M (reserve A.θ c 22) ≤ c.C) :
    Z.PaddedAt A.θ c P A.b T i := by
  have hm' : c.threshold ≤ (Z.factor i).l ∧
      (Z.scale i:ℝ)^(0.06:ℝ) ≤ (Z.factor i).d := by
    rw [h.mode,stage] at hm
    split at hm
    · assumption
    split at hm
    · contradiction
    split at hm <;> contradiction
  obtain ⟨hl,hd⟩ := hm'
  obtain ⟨hp,hq⟩ := h.pad hi
  obtain ⟨hn,hmul⟩ := (h.chosen hi).restricted
  obtain ⟨hcount,hhigh⟩ := h.paid hi hk hl
  refine ⟨(Real.rpow_le_rpow_of_exponent_le (Z.scale_large i).le (by norm_num)).trans hp,
    hq,_,s,M,reserve A.θ c 22,hn,hmul,hs,ht,hu,
    zero_le_one.trans (reserve_one _ _ _),hx,hcount,hhigh,?_⟩
  have he : (Z.grid i).pad = R.pad i := by
    change Z.padding i = R.pad i
    rw [Schedule.padding,if_pos hm]
  have hr : 0 < R.pad i :=
    Nat.cast_pos.mp ((Real.rpow_pos_of_pos (zero_lt_one.trans (Z.scale_large i)) _).trans_le hp)
  intro j hj
  rw [← he]
  exact (h.chosen hi).clean ha ht hb rfl rfl (he.trans_le hq) (by rwa [he])
    (fun J hJ => (h.assigned _ hi _ hJ).2.1) (h.factors _ (h.used hi)) hd hl hu hc hj


theorem valid (hk : Calibrated A.θ c κ) (ha : H.Admissible I.l I.n (masked T A.b w))
    (ht : 0 ∈ T) (hb : I.n^200 ≤ A.R)
    (hs : Stability A.θ s) (hu : 0 ≤ M)
    (hc : CleanProgressions A Λ P c.K M)
    (hx : 12 * stepFactor A.θ s c M (reserve A.θ c 22) ≤ c.C) :
    Z.Valid A.θ c P A.b T E w := by
  refine ⟨h.used,h.covered,h.nonempty,?_,fun i hi => h.factors _ (h.used hi),?_,?_,
    fun i hi J hJ => (h.assigned i hi J hJ).2.1.light,
    fun i hi J hJ => (h.assigned i hi J hJ).2.1.small,
    fun i hi J hJ => (h.assigned i hi J hJ).2.1.good,?_,
    fun _ hi hm => h.padded hi hm hk ha ht hb hs hu hc hx,?_,?_⟩
  · intro i hi J hJ
    obtain ⟨h₁,_,he⟩ := h.assigned i hi J hJ
    exact ⟨he.belongs h₁,he.level⟩
  · intro i hi
    obtain ⟨J,hJ⟩ := h.nonempty _ hi
    exact (h.assigned _ hi _ hJ).2.2.band
  · intro i hi
    obtain ⟨J,hJ⟩ := h.nonempty _ hi
    exact (h.assigned _ hi _ hJ).2.1.eligible
  · intro i hi hm
    refine ⟨?_,(h.pad hi).1.trans (Nat.cast_le.mpr (Nat.le_add_left _ _))⟩
    rw [h.mode,stage] at hm
    split at hm
    · contradiction
    split at hm
    · exact le_of_lt (by assumption)
    split at hm <;> contradiction
  · intro i hi hm
    have he := h.terminal hi (by simp [hm])
    rw [h.mode,stage] at hm
    split at hm
    · contradiction
    split at hm
    · contradiction
    rename_i hlen
    split at hm
    · exact ⟨⟨he,le_of_not_gt hlen⟩,by assumption⟩
    contradiction
  intro i hi hm
  have he := h.terminal hi (by simp [hm])
  obtain ⟨J,hJ⟩ := h.nonempty _ hi
  rw [h.mode,stage] at hm
  split at hm
  · contradiction
  rename_i hno
  split at hm
  · contradiction
  rename_i hlen
  split at hm
  · contradiction
  rename_i hlong
  have h₁ := le_of_not_gt hlong
  exact ⟨⟨he,le_of_not_gt hlen⟩,h₁,le_of_not_ge (fun h => hno ⟨h₁,h⟩),
    (h.assigned i hi J hJ).2.2.high⟩

end Plan
#print axioms Retained.plan
#print axioms Plan.paid
#print axioms Plan.padded
#print axioms Plan.valid
end MaskInduction
