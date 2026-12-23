import LabelPrefixFrame
import LabelPrefixDescriptions
import LabelPrefixMonitor
import LabelTreeGroup
import MonitorListsStep

/-!
# From the geometric estimates to the stage monitor

Before any signs are drawn, the complete ordered records supply both
four-site counts and the anchor volume. The four upper classes use the
coarse projection only at early stages. All multiplicities from class
and segment fields were already included in the description costs.
-/

set_option autoImplicit false
open Finset Real GeoLabel LabelTree LocalDeletion.Marker.Data
open scoped Classical
noncomputable section
namespace LabelPrefix

def limit (C : ℝ) (m : ℕ) := ⌊(2:ℝ)^(C * (m:ℝ)^(0.8:ℝ))⌋₊

theorem lim_bound (C : ℝ) (m : ℕ) :
    (limit C m : ℝ) ≤ (2:ℝ)^(C * (m:ℝ)^(0.8:ℝ)) :=
  Nat.floor_le (by positivity)

variable {L V U W X σ γ δ β : Type} {N i m : ℕ} {K : Keys L V N}
  {F : Family K W X} {S : Schedule} {M : Table σ γ} [Fintype σ]
  {up : ℝ → L → U} {c : ForcedWord.Config} {D : W → Prop} {tag : W → δ}
  {C b : ℝ} [Fintype X]

namespace Frame

theorem fixed_nonneg (s : ℕ) : 0 ≤ fixedRate s := by
  have := Table.rate_nonneg s
  unfold fixedRate
  positivity

variable (B : Frame F D tag c m) (H : Meaning K up S M)
  (ret : RealizedLabels.Retained c S M) (hm : 16 ≤ m) (hU : c.U m ≤ 2*m)
  (hs : Covers m) (hi : 2^i ≤ m) (hc : fixedRate (Fintype.card σ) ≤ C)

include B H ret hm hU hs hi hc in
theorem full_bound (g : V → β) (hg : Function.Injective g) {Q : Finset β} (hq : Q.card = 4)
    {e : ℝ} (he : 0.28 ≤ e) :
    ((F.hits D i g Q).card:ℝ) ≤ (2:ℝ)^(C * (m:ℝ)^e) := by
  refine (B.full H ret hm hU hs hi g hg hq).trans ?_
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have h₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  exact mul_le_mul hc (rpow_le_rpow_of_exponent_le h₁ he) (by positivity)
    ((fixed_nonneg _).trans hc)

include B H ret hm hU hs hi hc in
theorem read_bound (hM : M.Sized b)
    (hb : earlyRate (Fintype.card σ) b ≤ C)
    (hv : ∑ l ∈ Icc 1 i, logb 2 (K.Q l) ≤ 770 * (2:ℝ)^i)
    {Q : Finset (U ⊕ V)} (hq : Q.card = 4) :
    ((F.hits D i (readClass up K.forget m i) Q).card:ℝ) ≤
      (2:ℝ)^(C * (m:ℝ)^(0.8:ℝ)) := by
  by_cases h : ((2^i:ℕ):ℝ) ≤ (m:ℝ)^(0.76:ℝ)
  · exact (B.early H ret hm hU hs hM h hv hq).trans
      (rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hb (by positivity)))
  · exact B.full_bound H ret hm hU hs hi hc _
      (fun _ _ e => (late_class up K.forget m i h _ _).mp e) hq (e := 0.8) (by norm_num)

#print axioms full_bound
#print axioms read_bound
end Frame

namespace Group

variable (G : Group F)

theorem volume_bound [Fintype W] {A : ℝ} (h₀ : ∀ u, ((G.initial u).card:ℝ) ≤ (2:ℝ)^(A*m))
    (hi : 2^i ≤ m) (hv : ∑ l ∈ Icc 1 i, logb 2 (K.Q l) ≤ 770 * (2:ℝ)^i)
    (hC : A + 4620 ≤ C) (v : V) :
    ((G.through i v).card:ℝ) ≤ MonitorLists.volume C m := by
  refine (G.through_count i v (h₀ _) hv).trans ?_
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have h : (2:ℝ)^i ≤ m := by exact_mod_cast hi
  linarith only [h,mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg m)]

variable (B : Frame F G.select tag c m) (H : Meaning K up S M)
  (ret : RealizedLabels.Retained c S M) (hm : 16 ≤ m) (hU : c.U m ≤ 2*m)
  (hs : Covers m) (hi : 2^i ≤ m) (hc : Frame.fixedRate (Fintype.card σ) ≤ C)
  (hM : M.Sized b) (hb : Frame.earlyRate (Fintype.card σ) b ≤ C)
  (hv : ∑ l ∈ Icc 1 i, logb 2 (K.Q l) ≤ 770 * (2:ℝ)^i)

include B H ret hm hU hs hi hc hM hb hv in
theorem classes : G.Four (readClass up K.forget m i) i (limit C m) := by
  intro T hT
  apply Nat.le_floor
  exact (Nat.cast_le.mpr (card_le_card (G.hits_sub _ _ _))).trans
    (B.read_bound H ret hm hU hs hi hc hM hb hv hT)

include B H ret hm hU hs hi hc in
theorem full (Q : Finset V) (hq : Q.card = 4) :
    (((G.R i).filter (fun w => Q ⊆ G.anchor w)).card:ℝ) ≤ MonitorLists.fourCount C m := by
  exact (Nat.cast_le.mpr (card_le_card (G.full_sub _ _))).trans
    (B.full_bound H ret hm hU hs hi hc id Function.injective_id hq (e := 0.30) (by norm_num))

include B H ret hm hU hs hi hc hM hb hv in
theorem fixed [Fintype W] [LinearOrder V]
    (R : Realization (levels (fun r v => up r (K.forget v))))
    (hu : StageRaw.Nested up) (hg : Confined G up m) (hd : LabelTree.Distinct G up m)
    {A : ℝ} (h₀ : ∀ u, ((G.initial u).card:ℝ) ≤ (2:ℝ)^(A*m))
    (hC : A + 4620 ≤ C) :
    MonitorLists.Fixed G R.p i m C (readClass up K.forget m i) (limit C m) where
  short := B.short
  classes := G.classes B H ret hm hU hs hi hc hM hb hv
  distinct _ hw := hd.read_inj hw
  lim_bound := lim_bound _ _
  volume_bound := G.volume_bound h₀ hi hv hC
  full := G.full B H ret hm hU hs hi hc
  block _ hw := R.record_block hu hg hw
  sep := R.class_test hu (by omega) _

#print axioms volume_bound
#print axioms classes
#print axioms full
#print axioms fixed
end Group
end LabelPrefix
