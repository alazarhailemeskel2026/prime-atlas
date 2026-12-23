import LabelPrefixMeaning
import LabelPrefixTemplate
import GeoLabelMatrixBudget
import GeoLabelProjection

/-!
# Encoding an interval record in geometric packets

A description carries the slow fields which are not already given by
the ordered key and its length. For example the segment needs its
original length and offset. Add these bits once per record, including
when four projected keys have many completions. All constants below
are uniform in the experiment interval and the number of witnesses.
-/

set_option autoImplicit false
open Finset GeoLabel Real
open scoped Classical
noncomputable section
namespace LabelPrefix

variable {L V U W X σ γ δ β : Type} {N i m : ℕ} {K : Keys L V N}
  {F : Family K W X} {S : Schedule} {M : Table σ γ} [Fintype σ]
  {up : ℝ → L → U} {c : ForcedWord.Config} {D : W → Prop} {tag : W → δ}

namespace Frame

def fixedRate (s : ℕ) : ℝ := 200 * (Table.rate s + 5590) + 40000 * 176 + 3080

def earlyRate (s : ℕ) (b : ℝ) : ℝ :=
  Schedule.projectionRate s (Table.rate s) b + 3080

variable [Fintype X]
variable (B : Frame F D tag c m) (H : Meaning K up S M)

include B H in
theorem count {b : ℝ} {T : Finset (F.Record i)} {U₀ : ℕ}
    (hT : ∀ w ∈ T, D (F.root w))
    (hp : Bits (fun w => w ∈ T) (F.packet S M U₀) b) :
    (T.card:ℝ) ≤ (2:ℝ)^(b+3080 * (m:ℝ)^(0.28:ℝ)) := by
  have ht : Bits (fun w => w ∈ T) (fun w => tag (F.root w)) (3080 * (m:ℝ)^(0.28:ℝ)) := by
    obtain ⟨n,hn,h⟩ := B.cost
    exact ⟨n,hn.precomp _ hT,h⟩
  have hj : Bits (fun w => w ∈ T) id (b+3080 * (m:ℝ)^(0.28:ℝ)) := by
    apply (hp.pair ht).determines
    intro w hw v hv he
    obtain ⟨hl,hz,hd⟩ := H.of_packet F (congrArg Prod.fst he)
    apply F.ext _ hz hd
    apply B.recover _ (hT _ hw) _ (hT _ hv) hl (congrArg Prod.snd he)
    intro z h
    have h' : z < F.length v := by rw [← hl]; exact h
    rw [← F.forget_value w h,← F.forget_value v h',hz z h]
  simpa using hj.card_image T (fun _ h => h)

variable {T : Finset (F.Record i)}

include B in
theorem ordinary_on (hT : ∀ w ∈ T, D (F.root w)) :
    ∀ w ∈ T, c.ordinary m (F.origin w) (F.stride w) (F.length w) :=
  fun _ hw => B.ordinary _ (hT _ hw)

include B in
theorem lengths (hm : 1 ≤ m) (hT : ∀ w ∈ T, D (F.root w)) :
    ∀ w ∈ T, F.length w ≤ m^2 :=
  fun w hw => (B.short _ (hT w hw)).trans
    (by rw [sq]; exact Nat.le_mul_of_pos_right _ hm)

include B in
theorem budget (h : RealizedLabels.Retained c S M) (hm : 2 ≤ m)
    (hT : ∀ w ∈ T, D (F.root w)) :
    MatrixBudget (fun w => w ∈ T) F.length (M.letters F.origin F.stride)
      (M.classes F.origin F.stride F.length (c.U m)) m (M.exponent (c.U m)) :=
  M.budget _ _ _ hm (h.table_ordinary _ _ _ (B.ordinary_on hT))
    (fun w hw => B.span _ (hT w hw))

include B H in
theorem full (ret : RealizedLabels.Retained c S M) (hm : 16 ≤ m) (hU : c.U m ≤ 2*m)
    (hs : Covers m) (hi : 2^i ≤ m)
    (g : V → β) (hg : Function.Injective g) {Q : Finset β} (hq : Q.card = 4) :
    ((F.hits D i g Q).card:ℝ) ≤
      (2:ℝ)^(fixedRate (Fintype.card σ) * (m:ℝ)^(0.28:ℝ)) := by
  have h₁ : 1 ≤ m := by omega
  let T := F.hits D i g Q
  have ht : ∀ w ∈ T, D (F.root w) := fun _ hw => F.hits_ok hw
  obtain ⟨Z,hZ,hz⟩ := H.through_full (D := D) (i := i) F g hg hq
  have hr := S.four_records F.origin F.stride F.length (K.cube i)
    (M.letters F.origin F.stride) (M.classes F.origin F.stride F.length (c.U m))
    hm hs (B.lengths h₁ ht) (ret.ordinary_family _ _ _ (B.ordinary_on ht))
    (B.budget ret (by omega) ht) (M.exponent_bound h₁ hU) (log_bound hi) Z hZ hz
  apply (B.count (U₀ := c.U m) H ht hr).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold fixedRate
  have ha : 0 ≤ Table.rate (Fintype.card σ) + 5590 := add_nonneg (Table.rate_nonneg _) (by norm_num)
  linarith only [tiny h₁ ha (by norm_num : (0:ℝ) ≤ 176*1)]

include B H in
theorem early (ret : RealizedLabels.Retained c S M) (hm : 16 ≤ m) (hU : c.U m ≤ 2*m)
    (hs : Covers m) {b : ℝ} (hM : M.Sized b)
    (hi : ((2^i:ℕ):ℝ) ≤ (m:ℝ)^(0.76:ℝ))
    (hv : ∑ l ∈ Icc 1 i, logb 2 (K.Q l) ≤ 770 * (2:ℝ)^i)
    {Q : Finset (U ⊕ V)} (hq : Q.card = 4) :
    ((F.hits D i (LabelTree.readClass up K.forget m i) Q).card:ℝ) ≤
      (2:ℝ)^(earlyRate (Fintype.card σ) b * (m:ℝ)^(0.8:ℝ)) := by
  have h₁ : 1 ≤ m := by omega
  let T' := F.hits D i (LabelTree.readClass up K.forget m i) Q
  have ht : ∀ w ∈ T', D (F.root w) := fun _ hw => F.hits_ok hw
  obtain ⟨Z,hZ,hz⟩ := H.through_top (D := D) (m := m) (i := i) F hq
  have hc : (K.cube i).volume ≤ 770 * (2:ℝ)^i := by
    change ∑ j : Fin i, logb 2 (K.slot i j) ≤ _
    rwa [K.slot_sum]
  have hr := S.four_projected F.origin F.stride F.length (K.cube i) M
    (M.classes F.origin F.stride F.length (c.U m))
    hm hs (B.lengths h₁ ht) (ret.ordinary_family _ _ _ (B.ordinary_on ht))
    (B.budget ret (by omega) ht) (Table.rate_nonneg _) (M.exponent_bound h₁ hU)
    hM (phase_bound h₁ hi) hc Z hZ hz
  apply (B.count (U₀ := c.U m) H ht hr).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hh : 1 ≤ (m:ℝ) := by exact_mod_cast h₁
  unfold earlyRate
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hh (by norm_num)) (by norm_num))

#print axioms count
#print axioms full
#print axioms early
end Frame
end LabelPrefix
