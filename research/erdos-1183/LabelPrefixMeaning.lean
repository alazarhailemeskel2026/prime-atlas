import LabelPrefixBase
import LabelPrefixThrough
import RealizedLabelsRecords
import LabelTreeClass

/-!
# Matching full and projected coordinates to the geometric estimates

The stage-type realization and the geometric table have different
codomains. Agreement of their slow and upper coordinates on the finite
interval identifies the equality tests exactly. In particular no
comparison of position numbers is made outside the word being read.
-/

set_option autoImplicit false
open Finset GeoLabel Erdos1183.CubicLabel
open scoped Classical
noncomputable section
namespace LabelPrefix

variable {L V U W X σ γ : Type} {N i : ℕ} {K : Keys L V N}
  {F : Family K W X} {S : Schedule} {M : Table σ γ} [Fintype σ]
  {up : ℝ → L → U}

variable [Fintype X]

namespace Family

def shape (F : Family K W X) (S : Schedule) (M : Table σ γ) (w : F.Record i) :=
  S.key F.origin F.stride (K.cube i) (M.letters F.origin F.stride) w

def top (F : Family K W X) (S : Schedule) (M : Table σ γ) (r : ℝ) (w : F.Record i) :=
  S.upperKey F.origin F.stride M r w

def packet (F : Family K W X) (S : Schedule) (M : Table σ γ) (B : ℕ) (w : F.Record i) :=
  S.record F.origin F.stride F.length (K.cube i) (M.letters F.origin F.stride)
    (M.classes F.origin F.stride F.length B) w

end Family

namespace Meaning
variable (H : Meaning K up S M) (F)
include H

theorem shape_eq {w v : F.Record i} {z t : ℕ} (hz : z < F.length w) (ht : t < F.length v) :
    F.value w z = F.value v t ↔ F.shape S M w z = F.shape S M v t := by
  have hw := F.inside w hz
  have hv := F.inside v ht
  rw [Family.value,Family.value,K.same _ _ _ hw hv,H.slow _ _ hw hv]
  rw [← RealizedLabels.stage_eq_raw (RealizedLabels.slow S M) K.Q
    (fun j => mesh (K.Q j)) i hw hv]
  exact RealizedLabels.stage_at S M K.Q (fun j => mesh (K.Q j))
    (K.cube i) (fun _ => rfl) (fun _ => rfl)
    F.origin F.stride w v z t hw hv

theorem top_eq (r : ℝ) {w v : F.Record i} {z t : ℕ}
    (hz : z < F.length w) (ht : t < F.length v) :
    up r (K.forget (F.value w z)) = up r (K.forget (F.value v t)) ↔
      F.top S M r w z = F.top S M r v t := by
  rw [Family.value,Family.value,K.drop,K.drop,H.high _ _ _ (F.inside w hz) (F.inside v ht),
    F.coordinate_eq,F.coordinate_eq,RealizedLabels.high_at S M F.origin F.stride r w z,
    RealizedLabels.high_at S M F.origin F.stride r v t]
  rfl

/-- Taking a packet determines every divisor and every full coordinate
on the two words. It also forces equality of lengths. -/
theorem of_packet {w v : F.Record i} {B : ℕ} (he : F.packet S M B w = F.packet S M B v) :
    F.length w = F.length v ∧
    (∀ z < F.length w, F.value w z = F.value v z) ∧
      ∀ j ∈ Icc 1 i, F.divisor w j = F.divisor v j := by
  obtain ⟨hl,hu⟩ := Prod.mk.inj he
  obtain ⟨hx,hr⟩ := Prod.mk.inj hu
  refine ⟨hl,?_,?_⟩
  · intro z hz
    have hz' : z < F.length v := by rwa [← hl]
    apply (H.shape_eq F hz hz').mpr
    have h := congrFun hx z
    simp only [if_pos hz,if_pos hz',Option.some.injEq] at h
    exact h
  · intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact congrFun (congrArg Prod.snd hr) (⟨u,hj₂⟩ : Fin i)

variable {D : W → Prop} {m : ℕ} {β : Type}

theorem through_full (c : V → β) (hc : Function.Injective c) {T : Finset β}
    (ht : T.card = 4) :
    ∃ Z : Finset (S.Full i (∀ j, M.first ≤ j → MatrixLabel.Letter σ)),
      Z.card ≤ 4 ∧ Sites.Through (fun w => w ∈ F.hits D i c T)
        F.length (F.shape S M) Z :=
  F.through ht (fun _ _ hz _ _ ht' h => (H.shape_eq F hz ht').mp (hc h))

theorem through_top {T : Finset (U ⊕ V)} (ht : T.card = 4) :
    ∃ Z : Finset (S.Projected M ((m:ℝ)^(0.8:ℝ))), Z.card ≤ 4 ∧
      Sites.Through (fun w => w ∈ F.hits D i (LabelTree.readClass up K.forget m i) T)
        F.length (F.top S M ((m:ℝ)^(0.8:ℝ))) Z :=
  F.through ht (fun _ _ hz _ _ ht' h => (H.top_eq F _ hz ht').mp
    (by rw [show (0.8:ℝ) = 0.80 by norm_num]; exact LabelTree.recover_upper up K.forget m i h))

#print axioms of_packet
#print axioms through_top
end Meaning
end LabelPrefix
