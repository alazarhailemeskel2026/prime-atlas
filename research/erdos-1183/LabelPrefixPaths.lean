import LabelPrefixGroup
import LocalDeletionConclusion

/-!
# A path of residue pairs determines the full observation

Use the slot j+1 for j in Fin i. Start and step modulo Q^3 at each
slot determine every letter in order and each complementary divisor.
The injection counts all distinct working records even when many
witnesses give identical slow data. It applies equally to words and
segments, with no distinctness requirement here.
-/

set_option autoImplicit false
open Finset Erdos1183.CubicLabel LocalDeletion.Marker.Data
open scoped Classical
noncomputable section
namespace LabelPrefix

variable {L V W X : Type} {N : ℕ} {K : Keys L V N} {F : Family K W X}
  {i j : ℕ}

namespace Keys

variable (K)

def slot (i : ℕ) (s : Fin i) := K.Q (s.val + 1)

theorem slot_pos (s : Fin i) : 0 < K.slot i s := (K.valid _).pos

theorem slot_sum (i : ℕ) :
    ∑ s : Fin i, Real.logb 2 (K.slot i s) = ∑ l ∈ Icc 1 i, Real.logb 2 (K.Q l) := by
  apply sum_bij (fun s _ => s.val + 1)
  · intro s _
    exact mem_Icc.mpr ⟨Nat.succ_pos _,s.isLt⟩
  · intro s _ t _ e
    exact Fin.ext (Nat.succ.inj e)
  · intro l hl
    obtain ⟨hl₁,hl₂⟩ := mem_Icc.mp hl
    exact ⟨⟨l-1,by omega⟩,mem_univ _,by change l - 1 + 1 = l; omega⟩
  · intro s _
    rfl

end Keys

variable [Fintype X]

namespace Family
variable (F)

def paths (w : F.Record i) : Paths (K.slot i) :=
  fun s => (⟨F.origin w % (K.slot i s)^3,Nat.mod_lt _ (pow_pos (K.slot_pos s) _)⟩,
    ⟨F.stride w % (K.slot i s)^3,Nat.mod_lt _ (pow_pos (K.slot_pos s) _)⟩)

theorem residue {w v : F.Record i} (h : F.paths w = F.paths v) (hj : j ∈ Icc 1 i) :
    F.origin w ≡ F.origin v [MOD (K.Q j)^3] ∧
      F.stride w ≡ F.stride v [MOD (K.Q j)^3] := by
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have he := congrFun h ⟨s,hj₂⟩
  exact ⟨congrArg Fin.val (congrArg Prod.fst he), congrArg Fin.val (congrArg Prod.snd he)⟩

theorem paths_inj :
    Function.Injective (fun w : F.Record i => (F.root w,F.paths w)) := by
  intro w v he
  have hr : F.root w = F.root v := congrArg Prod.fst he
  have hc : F.paths w = F.paths v := congrArg Prod.snd he
  apply F.ext hr
  · intro z hz
    have ht : z < F.len (F.root v) := by rwa [← hr]
    apply (K.same _ _ _ (F.inside w hz) (F.inside v ht)).mpr
    constructor
    · exact (F.agrees _ _ hz).trans ((congrArg (fun a => F.letter a z) hr).trans
        (F.agrees _ _ ht).symm)
    · intro j hj
      obtain ⟨hx,hd⟩ := F.residue hc hj
      have h := hx.add (hd.mul_left z)
      exact Prod.ext (A_period (K.valid _).pos h) (T_period _ h)
  · intro j hj
    have h := (F.residue hc hj).2.of_dvd (dvd_pow_self _ (by decide : (3 : ℕ) ≠ 0))
    unfold divisor level common
    rw [Nat.gcd_comm (K.Q j),Nat.gcd_comm (K.Q j),h.gcd_eq]

theorem path_bits (i : ℕ) {C : ℝ}
    (hv : ∑ l ∈ Icc 1 i, Real.logb 2 (K.Q l) ≤ C * (2:ℝ)^i) :
    (Fintype.card (Paths (K.slot i)):ℝ) ≤ (2:ℝ)^(6*C*(2:ℝ)^i) := by
  rw [path_count K.slot_pos,K.slot_sum]
  exact bits_mono (by linarith)

#print axioms paths_inj
end Family

namespace Group
variable (G : Group F)

theorem fiber_count (i : ℕ) (a : F.Record j) {C : ℝ}
    (hv : ∑ l ∈ Icc 1 i, Real.logb 2 (K.Q l) ≤ C * (2:ℝ)^i) :
    (((G.R i).filter fun w => F.cut j w = a).card:ℝ) ≤ (2:ℝ)^(6*C*(2:ℝ)^i) := by
  let U := (G.R i).filter fun w => F.cut j w = a
  have hr (w) (hw : w ∈ U) : F.root w = F.root a :=
    (F.root_cut _ _).symm.trans (congrArg _ (mem_filter.mp hw).2)
  have hh : Set.InjOn (fun w : F.Record i => F.paths w) U := by
    intro u hu w hw h
    exact F.paths_inj (Prod.ext ((hr u hu).trans (hr w hw).symm) h)
  have hc := card_le_card_of_injOn (t := univ) _ (fun _ _ => mem_univ _) hh
  rw [card_univ] at hc
  exact (Nat.cast_le.mpr hc).trans (Family.path_bits i hv)

theorem through_count [Fintype W] (i : ℕ) (v : V) {C B : ℝ}
    (h : ((G.initial (K.forget v)).card : ℝ) ≤ (2:ℝ)^B)
    (hv : ∑ l ∈ Icc 1 i, Real.logb 2 (K.Q l) ≤ C * (2:ℝ)^i) :
    ((G.through i v).card:ℝ) ≤ (2:ℝ)^(B + 6*C*(2:ℝ)^i) := by
  let T := G.initial (K.forget v) ×ˢ (univ : Finset (Paths (K.slot i)))
  have hc : (G.through i v).card ≤ T.card :=
    card_le_card_of_injOn _ (fun _ hw => mem_product.mpr
      ⟨G.root_initial hw,mem_univ _⟩) F.paths_inj.injOn
  unfold T at hc
  rw [card_product,card_univ] at hc
  have h₁ := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_mul] at h₁
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact h₁.trans (mul_le_mul h (Family.path_bits i hv) (Nat.cast_nonneg _) (by positivity))

#print axioms fiber_count
#print axioms through_count
end Group
end LabelPrefix
