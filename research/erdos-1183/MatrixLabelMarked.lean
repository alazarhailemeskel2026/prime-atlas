import MatrixLabelLocal
import MatrixLabelMark
import MatrixLabelFuture
import MatrixLabelDyadic
import Mathlib.Data.Nat.Prime.Defs

/-!
# Saving at a marked scale

With the layout fixed, the signed error at the initial site is known and
can be absorbed into the intercept of each comparison. This keeps the
original marking tolerance. At a nonomitted anchor the remaining slope
multiplier is nonzero. Primality makes it injective on representatives.
-/

set_option autoImplicit false

namespace MatrixLabel
open Finset
noncomputable section

variable {σ ι : Type*} {k T : ℕ} {U : Sample σ → Prop}

theorem prime_cancel {Q : ℕ} (hp : Nat.Prime Q) {a b c : ℤ} (hc : c ≠ 0)
    (hlt : |c| < (Q : ℤ)) (ha : 0 ≤ a ∧ a < Q) (hb : 0 ≤ b ∧ b < Q)
    (h : c*a ≡ c*b [ZMOD (Q : ℤ)]) : a = b := by
  have hpos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have hsmall : c.natAbs < Q := by
    rw [← Int.natCast_natAbs,Int.ofNat_lt] at hlt
    exact hlt
  have hg : Int.gcd (Q : ℤ) c = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast]
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hsmall)).gcd_eq_one
  have he := Int.ModEq.cancel_left_div_gcd (show 0 < (Q : ℤ) by exact_mod_cast hp.pos) h
  rw [hg,Int.natCast_one,Int.ediv_one] at he
  exact (Int.emod_eq_of_lt ha.1 ha.2).symm.trans (he.eq.trans (Int.emod_eq_of_lt hb.1 hb.2))

def markedPrice (S : Scale) (s T : ℕ) : ℕ :=
  (2*S.width T+1)^2 * (2*S.tolerance+1)^s

namespace Sample
variable (S : Scale) (J : ι → ℤ) (first : ι)

private theorem transformed (M : Sample σ) {L : Layout ι σ} {X : σ → ℤ} (l : σ)
    (hl : M.layout S J = L) (hx : M.x S 0 = X) (w : ℤ × ℤ) :
    w.1*(X l + L.e l first) + (w.2 + J first*w.1)*M.h S l ≡
      w.1*M.x S (J first) l + w.2*M.h S l [ZMOD (S.Q : ℤ)] := by
  have h : X l + J first * M.h S l + L.e l first ≡ M.x S (J first) l [ZMOD (S.Q : ℤ)] := by
    rw [← hl,← hx,M.x_eq S (J first) l]
    exact (Int.mod_modEq _ _).symm
  rw [show w.1*(X l + L.e l first) + (w.2 + J first*w.1)*M.h S l =
    w.1*(X l + J first*M.h S l + L.e l first) + w.2*M.h S l by ring]
  exact (h.mul_left _).add_right _

variable [Fintype σ]

theorem marked_slope (hp : Nat.Prime S.Q) (hbig : (T+1)*S.width T < S.Q)
    (hJ : |J first| ≤ (T : ℤ)) (X : σ → ℤ) (hx : ∀ M, U M → M.x S 0 = X)
    (hw : ∀ M, U M → ∃ w, S.Witness T (M.x S (J first)) (M.h S) w ∧
      w.2 + J first*w.1 ≠ 0) (L : Layout ι σ) :
    Cost (fun M => U M ∧ M.layout S J = L) (fun M => M.h S)
      (markedPrice S (Fintype.card σ) T) := by
  let I := Icc (-(S.width T : ℤ)) (S.width T : ℤ)
  let K := Icc (-(S.tolerance : ℤ)) (S.tolerance : ℤ)
  have hI : (I ×ˢ I).card = (2*S.width T+1)^2 := by
    rw [card_product,sq,show I.card = 2*S.width T+1 by unfold I; rw [Int.card_Icc]; omega]
  have hK : K.card = 2*S.tolerance+1 := by unfold K; rw [Int.card_Icc]; omega
  let W (w : ℤ × ℤ) (M : Sample σ) :=
    S.Witness T (M.x S (J first)) (M.h S) w ∧ w.2 + J first*w.1 ≠ 0
  unfold markedPrice
  rw [← hI]
  apply Cost.alternatives (I ×ˢ I) W
  · intro M hM
    obtain ⟨w,h,hn⟩ := hw M hM.1
    exact ⟨w,mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp h.first),
      mem_Icc.mpr (abs_le.mp h.second)⟩,h,hn⟩
  intro w
  apply Cost.power
  intro l
  let Rel (e : ℤ) (M : Sample σ) :=
    w.1 * M.x S (J first) l + w.2 * M.h S l ≡ e [ZMOD (S.Q : ℤ)]
  rw [← hK,← Nat.mul_one K.card]
  apply Cost.alternatives K Rel
  · intro M hM
    obtain ⟨e,hb,he⟩ := hM.2.1.near l
    exact ⟨e,mem_Icc.mpr (abs_le.mp hb),he⟩
  intro e
  apply Cost.single
  intro M hM N hN
  have h₁ := (transformed S J first M l hM.1.1.2 (hx M hM.1.1.1) w).trans hM.2
  have h₂ := (transformed S J first N l hN.1.1.2 (hx N hN.1.1.1) w).trans hN.2
  have he := Int.ModEq.add_left_cancel' _ (h₁.trans h₂.symm)
  have hh := hM.1.2.1
  apply prime_cancel hp hM.1.2.2 _ (M.h_range S l) (N.h_range S l) he
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul]
  have hl := mul_le_mul hJ hh.first (abs_nonneg _) (Nat.cast_nonneg _)
  have ht : ((T : ℤ)+1)*S.width T < S.Q := by exact_mod_cast hbig
  linarith [hh.second]

/-- The canonical mark is part of the record. The anchor is any site that
this mark does not omit. -/
theorem marked_record (hp : Nat.Prime S.Q) (hbig : (T+1)*S.width T < S.Q)
    (hk : k ≤ T) (i first : Fin k) (hf : first.val = 0)
    (hv : ∀ M, U M → M.Valid) (X Z : σ → ℤ) (hx : ∀ M, U M → M.x S 0 = X)
    (hz : ∀ M, U M → M.z S 0 = Z)
    (hm : ∀ M, U M → S.mark T k (M.x S (offset i first)) (M.h S) ≠ none)
    (hn : ∀ M, U M → S.mark T k (M.x S (offset i first)) (M.h S) ≠ some (some i)) :
    Cost U (fun M => M.record S (offset i) first (S.mark T k))
      (localPrice (Fintype.card σ) k T (markedPrice S (Fintype.card σ) T)
        (S.F^2 * wavePrice (Fintype.card σ) k T (T+2))) := by
  have hJ (j : Fin k) : |offset i j| ≤ (T : ℤ) :=
    (offset_bound i j).trans (by exact_mod_cast hk)
  have hw (M : Sample σ) (hM : U M) :
      ∃ w, S.Witness T (M.x S (offset i first)) (M.h S) w ∧
        w.2 + offset i first*w.1 ≠ 0 := by
    obtain ⟨w,h,hw⟩ := S.active_witness i (hm M hM) (hn M hM)
    refine ⟨w,h,?_⟩
    simpa only [offset,hf,Int.natCast_zero,zero_sub,neg_mul,← sub_eq_add_neg] using hw
  simpa only [Fintype.card_fin] using record_cost_of_slope S (offset i) first
    (S.mark T k) hJ hv X Z hx hz (marked_slope S (offset i) first hp hbig (hJ first) X hx hw)

end Sample
#print axioms Sample.marked_slope
#print axioms Sample.marked_record

end
end MatrixLabel
