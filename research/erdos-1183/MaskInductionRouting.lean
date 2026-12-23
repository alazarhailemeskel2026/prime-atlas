import MaskInductionPads
import MaskInductionCentral
import MaskBandSelect
import MaskBandCutoff

/-!
# Routing a level to its terminal or central product

Use a single identifier for each product. For a critical class already
contained in the initial persistent set, send central choices back to
that initial product and keep only noncentral choices in the terminal
one. The top scale is constant along every used product. The early
stop and the critical restriction cannot occur on the same leaf.
-/

set_option autoImplicit false
open Finset PilotTransfer LevelProduct WeightedLevel
open scoped Classical
noncomputable section

namespace MaskInduction.Band

variable {H : Candidate} {d t i j q k j₀ : ℕ} {B : Cells H d} {S : Finset ℕ}
    {R : Selection B S} {p : ℕ → MaskInduction.Factor} {I : Finset H.carrier}
    {c : Scale} {θ : Params} {κ : ℝ} {D : Finset (Finset H.carrier)}

def Splits (R : Selection B S) (p : ℕ → MaskInduction.Factor)
    (c : Scale) (t i : ℕ) :=
  c.K ≤ count H t (R.band i) ∧ Critical c (p i) ∧ 2^R.band i ≤ d*(p i).d

theorem Splits.step (h : Splits R p c t i) (hs : Stop R p c κ t k i j₀) :
    (p i).d < 2^(R.band i+1) := by
  rcases hs.cases with he|hl
  · exact (he.2.2.1.not_ge h.1).elim
  exact (hl.2.2 h.2.1).1

def Sends (R : Selection B S) (p : ℕ → MaskInduction.Factor)
    (c : Scale) (κ : ℝ) (I : Finset H.carrier) (k i : ℕ) :=
  (∃ j₀, Stop R p c κ I.card k i j₀ ∧
    (Splits R p c I.card i → I ∉ (B.base (R.parent i)).central)) ∨
  (∃ q j₀, Stop R p c κ I.card k q j₀ ∧ Splits R p c I.card q ∧
    R.parent i = R.parent q ∧ R.choice i = none ∧ I ∈ (B.base (R.parent i)).central)

theorem Full.cover (h : Full R) (hb : B.Complete)
    (ha : ∀ i ∈ S, (p i).H = persistent H (R.cell i).H)
    (hK : c.K ≤ (U H.carrier I.card).card) (ht : Top H I.card k)
    (hk : 200 ≤ k)
    (hs : (LevelProduct.J (U H.carrier I.card):ℝ) ≤ ((2^k:ℕ):ℝ)^(0.0005:ℝ))
    (hcut : 800 ≤ κ * Real.sqrt d) : ∃ i ∈ S, Sends R p c κ I k i := by
  obtain ⟨i,j₀,hi⟩ := select hb h ha I.card_le_univ hK ht hk hs hcut
  by_cases hm : Splits R p c I.card i ∧ I ∈ (B.base (R.parent i)).central
  · obtain ⟨q,hq,he,hc⟩ := h _ (R.belongs _ hi.mem) none (mem_insert_self _ _)
    exact ⟨q,hq,.inr ⟨i,j₀,hi,hm.1,he,hc,by rw [he]; exact hm.2⟩⟩
  exact ⟨i,hi.mem,.inl ⟨j₀,hi,fun hs hc => hm ⟨hs,hc⟩⟩⟩

namespace Sends
variable (h : Sends R p c κ I k i)
include h

theorem level : (R.cell i).At I.card := by
  rcases h with ⟨_,hs,_⟩ | ⟨q,_,hs,_,he,hc,_⟩
  · exact hs.level
  simp only [Selection.cell,hc,he]
  exact (R.inside hs.mem).at_parent hs.level

theorem belongs (hI : I ∈ WeightedPoset.ideals H.carrier) :
    I ∈ interval (R.bottom i) (R.top i) := by
  rcases h with ⟨_,hs,_⟩ | ⟨q,_,_,_,_,hc,hI⟩
  · simp only [Selection.bottom, Selection.top,hs.terminal,if_true]
    exact Cell.ideal_hull hs.level hI
  simp only [Selection.bottom, Selection.top,Selection.cell,hc,Option.isSome_none,
    Bool.false_eq_true,if_false]
  exact hI

theorem band : R.band i ≤ k := by
  rcases h with ⟨_,hs,_⟩ | ⟨q,_,hs,_,he,_⟩
  · exact hs.band
  rw [Selection.band,he]
  exact hs.band

theorem high : ((2^k:ℕ):ℝ)^(0.96:ℝ) ≤ (2:ℝ)^R.band i := by
  rcases h with ⟨_,hs,_⟩ | ⟨q,_,hs,_,he,_⟩
  · exact hs.high
  rw [Selection.band,he]
  exact hs.high

theorem pad (hk : 200 ≤ k) :
    ((2^k:ℕ):ℝ)^(0.95:ℝ) ≤ R.pad i ∧ R.pad i ≤ (2^k)^2 := by
  have hb := h.band
  have hh := h.high
  rcases h with ⟨_,hs,_⟩ | ⟨_,_,_,_,_,hc,_⟩
  · exact ⟨hs.pad,hs.bound⟩
  obtain ⟨h₁,h₂⟩ := central_pad hc (by omega) hb hh
  exact ⟨(Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.two_pow_pos k))
    (by norm_num)).trans h₁,h₂⟩

theorem central (ha : ∀ i ∈ S, (p i).H = persistent H (R.cell i).H)
    (hi : i ∈ S) (hc : R.choice i = none) :
    c.threshold ≤ (p i).l ∧ (p i).d < 2^(R.band i+1) ∧ 2^R.band i ≤ d*(p i).d := by
  rcases h with ⟨_,hs,_⟩ | ⟨q,j₀,hs,hu,he,_,_⟩
  · have hq := hs.terminal
    simp [hc] at hq
  have h₁ := ha i hi
  simp only [Selection.cell,hc,he] at h₁
  obtain ⟨hl,hd⟩ := hu.2.1.initial (ha q hs.mem) h₁ hs.mem hs.level hu.2.2
  rw [← hd,Selection.band,he]
  exact ⟨hl,hu.step hs,hu.2.2⟩

theorem noncentral (hq : (R.choice i).isSome = true)
    (hr : Rule H t c.K (R.band i)) (ht : (R.cell i).At t)
    (hc : Critical c (p i)) (hd : 2^R.band i ≤ d*(p i).d) :
    I ∉ (B.base (R.parent i)).central := by
  rcases h with ⟨_,hs,hno⟩ | ⟨_,_,_,_,_,he,_⟩
  · exact hno ⟨by rw [count_const hs.mem hs.level ht]; exact hr.many,hc,hd⟩
  simp [he] at hq

end Sends

/-- One count works for the entire pool. The test for a split on one
level transfers to all other contributing levels via the constant tail. -/
theorem paid_pool (ha : ∀ i ∈ S, (p i).H = persistent H (R.cell i).H)
    (hi : i ∈ S) (hI : I ∈ D)
    (hD : ∀ J ∈ D, J ∈ WeightedPoset.ideals H.carrier ∧ Sends R p c κ J k i)
    (hk : Calibrated θ c κ) (hl : c.threshold ≤ (p i).l)
    (hn : (projected (H := H) (R.cell i).H D).card ≤ (p i).H.size) :
    Paid θ c 22 (p i) (projected (H := H) (R.cell i).H D).card
      (R.pad i) (R.above i) := by
  have hs := (hD I hI).2
  cases e : R.choice i with
  | none =>
    obtain ⟨_,h₁,_⟩ := hs.central ha hi e
    apply (p i).paid_short hn
    · rw [Selection.pad,e,Cells.pad]
      rw [pow_succ,mul_comm] at h₁
      exact h₁.le.trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4))
    exact (Selection.above_le hi (ha i hi) h₁).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
  | some q =>
    rcases hs with ⟨_,hs,_⟩ | ⟨_,_,_,_,_,hc,_⟩
    · apply hs.paid (ha i hi) hk hl hn
      intro hr hc hd
      apply hc.restricted (ha i hi) hi hs.level hs.terminal hd
      intro J hJ
      obtain ⟨h₁,h₂⟩ := hD J hJ
      exact ⟨h₁,h₂.level,h₂.noncentral hs.terminal hr hs.level hc hd⟩
    simp [e] at hc

#print axioms Full.cover
#print axioms Sends.central
#print axioms paid_pool
end MaskInduction.Band
