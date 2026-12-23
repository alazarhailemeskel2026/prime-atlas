import WindowMomentBudget
import WindowMomentSchedule
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# A single charge family for all deterministic replacement branches

The exceptional index none handles the high sentinel count on the whole
window. An index (a,0) handles either kind of pair in matrix class a.
Positive indices in the late range handle triples, including the terminal
drop. All other indices have empty support. The base cost is paid once.

Margins are measured in bits. Errors from prescribed matches and the
logarithm of the charge count enter the same combined margin. All
estimates are uniform over the list of earlier starts.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace Incidence
open WindowMoment
variable {V Q A : Type} {d k t : ℕ}

/-- The finite set of allowed matrix classes need only contain all
regular starts. A class may have no representatives. -/
structure Boxes (S : Schedule V Q d k) (A : Type) where
  all : Finset A
  which : Fin d → A
  bits : A → ℝ
  covers : ∀ x, S.regular x → which x ∈ all
  price : ∀ x, S.regular x → S.B x = bits (which x)

variable {S : Schedule V Q d k}

namespace Boxes
variable (B : Boxes S A)

def cell (a : A) : Finset (Fin d) :=
  univ.filter fun x => S.regular x ∧ B.which x = a

theorem mem_cell {a : A} {x : Fin d} :
    x ∈ B.cell a ↔ S.regular x ∧ B.which x = a := by
  simp [cell]

def indices : Finset (Option (A × ℕ)) :=
  insert none ((B.all ×ˢ range (S.i₁ + 1)).image some)

theorem some_index {a : A} {j : ℕ} :
    some (a,j) ∈ B.indices ↔ a ∈ B.all ∧ j ≤ S.i₁ := by
  simp [indices, Nat.lt_succ_iff]

theorem indices_size : B.indices.card ≤ 1 + B.all.card * (S.i₁ + 1) := by
  unfold indices
  rw [card_insert_of_notMem (by simp), add_comm]
  apply Nat.add_le_add_left
  exact card_image_le.trans_eq (by rw [card_product,card_range])

def support (p : Draw t (Fin d)) (i : Fin t) :
    Option (A × ℕ) → Finset (Fin d)
  | none => if S.main then
      univ.filter (fun x => S.regular x ∧ S.H ≤ S.h (Function.update p i x) i)
    else ∅
  | some (a,j) =>
    if j = 0 then
      (B.cell a).filter fun x => S.pair (Function.update p i x) i
    else if S.i₀ < j then
      (B.cell a).filter fun x => 3 ≤ (S.hits (Function.update p i x) i j).card
    else ∅

def gain (M : ℕ → ℝ) (E : ℝ) : Option (A × ℕ) → ℝ
  | none => 80 * (k : ℝ)
  | some (a,j) => if j = 0 then B.bits a - E else B.bits a + M j - E

/-- All probabilities have denominator d, including classes with no
regular start. The additional mass M j is only used on late triples. -/
structure Rates (M : ℕ → ℝ) (E : ℝ) (t : ℕ) : Prop where
  high : S.main → ∀ (p : Draw t (Fin d)) i,
    ((univ.filter (fun x => S.regular x ∧ S.H ≤ S.h (Function.update p i x) i)).card : ℝ) ≤
      d * (2 : ℝ) ^ (-(80 * (k : ℝ)))
  pair : ∀ a ∈ B.all, ∀ (p : Draw t (Fin d)) i,
    (((B.cell a).filter fun x => S.pair (Function.update p i x) i).card : ℝ) ≤
      d * (2 : ℝ) ^ (-(B.bits a - E))
  triple : ∀ a ∈ B.all, ∀ j, S.i₀ < j → j ≤ S.i₁ → ∀ (p : Draw t (Fin d)) i,
    (((B.cell a).filter fun x => 3 ≤ (S.hits (Function.update p i x) i j).card).card : ℝ) ≤
      d * (2 : ℝ) ^ (-(B.bits a + M j - E))

variable {B} {M : ℕ → ℝ} {E : ℝ}
theorem Rates.support_bound (h : B.Rates M E t)
    (p : Draw t (Fin d)) (i : Fin t) (a : Option (A × ℕ)) (ha : a ∈ B.indices) :
    ((B.support p i a).card : ℝ) ≤ Fintype.card (Fin d) * (2 : ℝ) ^ (-B.gain M E a) := by
  rw [Fintype.card_fin]
  rcases a with _ | ⟨a,j⟩
  · rw [support, gain]
    split
    · exact h.high ‹S.main› p i
    · rw [card_empty,Nat.cast_zero]
      positivity
  · obtain ⟨hac,hj⟩ := (B.some_index).mp ha
    rw [support,gain]
    by_cases h0 : j = 0
    · rw [if_pos h0,if_pos h0]
      exact h.pair a hac p i
    · rw [if_neg h0,if_neg h0]
      split
      · exact h.triple a hac j ‹S.i₀ < j› hj p i
      · rw [card_empty,Nat.cast_zero]
        positivity
end Boxes

/-- Two bits for erasing the last two positions and one bit for a
possible sum of two terms. -/
def erase (S : Schedule V Q d k) (x : Fin d) : ℝ :=
  Real.logb 2 (S.ρ⁻¹ ^ S.H) + (S.omitted x).card + 3

theorem restore_eq (S : Schedule V Q d k) :
    S.ρ⁻¹ ^ S.H = (2 : ℝ) ^ Real.logb 2 (S.ρ⁻¹ ^ S.H) :=
  (Real.rpow_logb (by norm_num) (by norm_num)
    (pow_pos (inv_pos.mpr S.positive) _)).symm

theorem cap_eq (S : Schedule V Q d k) (x : Fin d) (a : ℝ) :
    S.cap x a = (2 : ℝ) ^ (erase S x + a - 1) := by
  unfold Schedule.cap erase
  conv_lhs => rw [restore_eq S]
  rw [show Real.logb 2 (S.ρ⁻¹ ^ S.H) + (S.omitted x).card + 3 + a - 1 =
    Real.logb 2 (S.ρ⁻¹ ^ S.H) + ((S.omitted x).card + a + 2) by ring]
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  norm_num

/-- Required numerical savings before paying the common frequency and
index overhead R. Supply is charged by the sum of its two terms. -/
structure Slack (S : Schedule V Q d k) (M : ℕ → ℝ) (R : ℝ) : Prop where
  lead : S.i₀ < S.i₁
  high : S.main → k + R ≤ 80 * (k : ℝ)
  small : ¬ S.main → ∀ x, S.regular x → k + R ≤ S.B x
  restore : S.main → ∀ x, S.regular x → erase S x + R ≤ S.B x
  horizon : S.main → ∀ x, S.regular x → k + R ≤ S.B x + M S.i₁
  poor : S.main → ∀ x, S.regular x → erase S x + R ≤ S.poor
  first : S.main → ∀ x, S.regular x → erase S x + R ≤ S.u
  second : S.main → ∀ x, S.regular x → erase S x + R ≤ S.v / 2
  late : S.main → ∀ x, S.regular x → ∀ j, S.i₀ < j → j < S.i₁ →
    erase S x + S.late x j + R ≤ S.B x + M j


private theorem pow_mono {a b : ℝ} (h : a ≤ b) :
    (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem restore_le (S : Schedule V Q d k) (x : Fin d) :
    4 * S.ρ⁻¹ ^ S.H ≤ (2 : ℝ) ^ erase S x := by
  conv_lhs => rw [restore_eq S]
  calc
    _ = (2 : ℝ) ^ (2 + Real.logb 2 (S.ρ⁻¹ ^ S.H)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    _ ≤ _ := pow_mono (by unfold erase; linarith [Nat.cast_nonneg (α := ℝ) (S.omitted x).card])

private theorem cap_sum (S : Schedule V Q d k) (x : Fin d) {a b c : ℝ}
    (ha : erase S x + a ≤ c) (hb : erase S x + b ≤ c) :
    S.cap x a + S.cap x b ≤ (2 : ℝ) ^ c := by
  rw [cap_eq,cap_eq]
  calc
    _ ≤ (2 : ℝ) ^ (c - 1) + 2 ^ (c - 1) :=
      add_le_add (pow_mono (by linarith)) (pow_mono (by linarith))
    _ = _ := by rw [← two_mul,Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
        Real.rpow_one]; ring

namespace Boxes
variable (B : Boxes S A) {M : ℕ → ℝ} {E G : ℝ}

/-- Every expensive start is covered by at least one charged set in
the same family, regardless of which branch pays for the word. -/
theorem covered (hE : 0 ≤ E) (h : Slack S M (E + G))
    (p : Draw t (Fin d)) (i : Fin t) (x : Fin d) {W : ℝ}
    (hw : S.Price (Function.update p i x) i W) :
    W ≤ 4 * S.ρ⁻¹ ∨ ∃ a ∈ B.indices, x ∈ B.support p i a ∧
      W ≤ (2 : ℝ) ^ (B.gain M E a - G) := by
  rcases hw with hw | ⟨hr,hw⟩
  · exact Or.inl hw
  right
  let q := Function.update p i x
  rw [Function.update_self] at hr
  have hc := B.covers x hr
  have hcell := (B.mem_cell (a := B.which x)).mpr ⟨hr, rfl⟩
  have hb := B.price x hr
  have hp (hx : S.pair q i) (hl : W ≤ (2 : ℝ) ^ (S.B x - E - G)) :
      ∃ a ∈ B.indices, x ∈ B.support p i a ∧ W ≤ (2 : ℝ) ^ (B.gain M E a - G) := by
    refine ⟨some (B.which x,0), B.some_index.mpr ⟨hc,Nat.zero_le _⟩, ?_, ?_⟩
    · rw [support,if_pos rfl]
      exact mem_filter.mpr ⟨hcell,hx⟩
    · rw [gain,if_pos rfl,← hb]
      exact hl
  have ht (j : ℕ) (hj : S.i₀ < j) (hi : j ≤ S.i₁) (hx : 3 ≤ (S.hits q i j).card)
      (hl : W ≤ (2 : ℝ) ^ (S.B x + M j - E - G)) :
      ∃ a ∈ B.indices, x ∈ B.support p i a ∧ W ≤ (2 : ℝ) ^ (B.gain M E a - G) := by
    have hj0 : j ≠ 0 := by omega
    refine ⟨some (B.which x,j), B.some_index.mpr ⟨hc,hi⟩, ?_, ?_⟩
    · rw [support,if_neg hj0,if_pos hj]
      exact mem_filter.mpr ⟨hcell,hx⟩
    · rw [gain,if_neg hj0,← hb]
      exact hl
  rcases hw with ⟨hm,hh,hl⟩ | ⟨hm,hh,hl⟩ | ⟨hm,hh,hl⟩ | ⟨hm,hh,hl⟩ |
      ⟨hm,hh,hl⟩ | ⟨hm,hh,hl⟩ | ⟨hm,j,hj,hj',hh,hl⟩
  · refine ⟨none, mem_insert_self _ _, ?_, hl.trans ?_⟩
    · rw [support,if_pos hm]
      exact mem_filter.mpr ⟨mem_univ _,hr,hh⟩
    · rw [gain,← Real.rpow_natCast]
      exact pow_mono (by linarith [h.high hm])
  · apply hp hh
    apply hl.trans
    rw [← Real.rpow_natCast]
    exact pow_mono (by linarith [h.small hm x hr])
  · apply hp (Or.inl hh)
    exact hl.trans ((restore_le S x).trans (pow_mono (by linarith [h.restore hm x hr])))
  · apply ht _ h.lead le_rfl hh
    apply hl.trans
    rw [← Real.rpow_natCast]
    exact pow_mono (by linarith [h.horizon hm x hr])
  · apply hp (Or.inr (le_trans (by decide : 2 ≤ 3) hh))
    rw [Function.update_self, cap_eq] at hl
    exact hl.trans (pow_mono (by linarith [h.poor hm x hr]))
  · apply hp (Or.inr (le_trans (by decide : 2 ≤ 3) hh))
    rw [Function.update_self] at hl
    exact hl.trans (cap_sum S x (by linarith [h.first hm x hr]) (by linarith [h.second hm x hr]))
  · apply ht j hj hj'.le hh
    rw [Function.update_self, cap_eq] at hl
    exact hl.trans (pow_mono (by linarith [h.late hm x hr j hj hj']))

/-- Uniform fresh-start budget with one base term and at most one
unit for all exceptional strata combined. -/
theorem cost {W : Draw t (Fin d) → Fin t → ℝ}
    (hW : ∀ p i, S.Price p i (W p i)) (hE : 0 ≤ E)
    (hr : B.Rates M E t) (hs : Slack S M (E + G))
    (hcount : (1 : ℝ) + B.all.card * ((S.i₁ : ℝ) + 1) ≤ (2 : ℝ) ^ G) :
    CostBound W (4 * S.ρ⁻¹ + 1) := by
  apply cost_of_incidence (I := Option (A × ℕ))
  intro p i
  refine ⟨B.indices,B.support p i,fun a => B.gain M E a - G,B.gain M E,G,?_,?_,
    hr.support_bound p i,fun _ _ => by linarith⟩
  · intro x
    letI : DecidableEq (Fin d) := fun a b => Classical.propDecidable (a = b)
    have hn (a : Option (A × ℕ)) (_ : a ∈ B.indices) :
        0 ≤ if x ∈ B.support p i a then (2 : ℝ) ^ (B.gain M E a - G) else 0 := by
      split <;> positivity
    rcases B.covered hE hs p i x (hW (Function.update p i x) i) with h | ⟨a,ha,hx,hl⟩
    · exact h.trans (le_add_of_nonneg_right (sum_nonneg hn))
    · have hp := S.positive
      apply le_add_of_nonneg_of_le (by positivity)
      have he := single_le_sum hn ha
      rw [if_pos hx] at he
      exact hl.trans he
  · refine le_trans ?_ hcount
    exact_mod_cast B.indices_size

#print axioms Rates.support_bound
#print axioms covered
#print axioms cost
end Boxes
end Incidence
