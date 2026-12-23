import SparsePenaltyTrials
import WeightedLevelWidth
import PilotTransferCapped
import Mathlib.Data.Nat.Log

/-!
# The dyadic width input to sparse induction

A failure at index j means some supported model has D^40000 > 2^j.
We translate the real-exponent sampling estimate into this form.
At j = ⌈log₂ n⌉ the complement of the failure bounds D^20 by the
thousandth root of n. The same width law at larger indices is used
when the width restriction is removed.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel Filter
open PilotTransfer (Profile Signs Candidate colorProb siteProb siteProb_mono)
open scoped Classical

def widthFailure (A : Finset ℤ) (j : ℕ) (w : Signs) : Prop :=
  ∃ K : Candidate, (∀ I ∈ ideals K.carrier, K.rank I ∈ A ∧ w (K.rank I) = true) ∧
    (2 : ℝ)^j < (D K.carrier : ℝ)^40000

def WidthLaw (p : Profile) (j₀ : ℕ) : Prop :=
  ∀ j ≥ j₀, ∀ A E : Finset ℤ, A.card ≤ 2^j → A ⊆ E →
    siteProb p E (widthFailure A j) ≤ 1 / ((2 : ℝ)^j)^5

/-- The special case of the local sampling theorem needed in Section 5. -/
def WidthInput (r : ℝ) : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ (A E : Finset ℤ) (p : Profile) (b : Bool),
    A.card ≤ 2^j → A ⊆ E → (∀ z, 0 ≤ p z ∧ p z ≤ 1) →
    (∀ x ∈ A, colorProb b (p x) ≤ r) →
    siteProb p E (fun w => ∃ K : Candidate,
      (∀ I ∈ ideals K.carrier, K.rank I ∈ A ∧ w (K.rank I) = b) ∧
      (2 : ℝ)^((1/40000 : ℝ)*j) < (D K.carrier : ℝ)) ≤ (2 : ℝ)^(-5*(j:ℝ))

variable {p : Profile} {j j₀ n : ℕ} {A E : Finset ℤ} {w : Signs} {r : ℝ}

theorem width_power (j : ℕ) :
    ((2 : ℝ)^((1/40000 : ℝ)*j))^40000 = (2 : ℝ)^j := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show (1/40000 : ℝ) * j * (↑(40000 : ℕ) : ℝ) = (j : ℝ) by push_cast; ring,
    Real.rpow_natCast]

theorem width_tail_power (j : ℕ) :
    (2 : ℝ)^(-5*(j:ℝ)) = 1 / ((2 : ℝ)^j)^5 := by
  rw [show -5 * (j : ℝ) = -((↑(j*5 : ℕ)) : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_mul, one_div]

theorem width_law (h : WidthInput r) (hp : Sparse p) (hr : ∀ z, p z ≤ r) :
    ∃ j₀, WidthLaw p j₀ := by
  obtain ⟨j₀, hj⟩ := eventually_atTop.1 h
  refine ⟨j₀, ?_⟩
  intro j hle A E ha he
  have hs := hj j hle A E p true ha he hp.unit (fun z _ => hr z)
  rw [width_tail_power] at hs
  refine le_trans (siteProb_mono hp.unit ?_) hs
  intro v hv
  obtain ⟨K, hk, hd⟩ := hv
  refine ⟨K, hk, ?_⟩
  by_contra! hbad
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hbad 40000
  rw [width_power] at hh
  exact hd.not_ge hh

theorem fitted_width {P : Type} [PartialOrder P] [Fintype P] {s : ℤ} {a : P → ℕ}
    (ha : ∀ x, 0 < a x) (hf : Fits A s a)
    (ht : ∀ I ∈ ideals P, w (rank s a I) = true)
    (hw : ¬ widthFailure A j w) :
    (D P : ℝ)^40000 ≤ (2 : ℝ)^j := by
  let K : Candidate := { carrier := P, weight := a, positive := ha, shift := s }
  exact le_of_not_gt fun h => hw ⟨K, fun I hi => ⟨hf I hi, ht I hi⟩, h⟩

theorem valid_width {P : Type} [PartialOrder P] [Fintype P] {s : ℤ} {a : P → ℕ}
    {G : Test} (hz : (0 : ℤ) ∈ G.mask) (hv : G.Valid {z | w z = true} a s)
    (hw : ¬ widthFailure G.sites j w) :
    (D P : ℝ)^40000 ≤ (2 : ℝ)^j := by
  apply fitted_width hv.positive hv.allowed _ hw
  intro I hi
  have ht : w (rank s a I + 0) = true := hv.tests I hi _ hz
  simpa only [add_zero] using ht

theorem clog_span (h : 2^j₀ < n) :
    j₀ ≤ Nat.clog 2 n ∧ n ≤ 2^(Nat.clog 2 n) ∧ 2^(Nat.clog 2 n) ≤ n^2 := by
  have hj := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr h
  have hn : 2 ≤ n := Nat.succ_le_of_lt ((one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans_lt h)
  have h₁ : Nat.clog 2 n - 1 < Nat.clog 2 n := by omega
  have h₂ := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp h₁
  refine ⟨hj.le, Nat.le_pow_clog (by decide) _, ?_⟩
  calc
    _ = 2^(Nat.clog 2 n - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    _ ≤ n * n := Nat.mul_le_mul h₂.le hn
    _ = n^2 := (sq _).symm

theorem active_width {d : ℕ} (h : 2^j₀ < n)
    (hd : (d : ℝ)^40000 ≤ (2 : ℝ)^(Nat.clog 2 n)) :
    (d : ℝ)^20 ≤ scale n := by
  apply le_of_pow_le_pow_left₀ (by decide : (2000 : ℕ) ≠ 0) (scale_nonneg _)
  have hh : (2 : ℝ)^(Nat.clog 2 n) ≤ (n : ℝ)^2 := by exact_mod_cast (clog_span h).2.2
  rw [← pow_mul]
  calc
    _ ≤ (n : ℝ)^2 := hd.trans hh
    _ = scale n ^ 2000 := by rw [← scale_pow n, ← pow_mul]

theorem width_probability (hw : WidthLaw p j₀) (h : 2^j₀ < A.card) (he : A ⊆ E) :
    siteProb p E (widthFailure A (Nat.clog 2 A.card)) ≤ 1 / scale A.card ^ 5000 := by
  obtain ⟨hj, h₁, _⟩ := clog_span h
  refine (hw _ hj A E h₁ he).trans ?_
  have hn := scale_pos ((Nat.zero_le _).trans_lt h)
  refine one_div_le_one_div_of_le (pow_pos hn _) ?_
  have h₂ : (A.card : ℝ) ≤ (2 : ℝ)^(Nat.clog 2 A.card) := by exact_mod_cast h₁
  calc
    _ = (A.card : ℝ)^5 := by rw [← scale_pow A.card, ← pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ _

#print axioms width_law
#print axioms valid_width
#print axioms active_width
#print axioms width_probability
end SparsePenalty
