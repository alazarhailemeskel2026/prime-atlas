import SparsePenaltySuccess
import SparsePenaltyWidth

/-!
# Uniform mean bound for the penalized maximum

We combine the simultaneous smaller estimates and the width estimate
on a single finite product space. The resulting bound holds for every
integer carrier, every mask containing zero and every profile satisfying
the sparse probability and dyadic width bounds. The procedure fixes
its initial coefficient before the induction on the carrier length.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel LevelProduct
open PilotTransfer (Profile Signs siteProb siteMean siteMean_const siteMean_mono)
open scoped Classical

variable {p : Profile} {j₀ : ℕ} {C X : ℝ} {A S : Finset ℤ}

def initial (j₀ : ℕ) : ℝ := (16 + (2:ℝ)^j₀)^101

theorem initial_one (j₀ : ℕ) : 1 ≤ initial j₀ :=
  one_le_pow₀ ((show (1:ℝ) ≤ 16 by norm_num).trans
    (le_add_of_nonneg_right (pow_nonneg zero_le_two _)))

theorem trial_cap (A S : Finset ℤ) (C : ℝ) (b : Bool) (w : Signs) :
    (trial A S C b).signal w ≤ scale A.card ^ 1001 := by
  refine ((trial A S C b).optimum_cap _).trans ?_
  change (A.card : ℝ) * scale A.card ≤ _
  rw [← scale_pow A.card, ← pow_succ]

theorem bounded_length (hp : Sparse p) (S : Finset ℤ)
    (h : scale A.card ≤ 16 + (2:ℝ)^j₀) :
    (trial A S (initial j₀) true).mean p ≤ target (initial j₀) A.card := by
  have hx := scale_nonneg A.card
  have hb : scale A.card ^ 1001 ≤ target (initial j₀) A.card := by
    change scale A.card ^ (101+900) ≤ _
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h _) (pow_nonneg hx _)
  let G := trial A S (initial j₀) true
  have hm : ∀ w, G.signal w ≤ target (initial j₀) A.card :=
    fun w => (trial_cap _ _ _ _ w).trans hb
  exact (siteMean_mono hp.unit G.inputs hm).trans (siteMean_const _ _ _).le

theorem exceptional_cost (hx : 16 ≤ X) :
    X^850 + X^1001 * (1 / X^5000 + 1 / X^5000) ≤ X^900 := by
  have h₁ : 1 ≤ X := (show (1:ℝ) ≤ 16 by norm_num).trans hx
  have h₀ := zero_lt_one.trans_le h₁
  have he : X^1001 * (1 / X^5000) ≤ 1 := by
    rw [mul_one_div, div_le_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ h₁ (by decide)
  calc
    _ ≤ X^850 + (1+1) := by rw [mul_add]; exact add_le_add le_rfl (add_le_add he he)
    _ ≤ 3 * X^850 := by linarith only [one_le_pow₀ h₁ (n := 850)]
    _ ≤ X * X^850 := mul_le_mul_of_nonneg_right
      ((show (3:ℝ) ≤ 16 by norm_num).trans hx) (by positivity)
    _ = X^851 := by ring
    _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)

/-- The step for masks of appreciable weight. -/
theorem induction_mean (hp : Sparse p) (hw : WidthLaw p j₀) (hc : 1 ≤ C)
    (hX : X = scale A.card) (hx : 16 ≤ X) (hN : 2^j₀ < A.card)
    (hz : (0 : ℤ) ∈ S) (hs : 1/X ≤ rho ^ (S.card-1)) (ih : Shorter p C A.card) :
    (trial A S C true).mean p ≤ target C A.card := by
  let G := trial A S C true
  let E := ambient A S
  let bad := fun w => widthFailure A (Nat.clog 2 A.card) w ∨ smallerFailure A S C X w
  have hx' : 0 < X := by linarith
  have he : G.inputs ⊆ E := parent_subset A S
  have hA : 0 < A.card := (Nat.zero_le _).trans_lt hN
  have hprob : siteProb p E bad ≤ 1/X^5000 + 1/X^5000 := by
    have hb := width_probability hw hN (carrier_subset A hz)
    rw [← hX] at hb
    exact (prob_or hp.unit _ _ _).trans (add_le_add hb
      (simultaneous hX hx (shifts_le hx' hs) hp hc ih))
  have good (w : Signs) (hn : ¬ bad w) : G.signal w ≤ X^850 := by
    obtain ⟨hn₁, hn₂⟩ := not_or.mp hn
    refine successful_score hA hX hx hc hz hs ?_ hn₂
    intro Q ord fin b u hv
    rw [hX]
    exact active_width hN (valid_width (G := G) hz hv hn₁)
  have always (w : Signs) : G.signal w ≤ X^1001 := by
    rw [hX]
    exact trial_cap A S C true w
  have h := mean_on hp.unit E (f := G.signal) (F := bad) (pow_nonneg hx'.le 850) always good
  rw [G.mean_enlarge p he] at h
  refine h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hprob (by positivity))).trans
    ((exceptional_cost hx).trans ?_))
  rw [target, ← hX]
  exact le_mul_of_one_le_left (pow_nonneg hx'.le _) hc

/-- Uniform penalized induction of Section 5, including the empty carrier. -/
theorem penalty_mean (hp : Sparse p) (hw : WidthLaw p j₀) (A S : Finset ℤ)
    (hz : (0 : ℤ) ∈ S) :
    (trial A S (initial j₀) true).mean p ≤ target (initial j₀) A.card := by
  suffices h : ∀ n : ℕ, ∀ B T : Finset ℤ, B.card = n → (0 : ℤ) ∈ T →
      (trial B T (initial j₀) true).mean p ≤ target (initial j₀) B.card from h _ A S rfl hz
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B T he hT
    by_cases hbase : scale B.card ≤ 16 + (2:ℝ)^j₀
    · exact bounded_length hp T hbase
    have hlarge := not_le.mp hbase
    have hx : 16 ≤ scale B.card :=
      (le_add_of_nonneg_right (pow_nonneg zero_le_two _)).trans hlarge.le
    have h₁ : 1 ≤ scale B.card := (show (1:ℝ) ≤ 16 by norm_num).trans hx
    have hN : 2^j₀ < B.card := by
      have h₂ : (2:ℝ)^j₀ < scale B.card :=
        lt_of_le_of_lt (le_add_of_nonneg_left (by norm_num)) hlarge
      have h₃ := h₂.trans_le (le_self_pow₀ h₁ (by decide : (1000:ℕ) ≠ 0))
      rw [scale_pow] at h₃
      exact_mod_cast h₃
    rcases lt_or_ge (rho ^ (T.card-1)) (1 / scale B.card) with hrare | hs
    · exact rare_parent ((Nat.zero_le _).trans_lt hN) hp (initial_one _) hrare
    · refine induction_mean hp hw (initial_one _) rfl hx hN hT hs ?_
      intro D V _ hd hv
      exact ih D.card (hd.trans_eq he) D V rfl hv

#print axioms exceptional_cost
#print axioms induction_mean
#print axioms penalty_mean
end SparsePenalty
