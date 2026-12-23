import SparsePenaltyInduction
import SparsePenaltyExcess

/-!
# Removing the width cap

For a single shift {0}, a model of ordinary active width is covered
by the penalized optimum plus C n. A larger width is paid for by the
finite series of exceptional dyadic events. Both contributions have
linear expectation. The remaining bounded-length cases use the
elementary 2^n cap.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel LevelProduct
open PilotTransfer (Profile Signs Candidate siteMean siteMean_add siteMean_const
  siteMean_const_mul siteMean_mono)
open scoped Classical

variable {A : Finset ℤ} {K : Candidate} {w : Signs} {C : ℝ} {p : Profile} {j₀ : ℕ}

theorem usual_width (ha : Matches K A) (ht : ∀ I ∈ ideals K.carrier, w (K.rank I) = true)
    (hd : (D K.carrier : ℝ) ≤ scale A.card) (hc : 1 ≤ C) :
    (K.size : ℝ) ≤ (trial A {0} C true).signal w + C * A.card := by
  let G := trial A {0} C true
  have hv : G.Valid {z | w z = true} K.weight K.shift := by
    refine ⟨K.positive, (Nat.cast_le.mpr (width_bound K.carrier)).trans hd, ha, ?_⟩
    intro I hi t h
    have h₀ : t = 0 := mem_singleton.mp h
    rw [h₀, add_zero]
    exact ht I hi
  have hl : G.score K.weight K.shift ≤ G.signal w := G.le_optimum (.model hv)
  have hu : penalty G.sites K.shift K.weight G.price ≤ (A.card : ℝ) :=
    (penalty_upper hv.allowed G.price).trans (Nat.cast_le.mpr (Nat.sub_le _ _))
  have hm : G.multiplier * penalty G.sites K.shift K.weight G.price ≤ C * (A.card : ℝ) :=
    mul_le_mul (trial_mult_le A {0} (zero_le_one.trans hc) true) hu
      (penalty_nonneg _ _ _ G.price_nonneg) (zero_le_one.trans hc)
  rw [Test.score] at hl
  exact (sub_le_iff_le_add.mp hl).trans (add_le_add le_rfl hm)

theorem size_signal (hn : 2^j₀ < A.card) (hc : 1 ≤ C) (w : Signs) :
    (unrestricted A).signal w ≤ (trial A {0} C true).signal w +
      C * A.card + A.card * excess A (Nat.clog 2 A.card) w := by
  have he : 0 ≤ (A.card : ℝ) * excess A (Nat.clog 2 A.card) w :=
    mul_nonneg (Nat.cast_nonneg _) (excess_nonneg _ _ _)
  have h₀ : 0 ≤ (trial A {0} C true).signal w + C * A.card :=
    add_nonneg ((trial A {0} C true).optimum_nonneg _)
      (mul_nonneg (zero_le_one.trans hc) (Nat.cast_nonneg _))
  have h := (unrestricted A).attained {z | w z = true}
  unfold Test.signal
  generalize (unrestricted A).optimum {z | w z = true} = v at h ⊢
  cases h with
  | empty => exact add_nonneg h₀ he
  | @model Q ord fin b u hv =>
    let K : Candidate := { carrier := Q, weight := b, positive := hv.positive, shift := u }
    have ha : Matches K A := hv.allowed
    have ht : ∀ I ∈ ideals K.carrier, w (K.rank I) = true := by
      intro I hi
      have hw : w (rank u b I + 0) = true := hv.tests I hi _ (mem_singleton_self _)
      simpa only [add_zero] using hw
    rw [unrestricted_score]
    rcases le_or_gt ((D Q : ℝ)^40000) ((2:ℝ)^(Nat.clog 2 A.card)) with hd | hd
    · have hd' : (D Q : ℝ) ≤ scale A.card :=
        (le_self_pow₀ (show (1 : ℝ) ≤ D Q by exact_mod_cast Nat.succ_le_of_lt (D_pos Q))
          (by decide : (20:ℕ) ≠ 0)).trans (active_width hn hd)
      exact (usual_width ha ht hd' hc).trans (le_add_of_nonneg_right he)
    · exact (high_width ha ht hd).trans (le_add_of_nonneg_left h₀)

theorem single_mean (hp : Sparse p) (hw : WidthLaw p j₀) (A : Finset ℤ)
    (hA : 0 < A.card) :
    siteMean p A (trial A {0} (initial j₀) true).signal ≤ initial j₀ * A.card := by
  let G := trial A {0} (initial j₀) true
  have h : G.inputs ⊆ A := by
    intro z hz
    obtain ⟨x, hx, t, ht, rfl⟩ := mem_sums.mp hz
    have h₀ : t = 0 := mem_singleton.mp ht
    rwa [h₀, add_zero]
  have hu : scale A.card ^ 900 ≤ (A.card : ℝ) :=
    (pow_le_pow_right₀ (scale_one hA) (by decide : (900:ℕ) ≤ 1000)).trans (scale_pow _).le
  rw [G.mean_enlarge p h]
  exact (penalty_mean hp hw A {0} (mem_singleton_self _)).trans
    (mul_le_mul_of_nonneg_left hu (zero_le_one.trans (initial_one _)))

theorem long_mean (hp : Sparse p) (hw : WidthLaw p j₀) (hn : 2^j₀ < A.card) :
    expected p A ≤ (2 * initial j₀ + 4) * A.card := by
  have h := siteMean_mono hp.unit A (size_signal hn (initial_one j₀))
  rw [siteMean_add, siteMean_add, siteMean_const, siteMean_const_mul,
    expected_signal p (Subset.rfl : A ⊆ A)] at h
  obtain ⟨hm, ha, _⟩ := clog_span hn
  have h₁ := single_mean hp hw A ((Nat.zero_le _).trans_lt hn)
  have h₂ := excess_mean hw ha hm
  exact h.trans ((add_le_add (add_le_add h₁ le_rfl)
    (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))).trans (le_of_eq (by ring)))

def linearCost (j₀ : ℕ) : ℝ := 2 * initial j₀ + 4 + (2 : ℝ)^(2^j₀ : ℕ)

theorem linearCost_pos (j₀ : ℕ) : 0 < linearCost j₀ := by
  have hc := zero_lt_one.trans_le (initial_one j₀)
  unfold linearCost
  positivity

/-- Linear expectation for all carriers under the sparse probability
    and dyadic width hypotheses. -/
theorem linear_mean (hp : Sparse p) (hw : WidthLaw p j₀) (A : Finset ℤ) :
    expected p A ≤ linearCost j₀ * A.card := by
  unfold linearCost
  rcases le_or_gt A.card (2^j₀) with hn | hn
  · have h : ∀ w, (unrestricted A).signal w ≤ (2:ℝ)^(2^j₀ : ℕ) * A.card := by
      intro w
      refine ((unrestricted A).optimum_cap _).trans ?_
      change (A.card : ℝ) * (2:ℝ)^A.card ≤ _
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (Nat.cast_nonneg _)
    have hh := siteMean_mono hp.unit A h
    rw [expected_signal p (Subset.rfl : A ⊆ A), siteMean_const] at hh
    have hc := zero_lt_one.trans_le (initial_one j₀)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (Nat.cast_nonneg _))
  · exact (long_mean hp hw hn).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _))

#print axioms usual_width
#print axioms size_signal
#print axioms single_mean
#print axioms long_mean
#print axioms linear_mean
end SparsePenalty
