import WindowMomentPilot
import PilotTransferLaw

/-!
# Averaging the finite window estimate over origins

The start mean uses all N origins as denominator, and assigns zero to
tests that overrun the interval. At origins with a nonordinary
word the probability is charged at most one. All other contained
windows use the local moment bound. An upper-limit estimate for the
density of the exceptional origins then supplies the quantity needed
by the short part of PilotTransfer.ExperimentBounds.

The remote-density estimate and the good-event error are inputs. No
uniformity in how fast the density approaches its upper limit is used.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

open PilotTransfer

theorem start_mean_le {X : Pilot} {N span : ℕ} {F : ℤ → Profile → Prop}
    (remote : Finset ℕ) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ x ∈ range N, x + span ≤ N → x ∉ remote → X.prob (F x) ≤ u) :
    startMean X N span F ≤ u + (remote.card : ℝ) / N := by
  by_cases hp : N = 0
  · simp [startMean, hp, hu]
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have he : u = ((N : ℝ) * u) / N := (mul_div_cancel_left₀ _ hn.ne').symm
  unfold startMean
  conv_rhs => lhs; rw [he]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hn.le
  calc
    _ ≤ ∑ x ∈ range N, (u + if x ∈ remote then (1 : ℝ) else 0) := by
      apply sum_le_sum
      intro x hx
      by_cases hr : x ∈ remote
      · rw [if_pos hr]
        split
        · exact (X.prob_le_one _).trans (le_add_of_nonneg_left hu)
        · exact add_nonneg hu zero_le_one
      · rw [if_neg hr, add_zero]
        split
        next hf => exact h x hx hf hr
        next => exact hu
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_filter,
        filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]
      exact add_le_add le_rfl (Nat.cast_le.mpr (card_le_card inter_subset_right))

/-- Monotone passage to the fixed-test upper bound. -/
theorem start_mean_limit {X : ℕ → Pilot} {span : ℕ} {F : ℤ → Profile → Prop}
    (remote : ℕ → Finset ℕ) {u r D C : ℝ} (hu : 0 ≤ u) (hD : 0 < D)
    (hr : UpperLimit (fun N => ((remote N).card : ℝ) / N) r)
    (hC : D * (u + r) ≤ C)
    (h : ∀ N, ∀ x ∈ range N, x + span ≤ N → x ∉ remote N → (X N).prob (F x) ≤ u) :
    UpperLimit (fun N => D * startMean (X N) N span F) C := by
  intro δ hδ
  obtain ⟨M, hm⟩ := hr (δ / D) (div_pos hδ hD)
  refine ⟨M, fun N hn => ?_⟩
  calc
    _ ≤ D * (u + (r + δ / D)) := mul_le_mul_of_nonneg_left
      ((start_mean_le (remote N) hu (h N)).trans (add_le_add le_rfl (hm N hn))) hD.le
    _ = D * (u + r) + δ := by rw [← add_assoc, mul_add, mul_div_cancel₀ _ hD.ne']
    _ ≤ C + δ := add_le_add hC le_rfl

/-- Supplying a possibly different list expansion at each contained
ordinary window suffices for the short test at this fixed d,k,b,a.
The exceptional event can use the underlying randomness of X N. -/
theorem short_limit {J A H K : Type} [Fintype A] [LinearOrder J]
    {X : ℕ → Pilot} {θ : Params} {d k m a : ℕ} {b : Bool} {r u L : ℝ}
    (hd : 0 < d) (hX : ∀ N, TwoValuedOn θ N (X N))
    (remote : ℕ → Finset ℕ) (hr : UpperLimit (fun N => ((remote N).card : ℝ) / N) r)
    (hu : 0 ≤ u) (hL : 0 < L) (hc : 1 + 2 * L ≤ θ.c1)
    (hC : (d : ℝ) ^ a * (((2 : ℝ) ^ (m ^ 2))⁻¹ + u + r) ≤ θ.windowConst a)
    (h : ∀ N, ∀ x ∈ range N, x + windowSpan d k ≤ N → x ∉ remote N →
      ∃ (Y : Data (X N).Ω (Fin d) J H K A (m ^ 2)) (R : Fin d → Prop)
        (E : (X N).Ω → Prop) (T : Finset J) (D : J → ℝ) (B C : ℝ),
        Y.Valid (pilotLaw (X N)) (selected (X N) b d k x R) E T D B C ∧
        B * (∏ j ∈ T, D j) * C ^ (m ^ 2) ≤ L ^ (m ^ 2) ∧
        (∀ w ∈ (X N).support, E w →
          average (selected (X N) b d k x (fun i => ¬R i)) w ≤ 1) ∧
        (pilotLaw (X N)).prob (fun w => ¬E w) ≤ u) :
    UpperLimit (fun N => (d : ℝ) ^ a *
      startMean (X N) N (windowSpan d k) (windowFailure θ b d k)) (θ.windowConst a) := by
  refine start_mean_limit (u := ((2 : ℝ) ^ (m ^ 2))⁻¹ + u) remote
    (add_nonneg (by positivity) hu) (by positivity) hr hC ?_
  intro N x hx hf ho
  obtain ⟨Y, R, E, T, D, B, C, hv, hs, hrest, he⟩ := h N x hx hf ho
  have hfit : (x : ℤ) + (windowSpan d k : ℤ) ≤ (N : ℤ) := by exact_mod_cast hf
  exact (hv.window_failure hd (hX N) (Int.natCast_nonneg x) hfit hL hs hc hrest).trans
    (add_le_add le_rfl he)

#print axioms start_mean_le
#print axioms start_mean_limit
#print axioms short_limit

end WindowMoment
