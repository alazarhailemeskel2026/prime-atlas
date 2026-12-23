import ForcedWordArrays

/-!
# Reduction to the short-window estimates in the main length range

All estimates below use the definitions of PilotTransfer on [0,N).
The stage and sentinel bounds leave only windows with 3 ≤ k < 2t at
scales at least start. These windows may have exceptional origins and
are supplied as upper limits. The result has the two colors, two-valued
pilot, and both tests of ExperimentBounds on one sequence of laws.
-/

set_option autoImplicit false
open Finset PilotTransfer WindowMoment
open scoped Classical
noncomputable section

namespace ForcedWord

variable {Ω Y L : Type} {N m x d k : ℕ} {c : Config} {θ : Params}
  {p A β ε : ℝ} {μ : Law Ω} {ν : Law Y} {s : Ω → Sign}
  {ξ : Y → Effect} {slow : ℕ → L} {X : Pilot}

/-- Conditions on the size and probability constants for the short
test. The first bound covers all steps below the initial scale. -/
def WindowRoom (c : Config) (ε : ℝ) (θ : Params) : Prop :=
  (2:ℝ) ^ (ε*c.start + θ.c0) ≤ θ.c1 ∧ 4 ≤ θ.c1 ∧
  ∀ a, θ.longConst a ≤ θ.windowConst a

/-- The only part of the short test not supplied by the forced-word
argument. It can be verified after averaging over starts. -/
def Remaining (c : Config) (θ : Params) (X : ℕ → Pilot) : Prop :=
  ∀ (b : Bool) (m d k : ℕ), c.start ≤ m → AtScale m d → 3 ≤ k →
    k < 2*c.t m → ∀ a : ℕ, 0 < a →
    UpperLimit (fun N => (d:ℝ)^a *
      startMean (X N) N (windowSpan d k) (windowFailure θ b d k)) (θ.windowConst a)

/-- Pointwise estimates at every contained word, uniformly in N. -/
structure FiniteBounds (c : Config) (ε A : ℝ) (θ : Params) (N : ℕ) (X : Pilot) : Prop where
  values : TwoValuedOn θ N X
  long : ∀ {x d k}, Long ε θ d k → Inside N x d k → ∀ b a,
    (2:ℝ) ^ (a*k) * X.prob (longFailure A b d k x) ≤ θ.longConst a
  window : ∀ {m x d k}, c.start ≤ m → AtScale m d → 2*c.t m ≤ k →
    x + windowSpan d k ≤ N → ∀ b a,
      (d:ℝ)^a * X.prob (windowFailure θ b d k x) ≤ θ.longConst a

theorem ArrayTail.finite (ha : ArrayTail c N slow μ s β) (H : Supports c N slow p ν ξ)
    (hp : p^2 ≤ 1) (hq : Strong p θ.p A) (hA : 1 ≤ A) (hc : Cutoffs c ε θ)
    (hdec : Decay c β θ.longConst) :
    FiniteBounds c ε A θ N (pilot μ ν s ξ θ.p) := by
  refine ⟨pilot_values_on _ _ _ _ _ _, ?_, ?_⟩
  · intro x d k ht hf
    exact ha.long H hp hq hc hdec ht hf
  · intro m x d k hm hd hk hf b a
    exact (mul_le_mul_of_nonneg_left (ha.full_window H hp hq hA hm hd hf hk b)
      (by positivity)).trans (hdec.window hd a)

theorem small_exponent (hc : Cutoffs c ε θ) (hr : WindowRoom c ε θ)
    (ht : Short ε θ d k) (hs : d ≤ c.smallLimit) : (2:ℝ)^k ≤ θ.c1 := by
  have he : (2:ℝ)*d ≤ 2^c.start := by
    have heq : c.start-1+1 = c.start := Nat.sub_add_cancel (by have := c.start_large; omega)
    have hn : 2*d ≤ 2^c.start :=
      (Nat.mul_le_mul_left 2 hs).trans_eq ((pow_succ' 2 (c.start-1)).symm.trans
        (congrArg (fun i : ℕ => 2^i) heq))
    exact_mod_cast hn
  have hd : 0 < d := ht.1
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) he
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one] at hlog
  rw [← Real.rpow_natCast]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (ht.2.2.le.trans (add_le_add
      (mul_le_mul_of_nonneg_left hlog hc.ε_pos.le) le_rfl))).trans hr.1

theorem window_zero (hX : TwoValuedOn θ N X) (hfit : x + windowSpan d k ≤ N)
    (hk : (2:ℝ)^k ≤ θ.c1) (b : Bool) (a : ℕ) :
    (d:ℝ)^a * X.prob (windowFailure θ b d k x) ≤ θ.windowConst a := by
  have hfit' : (x:ℤ) + (windowSpan d k:ℤ) ≤ N := by exact_mod_cast hfit
  rw [window_small hX (Int.natCast_nonneg x) hfit' hk b, mul_zero]
  exact θ.window_nonneg _

theorem window_limit (X : ℕ → Pilot) {b : Bool} {a : ℕ} (hd : 0 < d)
    (h : ∀ (N x : ℕ), x + windowSpan d k ≤ N →
      (d:ℝ)^a * (X N).prob (windowFailure θ b d k x) ≤ θ.windowConst a) :
    UpperLimit (fun N => (d:ℝ)^a *
      startMean (X N) N (windowSpan d k) (windowFailure θ b d k)) (θ.windowConst a) := by
  intro e he
  refine ⟨0, ?_⟩
  intro N _
  refine le_trans ?_ (le_add_of_nonneg_right he.le)
  have hpos : 0 < (d:ℝ)^a := by positivity
  have hx : ∀ x ∈ range N, x + windowSpan d k ≤ N → x ∉ (∅ : Finset ℕ) →
      (X N).prob (windowFailure θ b d k x) ≤ θ.windowConst a / (d:ℝ)^a := by
    intro x _ hf _
    rw [le_div_iff₀ hpos, mul_comm]
    exact h _ _ hf
  have hh := start_mean_le (X := X N) (span := windowSpan d k) (F := windowFailure θ b d k)
    ∅ (div_nonneg (θ.window_nonneg a) hpos.le) hx
  rw [card_empty, Nat.cast_zero, zero_div, add_zero] at hh
  simpa only [mul_comm _ ((d:ℝ)^a)] using (le_div_iff₀ hpos).mp hh

/-- Combine the remaining short-window estimates with the uniform
bounds above. There is no additional limiting argument for long words. -/
theorem finish {X : ℕ → Pilot} (hc : Cutoffs c ε θ) (hr : WindowRoom c ε θ)
    (hf : ∀ N, FiniteBounds c ε A θ N (X N)) (hrest : Remaining c θ X) :
    ExperimentBounds ε A θ X := by
  refine ⟨fun N => (hf N).values, long_limit X (fun N _ _ _ => (hf N).long), ?_⟩
  intro b d k ht a ha
  by_cases hk : 3 ≤ k
  · by_cases hs : d ≤ c.smallLimit
    · exact window_limit X ht.1 (fun N _ hfit =>
        window_zero (hf N).values hfit (small_exponent hc hr ht hs) b a)
    · obtain ⟨hm, hd⟩ := scale_of_large (show 0 < c.start by have := c.start_large; omega)
        (lt_of_not_ge hs)
      by_cases ht' : 2*c.t (Nat.clog 2 d) ≤ k
      · exact window_limit X ht.1 (fun N _ hfit =>
          ((hf N).window hm hd ht' hfit b a).trans (hr.2.2 a))
      · exact hrest b _ d k hm hd hk (lt_of_not_ge ht') a ha
  · have hh : (2:ℝ)^k ≤ θ.c1 := by
      refine le_trans ?_ hr.2.1
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show k ≤ 2 by omega)).trans (by norm_num)
    exact window_limit X ht.1 (fun N _ hfit => window_zero (hf N).values hfit hh b a)

#print axioms ArrayTail.finite
#print axioms small_exponent
#print axioms window_limit
#print axioms finish

end ForcedWord
