import PilotTransferPeriodic

/-!
# From growing interval experiments to simultaneous finite tests

At fixed radius R a long test fitting in the box has at least two
terms, so both its step and its length are at most 2R+1. For a window
the same bounds follow from its span k*d. For a > 2R+1 the factors
in the scaled probability bounds are at most 2^(a*a) and a^a. Adding
these quantities to the respective constants before choosing the
radius leaves only finitely many decay exponents to approximate.

Thus a single sufficiently long cyclically shifted experiment supplies
the desired finite law for both targets, without any effective rates or
a passage to a probability measure on infinite sequences.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotTransfer

variable {θ : Params} {ε A : ℝ} {R d k span : ℕ} {x : ℤ}

theorem Fits.span_le (h : Fits R x span) : span ≤ 2 * R + 1 := by
  unfold Fits at h
  omega

theorem Long.two_le (h : Long ε θ d k) (hε : 0 < ε) : 2 ≤ k := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from h.1)
  have hl := Real.logb_pos (by norm_num : (1 : ℝ) < 2)
    (by linarith : (1 : ℝ) < 2 * d)
  have hcut := h.2.2
  unfold cutoff at hcut
  have hk : (1 : ℝ) < k := by linarith [mul_pos hε hl, θ.c0_min]
  exact_mod_cast hk

theorem Long.bounds (h : Long ε θ d k) (hε : 0 < ε) (hf : Fits R x (apSpan d k)) :
    d ≤ 2 * R + 1 ∧ k ≤ 2 * R + 1 := by
  have hk := h.two_le hε
  have h₁ := Nat.le_mul_of_pos_left d (show 0 < k - 1 by omega)
  have h₂ := Nat.le_mul_of_pos_right (k - 1) h.1
  have h₃ := hf.span_le
  unfold apSpan at h₃
  omega

theorem Short.bounds (h : Short ε θ d k) (hf : Fits R x (windowSpan d k)) :
    d ≤ 2 * R + 1 ∧ k ≤ 2 * R + 1 :=
  ⟨(Nat.le_mul_of_pos_left d h.2.1).trans hf.span_le,
    (Nat.le_mul_of_pos_right k h.1).trans hf.span_le⟩

/-- Only the two functions of the exponent are enlarged. The thresholds,
pilot alphabet and all test events stay fixed. -/
def Params.enlarge (θ : Params) : Params :=
  { θ with
    longConst := fun a => θ.longConst a + 2 + (2 : ℝ) ^ (a * a)
    windowConst := fun a => θ.windowConst a + 2 + (a : ℝ) ^ a
    long_nonneg := fun a => add_nonneg (add_nonneg (θ.long_nonneg a) (by norm_num))
      (pow_nonneg (by norm_num) _)
    window_nonneg := fun a => add_nonneg (add_nonneg (θ.window_nonneg a) (by norm_num))
      (pow_nonneg (Nat.cast_nonneg _) _) }

private theorem finite_threshold (L : ℕ) (P : Bool → ℕ → ℕ → ℕ → ℕ → Prop)
    (h : ∀ b d k a, ∃ M : ℕ, ∀ N ≥ M, P b d k a N) :
    ∃ M : ℕ, ∀ N ≥ M, ∀ b d k a, d ≤ L → k ≤ L → a ≤ L → P b d k a N := by
  choose m hm using h
  let t := fun q : Bool × Fin (L + 1) × Fin (L + 1) × Fin (L + 1) =>
    m q.1 q.2.1.val q.2.2.1.val q.2.2.2.val
  refine ⟨univ.sup t, ?_⟩
  intro N hN b d k a hd hk ha
  let q : Bool × Fin (L + 1) × Fin (L + 1) × Fin (L + 1) :=
    (b, ⟨d, Nat.lt_succ_of_le hd⟩, ⟨k, Nat.lt_succ_of_le hk⟩, ⟨a, Nat.lt_succ_of_le ha⟩)
  exact hm b d k a N ((Finset.le_sup (f := t) (mem_univ q)).trans hN)

variable {X : ℕ → Pilot}

/-- A common threshold for finitely many choices of step, length and
exponent, valid for either color at all integer origins. -/
private theorem experiment_threshold (h : ExperimentBounds ε A θ X) (L : ℕ) :
    ∃ M : ℕ, ∀ N ≥ M, ∀ (b : Bool) (d k a : ℕ), d ≤ L → k ≤ L → a ≤ L →
      ∀ hN : 0 < N, 0 < a →
      (Long ε θ d k → ∀ x : ℤ, (2 : ℝ) ^ (a * k) *
        ((X N).cyclic N hN).prob (longFailure A b d k x) ≤ θ.longConst a + 2) ∧
      (Short ε θ d k → ∀ x : ℤ, (d : ℝ) ^ a *
        ((X N).cyclic N hN).prob (windowFailure θ b d k x) ≤ θ.windowConst a + 2) := by
  apply finite_threshold
  intro b d k a
  by_cases ha : 0 < a
  · by_cases hl : Long ε θ d k
    · obtain ⟨M, hm⟩ := (long_local A b d k).eventually_cyclic_le
        (pow_nonneg (by norm_num) _) (h.long b d k hl a ha)
      refine ⟨M, ?_⟩
      intro N hM hN _
      exact ⟨fun _ => hm N hM hN, fun hs => (hl.2.2.not_gt hs.2.2).elim⟩
    · by_cases hs : Short ε θ d k
      · obtain ⟨M, hm⟩ := (window_local θ b d k).eventually_cyclic_le
          (pow_nonneg (Nat.cast_nonneg _) _) (h.short b d k hs a ha)
        refine ⟨M, ?_⟩
        intro N hM hN _
        exact ⟨fun h' => (hl h').elim, fun _ => hm N hM hN⟩
      · exact ⟨0, fun _ _ _ _ => ⟨fun h' => (hl h').elim, fun h' => (hs h').elim⟩⟩
  · exact ⟨0, fun _ _ _ ha' => (ha ha').elim⟩

/-- The exponent-dependent enlargement is made once for every box. -/
theorem ExperimentBounds.construction (h : ExperimentBounds ε A θ X) (hε : 0 < ε) :
    ConstructionAt ε A θ.enlarge := by
  intro R
  obtain ⟨M, hm⟩ := experiment_threshold h (2 * R + 1)
  let N := M + 1
  have hN : 0 < N := Nat.succ_pos _
  let Y := (X N).cyclic N hN
  refine ⟨Y, (X N).cyclic_stationary hN, (h.values N).cyclic hN, ?_⟩
  intro b
  constructor
  · intro x d k hl hf a ha
    obtain ⟨hd, hk⟩ := hl.bounds hε hf
    change (2 : ℝ) ^ (a * k) * Y.prob (longFailure A b d k x) ≤
      θ.longConst a + 2 + (2 : ℝ) ^ (a * a)
    by_cases hb : a ≤ 2 * R + 1
    · have hh := (hm N (Nat.le_succ M) b d k a hd hk hb hN ha).1 hl x
      exact hh.trans (le_add_of_nonneg_right (pow_nonneg (by norm_num) _))
    · have hk' : k ≤ a := by omega
      calc
        _ ≤ (2 : ℝ) ^ (a * k) := mul_le_of_le_one_right
          (pow_nonneg (by norm_num) _) (Y.prob_le_one _)
        _ ≤ (2 : ℝ) ^ (a * a) :=
          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left a hk')
        _ ≤ _ := le_add_of_nonneg_left (add_nonneg (θ.long_nonneg a) (by norm_num))
  · intro x d k hs hf a ha
    obtain ⟨hd, hk⟩ := hs.bounds hf
    change (d : ℝ) ^ a * Y.prob (windowFailure θ b d k x) ≤
      θ.windowConst a + 2 + (a : ℝ) ^ a
    by_cases hb : a ≤ 2 * R + 1
    · have hh := (hm N (Nat.le_succ M) b d k a hd hk hb hN ha).2 hs x
      exact hh.trans (le_add_of_nonneg_right (pow_nonneg (Nat.cast_nonneg _) _))
    · have hd' : d ≤ a := by omega
      calc
        _ ≤ (d : ℝ) ^ a := mul_le_of_le_one_right
          (pow_nonneg (Nat.cast_nonneg _) _) (Y.prob_le_one _)
        _ ≤ (a : ℝ) ^ a :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd') _
        _ ≤ _ := le_add_of_nonneg_left (add_nonneg (θ.window_nonneg a) (by norm_num))

theorem construction_of_experiments (h : Experiments) : Construction := by
  intro ε A hε he hA
  obtain ⟨θ, X, hb⟩ := h ε A hε he hA
  exact ⟨θ.enlarge, hb.construction hε⟩

#print axioms ExperimentBounds.construction
#print axioms construction_of_experiments

end PilotTransfer
