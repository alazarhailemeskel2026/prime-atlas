import PilotTransferConstruction
import PilotTransferIdeals

/-!
# The reduction from finite pilot estimates to linear growth

The only substantial inputs to order_of_experiments are the finite
transfer estimate and the asymptotic estimates on growing interval
experiments. The pilot can vary with the dimension. For a fixed dimension
both colors use one law and the same conditional distribution of words.

A weighted form of the transfer hypothesis is included to isolate the
last step of the mask argument. Averaging the sum of the translates of
the origin weight is justified here by a finite sum identity.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotTransfer

variable {ε A : ℝ} {θ : Params} {X : Pilot} {N : ℕ}

/-- Recover the long-test estimate for an arbitrary real exponent
from the next integer exponent, with the corresponding constant. -/
theorem Tests.long_real {R : ℕ} {b : Bool} (h : Tests ε A θ R b X)
    {d k : ℕ} {x : ℤ} (hl : Long ε θ d k) (hf : Fits R x (apSpan d k))
    {a : ℝ} (ha : 0 < a) :
    X.prob (longFailure A b d k x) ≤
      θ.longConst ⌈a⌉₊ * (2 : ℝ) ^ (-(a * k)) := by
  have hh := h.long x d k hl hf ⌈a⌉₊ (Nat.ceil_pos.mpr ha)
  have hp : 0 < (2 : ℝ) ^ (⌈a⌉₊ * k) := pow_pos (by norm_num) _
  calc
    _ ≤ θ.longConst ⌈a⌉₊ / (2 : ℝ) ^ (⌈a⌉₊ * k) := by
      rw [le_div_iff₀ hp, mul_comm]
      exact hh
    _ = θ.longConst ⌈a⌉₊ * (2 : ℝ) ^ (-((⌈a⌉₊ : ℝ) * k)) := by
      rw [Real.rpow_neg (by norm_num), ← Nat.cast_mul, Real.rpow_natCast, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (neg_le_neg (mul_le_mul_of_nonneg_right (Nat.le_ceil a) (Nat.cast_nonneg _))))
      (θ.long_nonneg _)

/-- The full-window test has its own constants at each exponent. -/
theorem Tests.short_real {R : ℕ} {b : Bool} (h : Tests ε A θ R b X)
    {d k : ℕ} {x : ℤ} (hs : Short ε θ d k) (hf : Fits R x (windowSpan d k))
    {a : ℝ} (ha : 0 < a) :
    X.prob (windowFailure θ b d k x) ≤
      θ.windowConst ⌈a⌉₊ * (d : ℝ) ^ (-a) := by
  have hh := h.short x d k hs hf ⌈a⌉₊ (Nat.ceil_pos.mpr ha)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hs.1)
  have hp : 0 < (d : ℝ) ^ ⌈a⌉₊ := pow_pos (zero_lt_one.trans_le hd) _
  calc
    _ ≤ θ.windowConst ⌈a⌉₊ / (d : ℝ) ^ ⌈a⌉₊ := by
      rw [le_div_iff₀ hp, mul_comm]
      exact hh
    _ = θ.windowConst ⌈a⌉₊ * (d : ℝ) ^ (-(⌈a⌉₊ : ℝ)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd (neg_le_neg (Nat.le_ceil a)))
      (θ.window_nonneg _)


/-- Sum of translates of the weight at the origin, on [l,l+N). -/
def intervalWeight (G : Profile → ℝ) (l : ℤ) (N : ℕ) (P : Profile) : ℝ :=
  ∑ i ∈ range N, G (translate (l + i) P)

theorem Pilot.Stationary.intervalWeight_mean (hs : X.Stationary)
    (G : Profile → ℝ) (l : ℤ) (N : ℕ) :
    X.expect (intervalWeight G l N) = N * X.expect G := by
  unfold intervalWeight
  rw [Pilot.expect_sum]
  simp_rw [hs _ G]
  rw [sum_const, card_range, nsmul_eq_mul]

/-- Averaging the singleton-mask estimate for the specified color. -/
theorem expectedMax_of_weight (hs : X.Stationary) {b : Bool} {K B : ℝ}
    (hk : 0 ≤ K) {G : Profile → ℝ} (hg : X.expect G ≤ B)
    (hw : ∀ ω ∈ X.support,
      wordMean (X.profile ω) (fun w : Word N => (wordMax b w : ℝ)) ≤
        K * intervalWeight G 0 N (X.profile ω)) :
    expectedMax X b N ≤ K * B * N := by
  unfold expectedMax jointMean
  calc
    _ ≤ X.expect (fun P => K * intervalWeight G 0 N P) :=
      Pilot.expect_mono (f := fun P => wordMean P (fun w : Word N => (wordMax b w : ℝ))) hw
    _ = K * (N * X.expect G) := by rw [Pilot.expect_const_mul, hs.intervalWeight_mean]
    _ ≤ K * (N * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) hk
    _ = K * B * N := by ring

/-- Sufficient conditional statement, with constants chosen after both
functions of the exponent in θ. The origin weight may depend on the
color, the law and the length. Its mean bound must be uniform. -/
def WeightedTransferAt (ε A : ℝ) (θ : Params) : Prop :=
  ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ ∀ n : ℕ, ∃ R ≥ n, ∀ (X : Pilot) (b : Bool),
    X.Stationary → InRange θ X → Tests ε A θ R b X →
      ∃ G : Profile → ℝ, X.expect G ≤ B ∧ ∀ ω ∈ X.support,
        wordMean (X.profile ω) (fun w : Word (n + 1) => (wordMax b w : ℝ)) ≤
          K * intervalWeight G 0 (n + 1) (X.profile ω)

theorem WeightedTransferAt.transfer (h : WeightedTransferAt ε A θ) :
    TransferAt ε A θ := by
  obtain ⟨K, B, hk, hb, hw⟩ := h
  refine ⟨K * B, mul_nonneg hk hb, ?_⟩
  intro n
  obtain ⟨R, hr, he⟩ := hw n
  refine ⟨R, hr, ?_⟩
  intro X b hs hv ht
  obtain ⟨G, hg, hm⟩ := he X b hs hv ht
  simpa only [Nat.cast_add, Nat.cast_one] using expectedMax_of_weight hs hk hg hm

/-- The two expected maxima are combined before selecting the rank word.
The selected word has positive probability in the joint experiment. -/
theorem paired_word {n C : ℕ} {K : ℝ} (hv : InRange θ X) (hc : 2 * K ≤ C)
    (h : ∀ b, expectedMax X b (n + 1) ≤ K * ((n : ℝ) + 1)) :
    ∃ w : Word (n + 1), 0 < jointWeight X w ∧
      LinearWord.M (LinearWord.rankFin w) true +
      LinearWord.M (LinearWord.rankFin w) false ≤ C * (n + 1) := by
  let f := fun (b : Bool) (w : Word (n + 1)) => (wordMax b w : ℝ)
  have hm : jointMean X (fun w => f true w + f false w) ≤ C * ((n : ℝ) + 1) := by
    rw [jointMean_add]
    calc
      _ ≤ K * ((n : ℝ) + 1) + K * ((n : ℝ) + 1) := add_le_add (h true) (h false)
      _ = 2 * K * ((n : ℝ) + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  obtain ⟨w, hp, hw⟩ := exists_word hv hm
  refine ⟨w, hp, ?_⟩
  simp only [f, wordMax_eq_M] at hw
  exact_mod_cast hw

/-- Matching hypotheses at just one choice of parameters suffice.
K is fixed before the dimension. The padding R may depend on it. -/
theorem finite_at (ht : TransferAt ε A θ) (hc : ConstructionAt ε A θ) :
    ∃ C : ℕ, LinearWord.FiniteLinear C := by
  obtain ⟨K, _, hK⟩ := ht
  obtain ⟨C, hC⟩ := exists_nat_ge (2 * K)
  refine ⟨C, ?_⟩
  intro n
  obtain ⟨R, _, hR⟩ := hK n
  obtain ⟨X, hs, hv, hgood⟩ := hc R
  obtain ⟨w, _, hw⟩ := paired_word (n := n) hv.inRange hC
    (fun b => hR X b hs hv.inRange (hgood b))
  exact ⟨w, hw⟩

/-- First choose the cutoff parameters, then take the construction's
constants, and only then obtain a uniform bound from the transfer. -/
theorem finite_of_transfer (ht : Transfer) (hc : Construction) :
    ∃ C : ℕ, LinearWord.FiniteLinear C := by
  obtain ⟨ε₀, A₀, he, h⟩ := ht
  let ε := min ε₀ 1 / 2
  let A := max A₀ 100 + 1
  have he' : 0 < ε := half_pos (lt_min he zero_lt_one)
  have he₀ : ε < ε₀ := (half_lt_self (lt_min he zero_lt_one)).trans_le (min_le_left _ _)
  have he₁ : ε < 1 := (half_lt_self (lt_min he zero_lt_one)).trans_le (min_le_right _ _)
  have hA₀ : A₀ < A := (le_max_left _ _).trans_lt (lt_add_one _)
  have hA₁ : 100 < A := (le_max_right _ _).trans_lt (lt_add_one _)
  obtain ⟨θ, hθ⟩ := hc ε A he' he₁ hA₁
  exact finite_at (h ε A he' he₀ hA₀ θ) hθ

theorem linear_of_transfer (ht : Transfer) (hc : Construction) :
    ∃ (C : ℕ) (w : LinearWord.Word), ∀ n : ℕ,
      LinearWord.M (LinearWord.rank w n) true + LinearWord.M (LinearWord.rank w n) false
        ≤ C * (n + 1) ∧ (n + 2) / 2 ≤ Erdos1183.f n ∧ Erdos1183.f n ≤ C * (n + 1) := by
  obtain ⟨C, h⟩ := finite_of_transfer ht hc
  exact ⟨C, LinearWord.linear_of_finite h⟩

theorem order_of_transfer (ht : Transfer) (hc : Construction) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      n ≤ 2 * Erdos1183.f n ∧ Erdos1183.f n ≤ (2 * C) * n := by
  obtain ⟨C, h⟩ := finite_of_transfer ht hc
  exact ⟨C, LinearWord.order_of_finite h⟩

/-- Finite interval experiments suffice for the single infinite word. -/
theorem linear_of_experiments (ht : Transfer) (he : Experiments) :
    ∃ (C : ℕ) (w : LinearWord.Word), ∀ n : ℕ,
      LinearWord.M (LinearWord.rank w n) true + LinearWord.M (LinearWord.rank w n) false
        ≤ C * (n + 1) ∧ (n + 2) / 2 ≤ Erdos1183.f n ∧ Erdos1183.f n ≤ C * (n + 1) :=
  linear_of_transfer ht (construction_of_experiments he)

/-- The two-sided bound on the original extremal function uses the
same finite hypotheses. -/
theorem order_of_experiments (ht : Transfer) (he : Experiments) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      n ≤ 2 * Erdos1183.f n ∧ Erdos1183.f n ≤ (2 * C) * n :=
  order_of_transfer ht (construction_of_experiments he)

#print axioms Tests.long_real
#print axioms Tests.short_real
#print axioms WeightedTransferAt.transfer
#print axioms paired_word
#print axioms finite_of_transfer
#print axioms order_of_transfer
#print axioms linear_of_experiments
#print axioms order_of_experiments

end PilotTransfer
