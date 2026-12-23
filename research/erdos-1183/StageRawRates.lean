import StageRawDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Numerical exponents for a single stage

The charge target is τ = 2^(-max(n,M)^0.89), with n = 2^i.
One eventual estimate on τ times the twenty-fourth power of the
larger scale gives the local lemma criterion, the γᵢ loss bound,
and the m^(-6) estimate through m = n^4. For larger m the block
comparison makes the exact separated product identity applicable.
-/

set_option autoImplicit false
open Finset PredictableSigns Real Filter
open scoped Classical Topology
noncomputable section

namespace StageRaw

/-- Exponential decay in a positive power dominates any fixed
polynomial. Both the power and its coefficient can be small. -/
theorem power_decay (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ => x ^ k * (2 : ℝ) ^ (-(b * x ^ a))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) / a)
    (log 2 * b) (mul_pos (log_pos (by norm_num)) hb)).comp (tendsto_rpow_atTop ha)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply]
  rw [← rpow_mul hx, mul_div_cancel₀ _ ha.ne', rpow_natCast,
    rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

theorem eventually_decay (k : ℕ) {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      (n : ℝ) ^ k * (2 : ℝ) ^ (-(b * (n : ℝ) ^ a)) ≤ δ := by
  obtain ⟨x, hx⟩ := eventually_atTop.mp ((power_decay k ha hb).eventually (ge_mem_nhds hδ))
  obtain ⟨m, hm⟩ := exists_nat_ge x
  exact ⟨m, fun n hn => hx n (hm.trans (Nat.cast_le.mpr hn))⟩

theorem eventually_power {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → c ≤ (n : ℝ) ^ a := by
  obtain ⟨x, hx⟩ := eventually_atTop.mp ((tendsto_rpow_atTop ha).eventually (eventually_ge_atTop c))
  obtain ⟨m, hm⟩ := exists_nat_ge x
  exact ⟨m, fun n hn => hx n (hm.trans (Nat.cast_le.mpr hn))⟩

theorem tau_pos (n M : ℕ) : 0 < tau n M := rpow_pos_of_pos (by norm_num) _

theorem gamma_pos (i : ℕ) : 0 < gamma i := by
  unfold gamma
  positivity

/-- Numerical conclusions used at stage i. The comparison of block
levels is written for the real subscripts before dyadic rounding. -/
structure Rates (i M : ℕ) : Prop where
  half : tau (2 ^ i) M ≤ 1 / 2
  survival : 1 ≤ 2 * exp (-(2 * tau (2 ^ i) M * (((2 ^ i) ^ 2 : ℕ) : ℝ)))
  loss : 2 * tau (2 ^ i) M ≤ log 2 * (gamma i / 2)
  small : ∀ m : ℕ, max (2 ^ i) M ≤ m → m ≤ (2 ^ i) ^ 4 →
    2 * tau (2 ^ i) M ≤ (m : ℝ) ^ (-6 : ℝ)
  large : ∀ m : ℕ, max (2 ^ i) M ≤ m → (2 ^ i) ^ 4 < m →
    ((2 ^ i : ℕ) : ℝ) < (m : ℝ) ^ (0.76 : ℝ) / 2 ∧
      2 * (((2 ^ i) ^ 2 : ℕ) : ℝ) ^ (1.001 : ℝ) < (m : ℝ) ^ (0.80 : ℝ) / 4

private theorem large_geometry {n m : ℕ} (hn : 1 ≤ n) (hm : n ^ 4 < m)
    (hl : 16 ≤ (m : ℝ) ^ (0.2 : ℝ)) :
    (n : ℝ) < (m : ℝ) ^ (0.76 : ℝ) / 2 ∧
      2 * ((n ^ 2 : ℕ) : ℝ) ^ (1.001 : ℝ) < (m : ℝ) ^ (0.80 : ℝ) / 4 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm0 := zero_lt_one.trans_le hm'
  have hnm : (n : ℝ) ≤ (m : ℝ) ^ (0.25 : ℝ) := by
    have h : (n : ℝ) ^ 4 ≤ m := by exact_mod_cast hm.le
    apply le_trans _ (rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 0.25))
    rw [← rpow_natCast_mul hp.le]
    norm_num
  have h₁ : (n : ℝ) * 16 ≤ (m : ℝ) ^ (0.76 : ℝ) := by
    apply le_trans (mul_le_mul hnm hl (by norm_num) (by positivity))
    rw [← rpow_add hm0]
    exact rpow_le_rpow_of_exponent_le hm' (by norm_num)
  have h₂ : ((n ^ 2 : ℕ) : ℝ) ^ (1.001 : ℝ) * 16 ≤ (m : ℝ) ^ (0.80 : ℝ) := by
    rw [Nat.cast_pow]
    apply le_trans (mul_le_mul (rpow_le_rpow (by positivity)
      (pow_le_pow_left₀ hp.le hnm 2) (by norm_num : (0 : ℝ) ≤ 1.001)) hl
      (by norm_num) (by positivity))
    rw [← rpow_mul_natCast hm0.le, ← rpow_mul hm0.le, ← rpow_add hm0]
    exact rpow_le_rpow_of_exponent_le hm' (by norm_num)
  have hnp : (0 : ℝ) < ((n ^ 2 : ℕ) : ℝ) ^ (1.001 : ℝ) := by positivity
  exact ⟨by linarith only [hp, h₁], by linarith only [hnp, h₂]⟩

/-- The same lower cutoff works for every stage. -/
theorem rates_eventually : ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ i : ℕ, Rates i M := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hlog' : log 2 ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨A, hA⟩ := eventually_decay 24 (by norm_num : (0 : ℝ) < 0.89)
    (b := 1) zero_lt_one (by positivity : (0 : ℝ) < log 2 / (4 * 10 ^ 8))
  obtain ⟨B, hB⟩ := eventually_power (by norm_num : (0 : ℝ) < 0.2) 16
  refine ⟨max A B, ?_⟩
  intro M hM i
  let n := (2 : ℕ) ^ i
  let t := max n M
  have hnt : n ≤ t := le_max_left _ _
  have hn : 1 ≤ n := Nat.one_le_two_pow
  have ht : (1 : ℝ) ≤ t := by exact_mod_cast hn.trans hnt
  have htau := tau_pos n M
  have hpow : 2 * tau n M * (t : ℝ) ^ 24 ≤ log 2 / (2 * 10 ^ 8) := by
    have hh := hA t (((le_max_left _ _).trans hM).trans (le_max_right _ _))
    rw [one_mul] at hh
    change (t : ℝ) ^ 24 * tau n M ≤ _ at hh
    linarith only [hh]
  have aux {z : ℝ} (hz : z ≤ (t : ℝ) ^ 24) :
      2 * tau n M * z ≤ log 2 / (2 * 10 ^ 8) :=
    (mul_le_mul_of_nonneg_left hz (by positivity)).trans hpow
  have hsq : ((n ^ 2 : ℕ) : ℝ) ≤ (t : ℝ) ^ 24 := by
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hnt) 2).trans
      (pow_le_pow_right₀ ht (by decide))
  constructor
  · change tau n M ≤ 1 / 2
    linarith only [hlog', aux (one_le_pow₀ ht)]
  · have hh : 2 * tau n M * ((n ^ 2 : ℕ) : ℝ) ≤ log 2 := by
      linarith only [aux hsq, hlog]
    calc
      1 = exp (log 2) * exp (-(log 2)) := by rw [← exp_add, add_neg_cancel, exp_zero]
      _ ≤ _ := by
        rw [exp_log (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hh)) (by norm_num)
  · have hi : i + 1 ≤ n := Nat.lt_two_pow_self
    have h₀ : ((i : ℝ) + 1) ^ 2 ≤ (t : ℝ) ^ 24 := by
      apply le_trans _ hsq
      exact_mod_cast Nat.pow_le_pow_left hi 2
    rw [gamma, div_right_comm (1 / 10 ^ 8 : ℝ), ← mul_div_assoc, le_div_iff₀ (by positivity)]
    change 2 * tau n M * ((i : ℝ) + 1) ^ 2 ≤ _
    linarith only [aux h₀]
  · intro m hm hupper
    have hm' : (0 : ℝ) < m := by
      exact zero_lt_one.trans_le (ht.trans (Nat.cast_le.mpr hm))
    have h₀ : (m : ℝ) ^ 6 ≤ (t : ℝ) ^ 24 := by
      have hh : (m : ℝ) ≤ (t : ℝ) ^ 4 := by
        exact_mod_cast hupper.trans (Nat.pow_le_pow_left hnt 4)
      apply le_trans (pow_le_pow_left₀ hm'.le hh 6)
      rw [← pow_mul]
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, rpow_neg hm'.le,
      rpow_natCast, ← one_div, le_div_iff₀ (by positivity)]
    change 2 * tau n M * (m : ℝ) ^ 6 ≤ _
    linarith only [aux h₀, hlog']
  · intro m hm hlarge
    exact large_geometry hn hlarge (hB m (((le_max_right _ _).trans hM).trans
      ((le_max_right _ _).trans hm)))

variable {V β : Type} [LinearOrder V] {A : Finset (Config V)}
  {g : Decision V} {q : V → β} {i m M : ℕ} {T U : Finset V} {a : V → ℝ}

theorem Rates.gamma_bound (h : Rates i M) (k : ℕ) :
    exp (2 * tau (2 ^ i) M * k) ≤ (2 : ℝ) ^ (gamma i * k / 2) := by
  rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h.loss (Nat.cast_nonneg k)]

theorem ProductLaw.unrestricted_gamma (h : ProductLaw A g q (tau (2 ^ i) M))
    (hr : Rates i M) (ha : ∀ v ∈ T, -1 ≤ a v ∧ a v ≤ 1) :
    mean A (gain g a T) ≤ (2 : ℝ) ^ (gamma i * T.card / 2) :=
  (h.unrestricted T a ha).trans (hr.gamma_bound T.card)

theorem ProductLaw.isolated_gamma (h : ProductLaw A g q (tau (2 ^ i) M))
    (hr : Rates i M) (hu : Isolated q T U) (ha : ∀ v ∈ T ∪ U, -1 ≤ a v ∧ a v ≤ 1) :
    mean A (gain g a (T ∪ U)) ≤ (2 : ℝ) ^ (gamma i * T.card / 2) :=
  (h.isolated T U a hu ha).trans (hr.gamma_bound T.card)

/-- Small scales need no restriction on the set of distinct sites.
At a larger scale use one requested site per reversal block. -/
theorem ProductLaw.separated_bound (h : ProductLaw A g q (tau (2 ^ i) M))
    (hr : Rates i M) (hm : max (2 ^ i) M ≤ m)
    (hsep : m ≤ (2 ^ i) ^ 4 ∨ Set.InjOn q T) (ha : ∀ v ∈ T, -1 ≤ a v ∧ a v ≤ 1) :
    mean A (gain g a T) ≤ exp ((m : ℝ) ^ (-6 : ℝ) * T.card) := by
  rcases hsep with hs | hs
  · exact (h.unrestricted T a ha).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (hr.small m hm hs) (Nat.cast_nonneg _)))
  · rw [h.separated T a hs, ← Real.exp_zero, exp_le_exp]
    positivity

/-- The partition labels may already incorporate rounding a scale up
to the next allowed dyadic value. Only coarsening is used. -/
def Nested (p : ℝ → V → β) : Prop :=
  ∀ r s : ℝ, r ≤ s → ∀ v w, p r v = p r w → p s v = p s w

def stageBlocks (p : ℝ → V → β) (n : ℕ) : V → β :=
  p (2 * ((n ^ 2 : ℕ) : ℝ) ^ (1.001 : ℝ))

def SeparatedAt (p : ℝ → V → β) (n m : ℕ) (T : Finset V) : Prop :=
  (m : ℝ) ^ (0.76 : ℝ) / 2 ≤ n ∨ Set.InjOn (p ((m : ℝ) ^ (0.80 : ℝ) / 4)) T

omit [LinearOrder V] in
theorem SeparatedAt.blocks {p : ℝ → V → β} (h : SeparatedAt p (2 ^ i) m T)
    (hr : Rates i M) (hm : max (2 ^ i) M ≤ m) (hn : Nested p) :
    m ≤ (2 ^ i) ^ 4 ∨ Set.InjOn (stageBlocks p (2 ^ i)) T := by
  by_cases hs : m ≤ (2 ^ i) ^ 4
  · exact Or.inl hs
  obtain ⟨h₁, h₂⟩ := hr.large m hm (lt_of_not_ge hs)
  refine Or.inr ?_
  intro x hx y hy he
  exact (h.resolve_left h₁.not_ge) hx hy (hn _ _ h₂.le x y he)

theorem ProductLaw.separated_at {p : ℝ → V → β}
    (h : ProductLaw A g (stageBlocks p (2 ^ i)) (tau (2 ^ i) M))
    (hr : Rates i M) (hm : max (2 ^ i) M ≤ m)
    (hn : Nested p) (hsep : SeparatedAt p (2 ^ i) m T)
    (ha : ∀ v ∈ T, -1 ≤ a v ∧ a v ≤ 1) :
    mean A (gain g a T) ≤ exp ((m : ℝ) ^ (-6 : ℝ) * T.card) :=
  h.separated_bound hr hm (hsep.blocks hr hm hn) ha

#print axioms power_decay
#print axioms rates_eventually
#print axioms ProductLaw.unrestricted_gamma
#print axioms ProductLaw.isolated_gamma
#print axioms ProductLaw.separated_at

end StageRaw
