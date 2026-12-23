import StageLawRoute
import MonitorListsStage
import StageRawRates
import LocalDeletionScales

/-!
# Factors in a window and factors on monitored words

The same real-valued function of an optional sign is used in the
deterministic cap and the ordered expectation. At inactive sites and
at deferrals both representations give one.
-/

set_option autoImplicit false
open Finset WindowMoment PredictableSigns
open MonitorLists (factor)
open scoped Classical
noncomputable section

namespace StageLaw.Signing

variable {V J I Y B Q R : Type} [LinearOrder J]
  (S : Signing J V I) {c : ℝ} {μ : Law (History J V)} {r : S.Ready}

def entry (c : ℝ) (b : Bool) (j : J) (n : I) (w : History J V × Y) :=
  MonitorLists.factor c b (S.read j n w.1)

theorem entry_eq (c : ℝ) (b : Bool) (j : J) (n : I) (w : History J V × Y) :
    S.entry c b j n w = S.factor (fun _ _ => if b then c else -c) j n w := by
  unfold entry read locked Signing.factor localFactor Z raw
  cases b <;> cases h : w.1 j (S.index j n) <;>
    cases hk : S.decision j (before S.base j w.1) (S.index j n) (w.1 j) <;>
    by_cases hu : S.active j (before S.base j w.1) n <;>
    simp [MonitorLists.factor,hu]

theorem entry_known (μ : Law (History J V)) (ν : Law Y) {i j : J} (hj : i < j)
    (c : ℝ) (b : Bool) (n : I) :
    (ForcedWord.joint μ ν).Observed (S.message j) (S.entry c b i n) := by
  rw [show S.entry (Y := Y) c b i n = _ from funext (S.entry_eq (Y := Y) c b i n)]
  exact S.factor_known μ ν hj _ n

theorem entry_bounds (hc : -1 < c ∧ c < 1) (b : Bool) (j : J) (n : I)
    (w : History J V × Y) :
    0 < S.entry c b j n w ∧ S.entry c b j n w < 2 :=
  MonitorLists.factor_bounds hc _ _

variable {S} [LinearOrder V] {block : J → V → B} {τ : J → ℝ}
  {q : V → Q} {j : J} {n : ℕ} {d : ℝ}

theorem Laws.entries (h : S.Laws block τ) (hr : S.Runs r μ) (ν : Law Y)
    (hj : j ∈ S.stages) (hc : -1 < c ∧ c < 1) (b : Bool)
    (hd : 0 ≤ d) (hs : Covers q (block j) (τ j) d)
    {U : Finset R} (z : R → I) (hU : U.card ≤ n)
    (hi : Set.InjOn (fun l => q (S.index j (z l))) U) :
    (ForcedWord.joint μ ν).GivenLE (S.message j)
      (fun w => ∏ l ∈ U, S.entry c b j (z l) w) (fun _ => Real.exp (d * n)) := by
  simp only [entry_eq]
  refine h.priced hr ν hj ?_ hd hs (z := z) hU hi
  intro _ _
  split <;> constructor <;> linarith [hc.1,hc.2]

#print axioms entry_eq
#print axioms entry_known
#print axioms Laws.entries
end StageLaw.Signing

end

/-!
# Aggregate overhead for every permitted stage range

An early stage costs at most m⁻⁶ at each site. A later stage is
charged its unrestricted cost 2τ. Multiplying the full stage loss
by (j+1)(j+2) leaves it bounded by 2. The aggregate log loss is
therefore at most 2, uniformly in the last stage and in the trial
length k ≤ m. A sentinel overhead of at most two can be included in
the same moment budget after increasing the lower scale cutoff.
-/

set_option autoImplicit false
open Finset Real StageRaw
open LocalDeletion.Marker.Scale (sum_budget step step_nonneg)
open scoped Classical
noncomputable section

namespace StageLaw

variable {m j k M : ℕ}

def short (m j : ℕ) : Prop := ((2^j:ℕ):ℝ) ≤ (m:ℝ) ^ (0.76:ℝ)

def price (M m j : ℕ) :=
  if short m j then (m:ℝ) ^ (-6:ℝ) else 2 * tau (2^j) M

def loss (M m k j : ℕ) := price M m j * ((m^2*k:ℕ):ℝ)

theorem price_nonneg (M m j : ℕ) : 0 ≤ price M m j := by
  unfold price
  split
  · positivity
  · exact mul_nonneg (by norm_num) (tau_pos _ _).le

/-- All constants here are independent of the scale and stage. -/
structure Cheap (M : ℕ) : Prop where
  raw : ∀ j, Rates j M
  decay : ∀ n ≥ M, (n:ℝ)^6 * tau n M ≤ 1/2
  room : ∀ m ≥ M, log 2 + 2 ≤ ((m^2:ℕ):ℝ) * log 2
  positive : 1 ≤ M

theorem cheap : ∃ M₀ : ℕ, ∀ M ≥ M₀, Cheap M := by
  obtain ⟨A,hA⟩ := rates_eventually
  obtain ⟨B,hB⟩ := eventually_decay 6 (by norm_num : (0:ℝ)<0.89)
    zero_lt_one (by norm_num : (0:ℝ)<1/2)
  obtain ⟨C,hC⟩ := eventually_power (by norm_num : (0:ℝ)<2) ((log 2 + 2) / log 2)
  refine ⟨A+B+C+1,fun M hM => ⟨hA M (by omega),?_,?_,by omega⟩⟩
  · intro n hn
    simpa only [tau, max_eq_left hn,one_mul] using hB n (by omega)
  · intro m hm
    have h := hC m (by omega)
    rw [rpow_two] at h
    rw [Nat.cast_pow]
    exact (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp h

private theorem stage_square (j : ℕ) :
    (j+1:ℝ)*(j+2:ℝ) ≤ 2*((2^j:ℕ):ℝ)^2 := by
  have hj : (j:ℝ)+1 ≤ ((2^j:ℕ):ℝ) := by exact_mod_cast (Nat.lt_two_pow_self : j<2^j)
  calc
    _ ≤ ((2^j:ℕ):ℝ) * (2*((2^j:ℕ):ℝ)) :=
      mul_le_mul hj (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity) (by positivity)
    _ = _ := by ring

private theorem step_iff {x y : ℝ} (hx : 0 ≤ x) :
    y ≤ 2 * step x ↔ y * ((x+1)*(x+2)) ≤ 2 := by
  have he : 2 * step x = 2 / ((x+1)*(x+2)) := by
    unfold step
    field_simp
    ring
  rw [he,le_div_iff₀ (by positivity)]

theorem short_le (hs : short m j) (hm : 1 ≤ (m:ℝ)) : 2^j ≤ m := by
  have he := hs.trans (rpow_le_rpow_of_exponent_le hm (by norm_num : (0.76:ℝ) ≤ 1))
  rw [rpow_one] at he
  exact_mod_cast he

private theorem long_le (hs : ¬short m j) (hm : 1 ≤ (m:ℝ)) :
    (m:ℝ)^3 ≤ ((2^j:ℕ):ℝ)^4 := by
  have he := rpow_le_rpow_of_exponent_le hm
    (by norm_num : ((3:ℕ):ℝ) ≤ (0.76:ℝ)*((4:ℕ):ℝ))
  rw [rpow_natCast,rpow_mul_natCast (Nat.cast_nonneg _)] at he
  exact he.trans (pow_le_pow_left₀ (by positivity) (le_of_not_ge hs) _)

theorem Cheap.site (h : Cheap M) (hm : M ≤ m) (hk : k ≤ m) (j : ℕ) :
    loss M m k j ≤ 2 * step j := by
  have hh : 1 ≤ (m:ℝ) := by exact_mod_cast h.positive.trans hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have hn : ((m^2*k:ℕ):ℝ) ≤ (m:ℝ)^3 := by
    rw [Nat.cast_mul,Nat.cast_pow,pow_succ]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by positivity)
  refine (step_iff (Nat.cast_nonneg _)).mpr ?_
  unfold loss
  have hp := price_nonneg M m j
  have hx := mul_le_mul
    (mul_le_mul_of_nonneg_left hn hp) (stage_square j) (by positivity) (by positivity)
  refine hx.trans ?_
  unfold price
  split
  · rename_i hs
    have hn' : ((2^j:ℕ):ℝ) ≤ m := Nat.cast_le.mpr (short_le hs hh)
    rw [rpow_neg hm0.le,show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,rpow_natCast]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn' 2)
        (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans ?_
    field_simp
    nlinarith
  · rename_i hs
    let n := max (2^j) M
    have hn' : ((2^j:ℕ):ℝ) ≤ n := Nat.cast_le.mpr (le_max_left _ _)
    have hu := (long_le hs hh).trans (pow_le_pow_left₀ (by positivity) hn' 4)
    have hv : tau (2^j) M = tau n M := by simp [tau,n]
    rw [hv]
    have ht := tau_pos n M
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn' 2)
        (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by positivity)).trans ?_
    linarith only [h.decay n (le_max_right _ _)]

theorem Cheap.total (h : Cheap M) (hm : M ≤ m) (hk : k ≤ m) (T : Finset ℕ) :
    log 2 + ∑ j ∈ T, loss M m k j ≤ ((m^2:ℕ):ℝ) * log 2 := by
  refine (add_le_add le_rfl ?_).trans (h.room m hm)
  apply sum_budget T id _ (by norm_num : (0:ℝ) ≤ 2)
  intro j
  simp only [id_eq]
  by_cases hj : j ∈ T
  · rw [sum_filter, sum_ite_eq',if_pos hj]
    exact h.site hm hk j
  · have hz : T.filter (fun i => i = j) = ∅ := by ext i; simp; aesop
    rw [hz,sum_empty]
    exact mul_nonneg (by norm_num) (step_nonneg (Nat.cast_nonneg _))

/-- The early class used for the word is coarser than the requested
dyadic block label. Late classes require only distinct site indices. -/
theorem Cheap.covers {V B Q : Type} {p : ℝ → V → B} {q : V → Q}
    (h : Cheap M) (hm : M ≤ m) (j : ℕ) (hn : Nested p)
    (hq : short m j → ∀ v w,
      p ((m:ℝ) ^ (0.80:ℝ) / 4) v = p ((m:ℝ) ^ (0.80:ℝ) / 4) w → q v = q w) :
    Signing.Covers q (stageBlocks p (2^j)) (tau (2^j) M) (price M m j) := by
  unfold price
  split
  · rename_i hs
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast h.positive.trans hm
    have hj := max_le (short_le hs hm') hm
    rcases le_or_gt m ((2^j)^4) with h₁ | h₁
    · exact Or.inl ((h.raw j).small m hj h₁)
    · have hl := ((h.raw j).large m hj h₁).2
      exact Signing.covers_of_coarse _ _ _ _
        (fun v w he => hq hs v w (hn _ _ hl.le v w he))
  · exact Or.inl le_rfl

#print axioms cheap
#print axioms Cheap.covers
#print axioms Cheap.total
end StageLaw

end
