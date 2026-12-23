import StageRawScale
import StageRawRates

/-!
# A common cutoff for the joint raw law

The exponent 0.91 in the per-scale incidence bounds absorbs the
polynomial costs of the witness tables and the number of local scales.
The resulting exponent 0.89 controls both the local lemma criterion
and the stage product estimates. All thresholds depend only on the
two constants in the polynomial table bound.
-/

set_option autoImplicit false
open Finset PredictableSigns StageBudgets Real
open scoped Classical
noncomputable section

namespace StageRaw

variable {C : ℝ} {d M i : ℕ}

/-- A cutoff condition independent of the input system and the stage. -/
structure Threshold (C : ℝ) (d M : ℕ) : Prop where
  nonnegative : 0 ≤ C
  rates : ∀ i, Rates i M
  cost : ∀ n : ℕ,
    (16 * C + 4) * ((max n M : ℕ) : ℝ) ^ (2 * d + 2) * allowance (max n M) ≤ tau n M

theorem threshold_eventually (hc : 0 ≤ C) (d : ℕ) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, Threshold C d M := by
  let K := 16 * C + 4
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨A, hA⟩ := eventually_decay (2 * d + 2) (by norm_num : (0 : ℝ) < 0.91)
    (by norm_num : (0 : ℝ) < 0.5) (one_div_pos.mpr hk)
  obtain ⟨B, hB⟩ := eventually_power (by norm_num : (0 : ℝ) < 0.02) 2
  obtain ⟨R, hR⟩ := rates_eventually
  refine ⟨max (max A B) (max R 1), ?_⟩
  intro M hM
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hM
  obtain ⟨ha, hb⟩ := max_le_iff.mp h₁
  obtain ⟨hr, hp⟩ := max_le_iff.mp h₂
  refine ⟨hc, hR M hr, ?_⟩
  intro n
  let t := max n M
  have hmt : M ≤ t := le_max_right _ _
  have ht : (0 : ℝ) < t := by exact_mod_cast hp.trans hmt
  let p := (2 : ℝ) ^ (-(0.5 * (t : ℝ) ^ (0.91 : ℝ)))
  have hp' : K * ((t : ℝ) ^ (2 * d + 2) * p) ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hk).mp (hA t (ha.trans hmt))
  have he : 2 * (t : ℝ) ^ (0.89 : ℝ) ≤ (t : ℝ) ^ (0.91 : ℝ) := by
    apply le_trans (mul_le_mul_of_nonneg_right (hB t (hb.trans hmt)) (by positivity))
    rw [← rpow_add ht]
    norm_num
  have hτ : p ≤ tau n M := by
    change (2 : ℝ) ^ (-(0.5 * (t : ℝ) ^ (0.91 : ℝ))) ≤
      2 ^ (-(t : ℝ) ^ (0.89 : ℝ))
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [he])
  have heq : allowance t = p * p := by
    unfold p allowance
    rw [← rpow_add (by norm_num)]
    congr 1
    ring
  change K * (t : ℝ) ^ (2 * d + 2) * allowance t ≤ _
  rw [heq, ← mul_assoc, mul_assoc K]
  exact (mul_le_of_le_one_left (by unfold p; positivity) hp').trans hτ

/-- Each single-scale support is contained in one block at the
prescribed level for that scale. Only equality of labels is used. -/
def ScaleBlocks {V I β : Type} (p : ℝ → V → β) (S : Finset I)
    (U : I → Finset V) (s : I → ℕ) : Prop :=
  ∀ i ∈ S, ∀ v ∈ U i, ∀ w ∈ U i,
    p (2 * (s i : ℝ) ^ (1.001 : ℝ)) v = p (2 * (s i : ℝ) ^ (1.001 : ℝ)) w

theorem ScaleBlocks.within {V I β : Type} {p : ℝ → V → β} {S : Finset I}
    {U : I → Finset V} {s : I → ℕ} {n : ℕ} (h : ScaleBlocks p S U s)
    (hp : Nested p) (hs : ∀ i ∈ S, s i ≤ n ^ 2) :
    WithinBlocks (stageBlocks p n) S U := by
  intro i hi v hv w hw
  have hle := rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (hs i hi))
    (by norm_num : (0 : ℝ) ≤ 1.001)
  exact hp _ _ (mul_le_mul_of_nonneg_left hle zero_le_two) v w (h i hi v hv w hw)

variable {V I J β : Type} [Fintype V] [LinearOrder V]
  {P : Stage V I ℝ} {D : I → Plan V} {t : Plan V}
  {L : Finset I} {bad : J → Finset (Config V)} {F : Finset J} {U : J → Finset V}
  {s : I → ℕ} {r : J → ℕ} {q : V → β}

theorem ScaleInput.total {n : ℕ}
    (h : ScaleInput n M C d P D L bad F U s r)
    (hM : Threshold C d M) (hn : 1 ≤ n) (v : V) :
    incidence P D L bad F U v ≤ tau n M :=
  (h.incidence_bound hM.nonnegative hn v).trans (hM.cost n)

/-- The stage law requires the per-scale input bounds and plan
geometry. There is no remaining local lemma or charge assumption. -/
theorem ScaleInput.table_law [LinearOrder β]
    (h : ScaleInput (2 ^ i) M C d P D L bad F U s r)
    (hM : Threshold C d M) (ht : t.sites.Pairwise (· < ·))
    (hp : PlanBlocks t q) (hq : Monotone q) (hd : ∀ i ∈ L, (D i).Inside t)
    (hl : WithinBlocks q L (fun i => rowSupport (P.row i)))
    (hr : WithinBlocks q F U)
    (hs : Localized bad F U) (hsym : SymmetricFamily bad F U)
    (hempty : ∀ j ∈ F, ¬(U j).Nonempty → bad j = ∅) :
    TableLaw P t D L bad F q (tau (2 ^ i) M) :=
  StageRaw.table_law P D L bad F U ht hp hq hd hl hr hs hsym hempty
    (fun i hi => (h.row_size i hi).trans (h.row_range i hi).2)
    (fun j hj => (h.raw_size j hj).trans (h.raw_range j hj).2)
    (h.total hM Nat.one_le_two_pow) (tau_pos _ _).le
    (hM.rates i).half (hM.rates i).survival

#print axioms threshold_eventually
#print axioms ScaleBlocks.within
#print axioms ScaleInput.total
#print axioms ScaleInput.table_law

end StageRaw
