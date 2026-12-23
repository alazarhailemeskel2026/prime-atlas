import StageChainSupport
import StageChainScale
import StageChainCostRates

/-!
# Block penalties and the total price of each row class

At large separated scales a support meets each reversal block at most
once. For a smaller scale the raw-law rate and the cubic size bound
control its price. Unseparated rows spend their prescribed gamma loss.
These comparisons use only the row cap, the table length, and the
support geometry at the current stage.
-/

set_option autoImplicit false
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace StageChain
open StageBudgets PredictableSigns StageRaw Powers

variable {V I β : Type} [LinearOrder V] [Fintype V] [DecidableEq I]
  {P : Stage V I ℝ} {D : I → Plan V} {F : Finset I} {q : V → β}
  {p : ℝ → V → β} {C K : ℝ} {v : V} {m : I → ℕ} {j d M s : ℕ}
  {sheet sep : I → Prop}

omit [Fintype V] [LinearOrder V] in
theorem penalty_separated (R : Rates j M) (hK : 0 ≤ K) (T : Finset V)
    (hs : max (2^j) M ≤ s) (hsep : s ≤ (2^j)^4 ∨ Set.InjOn q T)
    (ht : (T.card:ℝ) ≤ K * (s:ℝ)^3) :
    penalty q (tau (2^j) M) T ≤ exp K := by
  rcases hsep with hu|hu
  · have h1 : 1 ≤ s := Nat.one_le_two_pow.trans ((le_max_left _ _).trans hs)
    have hx : 1 ≤ (s:ℝ) := by exact_mod_cast h1
    have hp : 0 < (s:ℝ) := zero_lt_one.trans_le hx
    have he : (s:ℝ)^(-6:ℝ) * (s:ℝ)^3 ≤ 1 := by
      rw [← rpow_natCast,← rpow_add hp]
      exact (rpow_le_rpow_of_exponent_le hx (by norm_num : (-6:ℝ)+(↑(3:ℕ):ℝ) ≤ 0)).trans_eq
        (rpow_zero _)
    refine (penalty_le q (tau_pos _ _).le T).trans (exp_le_exp.mpr ?_)
    refine (mul_le_mul (R.small s hs hu) ht (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right hK he
  · rw [penalty,if_pos hu]
    exact one_le_exp_iff.mpr hK

theorem RowData.penalty_le_adjusted (H : RowData P p j M m sheet sep C)
    (R : Rates j M) (N : Nested p) (hK : 1 ≤ K) (hCK : C ≤ K) (i : I)
    (hi : i ∈ P.priority) :
    penalty (stageBlocks p (2^j)) (tau (2^j) M) (supp P i) ≤
      exp K * (if sep i then 1 else loss j P i) := by
  have h₀ := zero_le_one.trans hK
  by_cases h : sep i
  · rw [if_pos h,mul_one]
    exact penalty_separated R h₀ _ (H.lower i hi)
      ((H.separated i hi h).blocks R (H.lower i hi) N) (H.support hK hCK i hi)
  · rw [if_neg h]
    refine le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans (loss_ge j P i))
      (one_le_exp_iff.mpr h₀))
    refine ((penalty_le _ (tau_pos _ _).le _).trans (R.gamma_bound _)).trans ?_
    exact rpow_le_rpow_of_exponent_le (by norm_num)
      (half_le_self (mul_nonneg (gamma_pos _).le (Nat.cast_nonneg _)))

theorem RowData.price_le (H : RowData P p j M m sheet sep C)
    (R : Rates j M) (N : Nested p) (hK : 1 ≤ K) (hCK : C ≤ K)
    (B : Lengths P D m K d) (i : I) (hi : i ∈ P.priority) :
    price P D (stageBlocks p (2^j)) (tau (2^j) M) i ≤
      multiplier K d (m i) * adjusted P j sep i := by
  have he := H.penalty_le_adjusted R N hK hCK i hi
  have hc := (cap_pos P i).le
  have h₀ := zero_le_one.trans hK
  have hsize : rowCharge (P.row i) (D i) / 2 ≤
      4 * (K * (m i:ℝ)^d) / (P.row i).cap / 2 := by
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (B i hi) (by norm_num)) hc) (by norm_num)
  unfold price
  refine (mul_le_mul hsize he (penalty_pos _ _ _).le (by positivity)).trans_eq ?_
  unfold multiplier adjusted
  ring

theorem RowData.price_sum (H : RowData P p j M m sheet sep C)
    (R : Rates j M) (N : Nested p) (hK : 1 ≤ K) (hCK : C ≤ K)
    (B : Lengths P D m K d) (hF : F ⊆ slice P P.priority.toFinset m v s) :
    (∑ i ∈ F, price P D (stageBlocks p (2^j)) (tau (2^j) M) i) ≤
      multiplier K d s * ∑ i ∈ F, adjusted P j sep i := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hip,_,his⟩ := slice_mem.mp (hF hi)
  rw [← his]
  exact H.price_le R N hK hCK B i (List.mem_toFinset.mp hip)

theorem RowData.total_cost (H : RowData P p j M m sheet sep C)
    (v : V) (s : ℕ) (hs : max (2^j) M ≤ s) :
    (∑ i ∈ slice P P.priority.toFinset m v s, adjusted P j sep i) ≤ 3 * allowance s := by
  let F := slice P P.priority.toFinset m v s
  have h₁ : 1 ≤ s := Nat.one_le_two_pow.trans ((le_max_left _ _).trans hs)
  change (∑ i ∈ F, adjusted P j sep i) ≤ _
  rw [← sum_filter_add_sum_filter_not F sheet,show (3:ℝ) = 1 + 2 by norm_num,
    add_mul,one_mul]
  apply add_le_add
  · refine (H.sheet_cost (v := v) hs _ (filter_subset _ F)
      (fun _ hi => (mem_filter.mp hi).2)).trans (list_le h₁)
  · exact H.nonsheet_cost (v := v) hs _ (filter_subset _ F)
      (fun _ hi => (mem_filter.mp hi).2)

theorem RowData.slices (H : RowData P p j M m sheet sep C)
    (F : Finset I) (hF : F ⊆ P.priority.toFinset) (v : V) (s : ℕ)
    (hne : (slice P F m v s).Nonempty) : max (2 ^ j) M ≤ s := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨hif,_,his⟩ := slice_mem.mp hi
  exact (H.lower i (List.mem_toFinset.mp (hF hif))).trans_eq his

theorem RowData.all_prices (H : RowData P p j M m sheet sep C)
    (R : Rates j M) (N : Nested p) (hK : Calibrated K d M) (hCK : C ≤ K)
    (B : Lengths P D m K d) (v : V) (s : ℕ) :
    (∑ i ∈ slice P P.priority.toFinset m v s,
      price P D (stageBlocks p (2^j)) (tau (2^j) M) i) ≤ rate s := by
  rcases (slice P P.priority.toFinset m v s).eq_empty_or_nonempty with he|he
  · rw [he,sum_empty]
    exact (exp_pos _).le
  have hs := H.slices _ (fun _ hi => hi) v s he
  have h₁ : 1 ≤ s := Nat.one_le_two_pow.trans ((le_max_left _ _).trans hs)
  have hm := (multiplier_pos (zero_lt_one.trans_le hK.one) d h₁).le
  refine (H.price_sum R N hK.one hCK B (v:=v) (s:=s) (fun _ hi => hi)).trans ?_
  exact (mul_le_mul_of_nonneg_left (H.total_cost v s hs) hm).trans
    (hK.ordinary s ((le_max_right _ _).trans hs))

theorem RowData.extra_prices (H : RowData P p j M m sheet sep C)
    (R : Rates j M) (N : Nested p) (hK : Calibrated K d M) (hCK : C ≤ K)
    (B : Lengths P D m K d) (v : V) (s : ℕ) (hu : s ≤ (2^j)^2) :
    (∑ i ∈ slice P (external P (locals P m sheet (2^j))) m v s,
      price P D (stageBlocks p (2^j)) (tau (2^j) M) i) ≤ fast s := by
  let E := external P (locals P m sheet (2^j))
  let F := slice P E m v s
  change (∑ i ∈ F, price P D (stageBlocks p (2^j)) (tau (2^j) M) i) ≤ _
  rcases F.eq_empty_or_nonempty with he|he
  · rw [he,sum_empty]
    exact (exp_pos _).le
  have hs := H.slices E sdiff_subset v s he
  have h₁ : 1 ≤ s := Nat.one_le_two_pow.trans ((le_max_left _ _).trans hs)
  have hm := (multiplier_pos (zero_lt_one.trans_le hK.one) d h₁).le
  have hF : F ⊆ slice P P.priority.toFinset m v s := by
    intro i hi
    obtain ⟨hi,hr⟩ := slice_mem.mp hi
    exact slice_mem.mpr ⟨(mem_sdiff.mp hi).1,hr⟩
  have hsheet (i : I) (hi : i ∈ F) : sheet i := by
    obtain ⟨hi,_,his⟩ := slice_mem.mp hi
    obtain ⟨hip,hn⟩ := mem_sdiff.mp hi
    by_contra h
    exact hn (locals_mem.mpr ⟨List.mem_toFinset.mp hip,h,his.trans_le hu⟩)
  refine (H.price_sum R N hK.one hCK B hF).trans ?_
  exact (mul_le_mul_of_nonneg_left (H.sheet_cost hs F hF hsheet) hm).trans
    (hK.sheets s ((le_max_right _ _).trans hs))

#print axioms penalty_separated
#print axioms RowData.price_le
#print axioms RowData.all_prices
#print axioms RowData.extra_prices

end StageChain