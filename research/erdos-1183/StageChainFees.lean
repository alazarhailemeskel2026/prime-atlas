import StageChainInduction
import StageChainScale
import StageChainVolume
import StageChainRows

/-!
# Deferral estimates from scale-by-scale prices

At any scale s, the charge of all rows through a fixed site includes
the cost of block collisions. External rows below n² have the stronger
list-row saving. Above n², their ordinary saving pays for every collision
with the current support. A summable envelope then pays for all rows
through every site in the enlarged support.
-/

set_option autoImplicit false
open Finset Filter Real
open LocalDeletion.Marker.Scale (sum_budget step step_nonneg)
open scoped Classical Topology
noncomputable section
namespace StageChain
open StageBudgets PredictableSigns Powers

variable {V I β : Type} [LinearOrder V] [Fintype V] [DecidableEq I]
  {P : Stage V I ℝ} {t : Plan V} {D : I → Plan V} {L F : Finset I}
  {A : Finset (Config V)} {q : V → β} {τ C : ℝ} {v : V} {m : I → ℕ} {n s : ℕ}

structure Prices (P : Stage V I ℝ) (D : I → Plan V) (L : Finset I)
    (q : V → β) (τ : ℝ) (n : ℕ) (m : I → ℕ) (C : ℝ) : Prop where
  listed : ∀ i ∈ L, i ∈ P.priority
  lower : ∀ i ∈ P.priority, n ≤ m i
  small : ∀ i ∈ L, m i ≤ n^2 ∧ (supp P i).card ≤ m i
  four : ∀ Q : Finset V, Q.card = 4 → ∀ s : ℕ,
    ((L.filter (fun i => m i = s ∧ Q ⊆ supp P i)).card : ℝ) ≤ atFour C s
  all : ∀ v s, (∑ i ∈ slice P P.priority.toFinset m v s, price P D q τ i) ≤ rate s
  extra : ∀ v s, s ≤ n^2 →
    (∑ i ∈ slice P (external P L) m v s, price P D q τ i) ≤ fast s

theorem Prices.subset (H : Prices P D L q τ n m C) (h : F ⊆ P.priority.toFinset)
    (v : V) (s : ℕ) :
    (∑ i ∈ slice P F m v s, price P D q τ i) ≤ rate s := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => price_nonneg _ _ _ _ i)
    (H.all v s)
  intro i hi
  exact slice_mem.mpr ⟨h (slice_mem.mp hi).1,(slice_mem.mp hi).2⟩

theorem Prices.local_le (H : Prices P D L q τ n m C) (ht : 0 ≤ τ)
    (hn : 1 ≤ n) (v : V) (r : ∀ t ≥ n, Ready t) :
    (∑ i ∈ L with v ∈ supp P i, localPrice P D (factor n) i) ≤ rebate n := by
  apply sum_budget _ m _ (exp_pos _).le
  intro s
  let U := slice P L m v s
  have hs : 0 ≤ step s := step_nonneg (Nat.cast_nonneg _)
  rcases U.eq_empty_or_nonempty with hu|⟨j,hj⟩
  · change (∑ i ∈ U, localPrice P D (factor n) i) ≤ _
    rw [hu,sum_empty]
    exact mul_nonneg (exp_pos _).le hs
  obtain ⟨hjl,_,hj'⟩ := slice_mem.mp hj
  have hlo : n ≤ s := (H.lower j (H.listed j hjl)).trans_eq hj'
  have hhi : s ≤ n^2 := hj' ▸ (H.small j hjl).1
  have hr := r s hlo
  have h1 := factor_one n
  have hp : ∀ i ∈ U, localPrice P D (factor n) i ≤
      8 * exp ((s:ℝ) ^ (0.875:ℝ)) * price P D q τ i := by
    intro i hi
    obtain ⟨hiL,_,hmi⟩ := slice_mem.mp hi
    have hsize := (H.small i hiL).2.trans_eq hmi
    have hf := (pow_le_pow_right₀ h1 hsize).trans (local_factor hn hr.pos hhi)
    have hpen : 1 ≤ penalty q τ (supp P i) := by
      unfold penalty
      split
      · exact le_rfl
      · exact one_le_exp_iff.mpr (by positivity)
    rw [localPrice,bill,price,mul_left_comm (8 * _),mul_assoc (8:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (hf.trans (le_mul_of_one_le_right (exp_pos _).le hpen)) (by norm_num))
      (div_nonneg (charge_nonneg _ _) (by norm_num))
  have hL : L ⊆ P.priority.toFinset := fun i hi => List.mem_toFinset.mpr (H.listed i hi)
  calc
    _ ≤ ∑ i ∈ U, 8 * exp ((s:ℝ) ^ (0.875:ℝ)) * price P D q τ i := sum_le_sum hp
    _ ≤ 8 * exp ((s:ℝ) ^ (0.875:ℝ)) * rate s := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (H.subset hL v s) (by positivity)
    _ ≤ rebate n * step s := hr.next.trans (mul_le_mul_of_nonneg_right (rebate_mono hlo) hs)

theorem Prices.external_le (H : Prices P D L q τ n m C)
    (hn : 1 ≤ n) (v : V) (r : ∀ t ≥ n, Ready t) :
    (∑ i ∈ external P L with v ∈ supp P i, externalPrice P D q τ (factor n) (cutoff n) i)
      ≤ rebate n := by
  apply sum_budget _ m _ (exp_pos _).le
  intro s
  let U := slice P (external P L) m v s
  have hs : 0 ≤ step s := step_nonneg (Nat.cast_nonneg _)
  change (∑ i ∈ U, externalPrice P D q τ (factor n) (cutoff n) i) ≤ _
  rcases U.eq_empty_or_nonempty with hu|⟨j,hj⟩
  · rw [hu,sum_empty]
    exact mul_nonneg (exp_pos _).le hs
  obtain ⟨hje,_,hj'⟩ := slice_mem.mp hj
  have hjp := List.mem_toFinset.mp (mem_sdiff.mp hje).1
  have hlo : n ≤ s := (H.lower j hjp).trans_eq hj'
  have hr := r s hlo
  have hpos : 0 ≤ ∑ i ∈ U, price P D q τ i :=
    sum_nonneg fun i _ => price_nonneg _ _ _ _ i
  have he : (∑ i ∈ U, externalPrice P D q τ (factor n) (cutoff n) i) =
      (2 * factor n)^cutoff n * ∑ i ∈ U, price P D q τ i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    exact mul_left_comm _ _ _
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rebate_mono hlo) hs)
  rcases le_total (n^2) s with h|h
  · have hE : external P L ⊆ P.priority.toFinset := sdiff_subset
    exact (mul_le_mul (terminal_scale hn h) (H.subset hE v s) hpos (exp_pos _).le).trans hr.far
  · have hx : (2 * factor n)^cutoff n ≤ exp (4 * (s:ℝ) ^ (1.5:ℝ)) :=
      (terminal_factor hn).trans (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _)
          (Nat.cast_le.mpr hlo) (by norm_num)) (by norm_num)))
    exact (mul_le_mul hx (H.extra v s h) hpos (exp_pos _).le).trans hr.lists

structure Large (C : ℝ) (n : ℕ) : Prop where
  nonneg : 0 ≤ C
  scales : ∀ s ≥ n, Ready s
  total : (volume (cutoff n) (n^2) (countFour C n) : ℝ) * (rebate n + rebate n) ≤ 1

theorem large_eventually (hC : 0 ≤ C) : ∀ᶠ n : ℕ in atTop, Large C n := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ready
  filter_upwards [eventually_ge_atTop k,absorb hC] with n hn h
  exact ⟨hC,fun s hs => hk s (hn.trans hs),h⟩

theorem Prices.fees (h : Prices P D L q τ n m C) (ht : 0 ≤ τ) (hN : Large C n) :
    Fees P D L q τ (factor n) (cutoff n) (n^2) := by
  have hn := (hN.scales n le_rfl).pos
  have hd := four_total hN.nonneg (supp P) L m (n := n) (fun i hi => (h.small i hi).1) h.four
  have hr : 0 ≤ rebate n := (exp_pos _).le
  exact fees_of_incidence (cutoff_pos hn) (factor_one n) h.listed
    (fun i hi => (h.small i hi).2.trans (h.small i hi).1) hd (add_nonneg hr hr)
    (fun v => h.local_le ht hn v hN.scales) (fun v => h.external_le hn v hN.scales)
    hN.total

theorem Prices.single_bound (h : Prices P D L q τ n m C)
    (H : Intro P t D) (M : Moments A (P.keep t) q τ) (v : V) (s : ℕ) (hs : 1 ≤ s) :
    ((caused P t A v m s).card : ℝ) ≤ Powers.single s * A.card := by
  have he : (group P m s).filter (fun i => v ∈ supp P i) =
      slice P P.priority.toFinset m v s := by
    ext i
    simp only [group,slice,mem_filter]
    tauto
  have h' := at_scale H M v m s
  rw [he] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right ((h.all v s).trans (rate_single hs))
    (Nat.cast_nonneg _))

theorem Prices.defer_bound (h : Prices P D L q τ n m C)
    (H : Intro P t D) (M : Moments A (P.keep t) q τ) (safe : ∀ x ∈ A, Safe P D L x)
    (hv : v ∈ t.sites) (hN : Large C n)
    (ht : 1 ≤ 2 * exp (-(2 * τ * ((n^2 : ℕ):ℝ)))) :
    ((A.filter fun x => P.keep t v x = false).card : ℝ) ≤ late n * A.card :=
  stage_bound H M (h.fees M.nonneg hN) safe hv
    ((hN.scales n le_rfl).strong M.nonneg ht)

/-- Charge a deferred site at the scale of its responsible row. -/
def cause (P : Stage V I ℝ) (t : Plan V) (m : I → ℕ) (x : Config V) (v : V) : ℕ :=
  if h : ∃ i, Responsible P t x v i then m h.choose else 0

omit [Fintype V] [DecidableEq I] in
theorem cause_spec {x : Config V} (m : I → ℕ) (hv : v ∈ t.sites)
    (hd : P.keep t v x = false) :
    ∃ i, Responsible P t x v i ∧ m i = cause P t m x v := by
  have h := get_responsible hv hd
  rw [cause,dif_pos h]
  exact ⟨h.choose,h.choose_spec,rfl⟩

theorem Prices.cause_bound (h : Prices P D L q τ n m C)
    (H : Intro P t D) (M : Moments A (P.keep t) q τ) (hv : v ∈ t.sites) (s : ℕ) :
    ((A.filter fun x => P.keep t v x = false ∧ cause P t m x v = s).card : ℝ)
      ≤ Powers.single s * A.card := by
  rcases s.eq_zero_or_pos with hs|hs
  · subst s
    have he : Powers.single 0 = 1 := by
      rw [Powers.single,Nat.cast_zero,Real.zero_rpow (by norm_num : (0.89:ℝ) ≠ 0),
        neg_zero,Real.rpow_zero]
    rw [he,one_mul]
    exact Nat.cast_le.mpr (card_filter_le _ _)
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h.single_bound H M v s hs)
    intro x hx
    obtain ⟨ha,hd,hc⟩ := mem_filter.mp hx
    obtain ⟨i,hi,he⟩ := cause_spec m hv hd
    exact part_mem.mpr ⟨ha,i,hi,he.trans hc⟩

#print axioms Prices.cause_bound
#print axioms large_eventually
#print axioms Prices.fees
#print axioms Prices.single_bound
#print axioms Prices.defer_bound

end StageChain