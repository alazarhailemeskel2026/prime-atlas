import LocalDeletionProduct

/-!
# Activity criterion for the initial markers

A variable v can pay for at most b(v) total charge. Counting a neighbor
once for every common variable gives the required product bound with
cost exp(2 times the sum of b on the support). Specializing to b(v) = τ r(v)
recovers the precise weight used for independent Bernoulli proposals in
Section 14. The site budget may depend on the individual proposal.

This file derives the local lemma hypotheses from the incidence bounds.
The counting of the particular forbidden events is separate.
-/

set_option autoImplicit false
open Finset
open PredictableSigns (avoid Localized neighbors neighbors_subset exp_survival)
open scoped Classical
noncomputable section

namespace LocalDeletion

variable {V ι : Type} [DecidableEq V] [DecidableEq ι] {F : Finset ι}
  {S : ι → Finset V} {c : ι → ℝ} {b : V → ℝ}

omit [DecidableEq ι] in
/-- Every nonempty support contains a site paying for the event. -/
theorem charge_le_half (hne : ∀ i ∈ F, (S i).Nonempty)
    (hc : ∀ i ∈ F, 0 ≤ c i)
    (hb : ∀ v, b v ≤ 1 / 2)
    (hsite : ∀ v, (∑ i ∈ F with v ∈ S i, c i) ≤ b v) :
    ∀ i ∈ F, c i ≤ 1 / 2 := by
  intro i hi
  obtain ⟨v, hv⟩ := hne i hi
  have hn : ∀ j ∈ F.filter (fun j => v ∈ S j), 0 ≤ c j :=
    fun j hj => hc j (mem_filter.mp hj).1
  exact (single_le_sum hn (mem_filter.mpr ⟨hi,hv⟩)).trans ((hsite v).trans (hb v))

/-- Each neighbor is counted at least once in the incident site sums. -/
theorem neighbor_sum (hc : ∀ i ∈ F, 0 ≤ c i)
    (hsite : ∀ v, (∑ i ∈ F with v ∈ S i, c i) ≤ b v) (i : ι) :
    (∑ j ∈ neighbors F S i, c j) ≤ ∑ v ∈ S i, b v := by
  calc
    _ ≤ ∑ j ∈ neighbors F S i, ∑ v ∈ S i, if v ∈ S j then c j else 0 := by
      apply sum_le_sum
      intro j hj
      obtain ⟨v,hvj,hvi⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hj).2
      have hn : ∀ w ∈ S i, 0 ≤ if w ∈ S j then c j else 0 := by
        intro w _
        split
        · exact hc j (neighbors_subset hj)
        · exact le_rfl
      simpa only [if_pos hvj] using single_le_sum hn hvi
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro v _
      rw [← sum_filter]
      refine le_trans ?_ (hsite v)
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact mem_filter.mpr ⟨neighbors_subset (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩
      · exact fun j hj _ => hc j (mem_filter.mp hj).1

theorem neighbor_product (hc : ∀ i ∈ F, 0 ≤ c i ∧ c i ≤ 1 / 2)
    (hsite : ∀ v, (∑ i ∈ F with v ∈ S i, c i) ≤ b v) (i : ι) :
    Real.exp (-(2 * ∑ v ∈ S i, b v)) ≤ ∏ j ∈ neighbors F S i, (1 - c j) := by
  refine (Real.exp_monotone ?_).trans
    (exp_survival (D := neighbors F S i) (fun j hj => hc j (neighbors_subset hj)))
  exact neg_le_neg (mul_le_mul_of_nonneg_left (neighbor_sum (fun j hj => (hc j hj).1)
    hsite i) (by norm_num))

/-- A version allowing any upper bound on the exponentially tilted masses. -/
theorem activity_criterion {mass : ι → ℝ} (hm : ∀ i ∈ F, 0 ≤ mass i)
    (hne : ∀ i ∈ F, (S i).Nonempty)
    (hb : ∀ v, b v ≤ 1 / 2)
    (htilt : ∀ i ∈ F, mass i * Real.exp (2 * ∑ v ∈ S i, b v) ≤ c i)
    (hsite : ∀ v, (∑ i ∈ F with v ∈ S i, c i) ≤ b v) :
    (∀ i ∈ F, 0 ≤ c i ∧ c i ≤ 1 / 2) ∧
    (∀ i ∈ F, mass i ≤ c i * ∏ j ∈ neighbors F S i, (1 - c j)) := by
  have hn : ∀ i ∈ F, 0 ≤ c i := fun i hi =>
    (mul_nonneg (hm i hi) (Real.exp_pos _).le).trans (htilt i hi)
  have hc : ∀ i ∈ F, 0 ≤ c i ∧ c i ≤ 1 / 2 :=
    fun i hi => ⟨hn i hi, charge_le_half hne hn hb hsite i hi⟩
  refine ⟨hc, fun i hi => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (neighbor_product hc hsite i) (hn i hi))
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (htilt i hi)

namespace Law

variable [Fintype V] {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
  {bad : ι → Finset (∀ v, α v)} (p : ∀ v, Law (α v))

/-- The activity check with arbitrary site budgets. -/
theorem tensor_activity (hs : Localized bad F S) (hne : ∀ i ∈ F, (S i).Nonempty)
    (hb : ∀ v, b v ≤ 1 / 2)
    (htilt : ∀ i ∈ F, (tensor p).prob (bad i) * Real.exp (2 * ∑ v ∈ S i, b v) ≤ c i)
    (hsite : ∀ v, (∑ i ∈ F with v ∈ S i, c i) ≤ b v) :
    (∀ i ∈ F, c i ≤ 1 / 2) ∧ (tensor p).Bounds bad F c := by
  obtain ⟨hc, hbase⟩ := activity_criterion
    (fun i _ => (tensor p).prob_nonneg (bad i)) hne hb htilt hsite
  exact ⟨fun i hi => (hc i hi).2, local_lemma p hs
    (fun i hi => ⟨(hc i hi).1, by linarith [(hc i hi).2]⟩) hbase⟩

/-- Bernoulli proposal with an arbitrary real success probability. -/
def proposal (r : ℝ) (h : 0 ≤ r ∧ r ≤ 1) : Law Bool where
  weight u := if u then r else 1-r
  nonneg u := by
    cases u
    · exact sub_nonneg.mpr h.2
    · exact h.1
  total := by rw [Fintype.sum_bool]; simp

variable (r : V → ℝ) (hr : ∀ v, 0 ≤ r v ∧ r v ≤ 1)

/-- The independent proposals indexed by the letter-stage pairs. -/
def proposals : Law (V → Bool) := tensor (α := fun _ : V => Bool) (fun v => proposal (r v) (hr v))

/-- Activity of a forbidden marker event on the indicated proposals. -/
def markerCharge (τ : ℝ) (S : ι → Finset V) (events : ι → Finset (V → Bool)) (i : ι) : ℝ :=
  (proposals r hr).prob (events i) * Real.exp (2 * τ * ∑ v ∈ S i, r v)

/-- The marker charge criterion. It suffices to have τ ≤ 1/2,
since all r(v) are probabilities. -/
theorem marker_bounds {τ : ℝ} (hτ : τ ≤ 1 / 2) {events : ι → Finset (V → Bool)}
    (hs : Localized events F S) (hne : ∀ i ∈ F, (S i).Nonempty)
    (hsite : ∀ v, (∑ i ∈ F with v ∈ S i, markerCharge r hr τ S events i) ≤ τ * r v) :
    (∀ i ∈ F, markerCharge r hr τ S events i ≤ 1 / 2) ∧
    (proposals r hr).Bounds events F (markerCharge r hr τ S events) := by
  apply tensor_activity (α := fun _ => Bool) (fun v => proposal (r v) (hr v))
    (b := fun v => τ * r v) hs hne _ _ hsite
  · intro v
    refine (mul_le_mul_of_nonneg_right hτ (hr v).1).trans ?_
    simpa using mul_le_mul_of_nonneg_left (hr v).2 (show (0:ℝ) ≤ 1/2 by norm_num)
  · intro i _
    rw [← mul_sum, ← mul_assoc]
    exact le_rfl

/-- In particular, one configuration simultaneously avoids every event. -/
theorem marker_exists {τ : ℝ} (hτ : τ ≤ 1 / 2) {events : ι → Finset (V → Bool)}
    (hs : Localized events F S) (hne : ∀ i ∈ F, (S i).Nonempty)
    (hsite : ∀ v, (∑ i ∈ F with v ∈ S i, markerCharge r hr τ S events i) ≤ τ * r v) :
    ∃ ω, ∀ i ∈ F, ω ∉ events i := by
  have h := (marker_bounds r hr hτ hs hne hsite).2.positive F Subset.rfl
  obtain ⟨ω,hω⟩ := (proposals r hr).nonempty_of_prob_pos h
  exact ⟨ω, PredictableSigns.mem_avoid.mp hω⟩

end Law

#print axioms neighbor_product
#print axioms activity_criterion
#print axioms Law.tensor_activity
#print axioms Law.marker_bounds
#print axioms Law.marker_exists

end LocalDeletion
