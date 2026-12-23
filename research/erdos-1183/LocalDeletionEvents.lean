import LocalDeletionActivity
import Mathlib.Data.Finset.Union

/-!
# Events for marker witnesses

The support of a forbidden event is a finite set of independent proposals.
Its activity is the probability tilted by the cost of the proposals it
reads. Both probabilities and activities multiply over disjoint supports.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion

/-- The proposal law and a common small activity parameter. -/
structure Trial (V : Type) where
  r : V → ℝ
  valid : ∀ v, 0 ≤ r v ∧ r v ≤ 1
  τ : ℝ
  nonneg : 0 ≤ τ
  small : τ ≤ 1 / 144

variable {V I : Type} [Fintype V] [DecidableEq V]

def Trial.law (T : Trial V) : Law (V → Bool) := Law.proposals T.r T.valid

/-- An event can be supported by a larger set of proposals than it
strictly needs. For a nonempty support we can charge at a variable. -/
structure Event (V : Type) where
  support : Finset V
  bad : Finset (V → Bool)
  reads : ∀ x y : V → Bool, (∀ v ∈ support, x v = y v) → x ∈ bad → y ∈ bad

namespace Event

def charge (T : Trial V) (E : Event V) : ℝ :=
  T.law.prob E.bad * Real.exp (2 * T.τ * ∑ v ∈ E.support, T.r v)

theorem charge_nonneg (T : Trial V) (E : Event V) : 0 ≤ E.charge T :=
  mul_nonneg (T.law.prob_nonneg _) (Real.exp_pos _).le

/-- Forbid simultaneous occurrences on all the indicated records. -/
def together (e : I → Event V) (D : Finset I) : Event V where
  support := D.biUnion fun i => (e i).support
  bad := univ.filter fun x => ∀ i ∈ D, x ∈ (e i).bad
  reads := by
    intro x y h hx
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    exact (e i).reads x y (fun v hv => h v (mem_biUnion.mpr ⟨i,hi,hv⟩))
      ((mem_filter.mp hx).2 i hi)

theorem mem_together {e : I → Event V} {D : Finset I} {x : V → Bool} :
    x ∈ (together e D).bad ↔ ∀ i ∈ D, x ∈ (e i).bad := by simp [together]

theorem mem_support {e : I → Event V} {D : Finset I} {v : V} :
    v ∈ (together e D).support ↔ ∃ i ∈ D, v ∈ (e i).support := mem_biUnion

/-- Disjoint supports make the two events independent. -/
theorem independent (T : Trial V) (A B : Event V) (hd : Disjoint A.support B.support) :
    T.law.prob (A.bad ∩ B.bad) = T.law.prob A.bad * T.law.prob B.bad := by
  apply Law.tensor_independent (α := fun _ : V => Bool)
    (fun v => Law.proposal (T.r v) (T.valid v)) B.support
  · intro x y h
    exact ⟨A.reads x y (fun v hv => h v (Finset.disjoint_left.mp hd hv)),
        A.reads y x (fun v hv => (h v (Finset.disjoint_left.mp hd hv)).symm)⟩
  · intro x y h
    exact ⟨B.reads x y h, B.reads y x (fun v hv => (h v hv).symm)⟩

theorem prob_together (T : Trial V) (e : I → Event V) (D : Finset I)
    (hd : (D : Set I).PairwiseDisjoint fun i => (e i).support) :
    T.law.prob (together e D).bad = ∏ i ∈ D, T.law.prob (e i).bad := by
  induction D using Finset.induction_on with
  | empty => simp [together]
  | @insert i D hi ih =>
    have hsub : D ⊆ insert i D := subset_insert _ _
    have hn : Disjoint (e i).support (together e D).support := by
      apply Finset.disjoint_left.mpr
      intro v hv hm
      obtain ⟨j,hj,hv'⟩ := mem_support.mp hm
      exact Finset.disjoint_left.mp
        (hd (mem_insert_self _ _) (hsub hj) (fun he => hi (he ▸ hj))) hv hv'
    have hbad : (together e (insert i D)).bad = (e i).bad ∩ (together e D).bad := by
      ext x
      simp [mem_together]
    rw [hbad, independent T _ _ hn, prod_insert hi]
    congr 1
    exact ih (fun j hj k hk hjk => hd (hsub hj) (hsub hk) hjk)

/-- The support inflation contributes exactly one factor per record. -/
theorem charge_together (T : Trial V) (e : I → Event V) (D : Finset I)
    (hd : (D : Set I).PairwiseDisjoint fun i => (e i).support) :
    (together e D).charge T = ∏ i ∈ D, (e i).charge T := by
  have hs : (∑ v ∈ (together e D).support, T.r v) =
      ∑ i ∈ D, ∑ v ∈ (e i).support, T.r v := sum_biUnion hd
  simp only [charge, prob_together T e D hd, hs, prod_mul_distrib]
  rw [mul_sum, Real.exp_sum]

/-- A single successful proposal. -/
def success (v : V) : Event V where
  support := {v}
  bad := univ.filter fun x => x v = true
  reads := by
    intro x y h hx
    exact mem_filter.mpr ⟨mem_univ _, (h v (mem_singleton_self v)).symm.trans (mem_filter.mp hx).2⟩

theorem success_iff (v : V) (x : V → Bool) :
    x ∈ (success v).bad ↔ x v = true := by simp [success]

theorem success_prob (T : Trial V) (v : V) : T.law.prob (success v).bad = T.r v := by
  let p := fun u : V => Law.proposal (T.r u) (T.valid u)
  let f := fun u : V => fun b : Bool => if u = v then if b then (1:ℝ) else 0 else 1
  have hp (x : V → Bool) : (∏ u, f u (x u)) = if x v then 1 else 0 := by simp [f]
  have he := Law.tensor_expect (α := fun _ : V => Bool) p f
  have hg (u : V) : (∑ b, (p u).weight b * f u b) = if u = v then T.r u else 1 := by
    by_cases h : u = v
    · rw [Fintype.sum_bool]
      simp [p, Law.proposal, f, h]
    · simp only [f, if_neg h, mul_one, Law.total]
  simp only [hp, hg] at he
  simp only [Law.prob, success, sum_filter]
  simpa [mul_ite, Trial.law, Law.proposals, p] using he

theorem success_charge (T : Trial V) (v : V) :
    (success v).charge T = T.r v * Real.exp (2 * T.τ * T.r v) := by
  rw [charge, success_prob]
  simp [success]

#print axioms charge_together
#print axioms success_charge

end Event
end LocalDeletion
