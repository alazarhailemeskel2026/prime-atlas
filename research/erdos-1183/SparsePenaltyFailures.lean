import SparsePenaltyQueries
import SparsePenaltyTail

/-!
# Simultaneous smaller trial bounds

The event of failure is indexed by the finite set of queries. For
each query we test the penalized optimum when zero is among the
shifts and the unpenalized optimum when the mask has the cutoff
size. The inductive bound on all shorter carriers and the direct
bound at the cutoff supply the two means. The union bound is uniform
in the gaps and uses one ambient finite sign law.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset PilotTransfer
open scoped Classical

variable {p : Profile} {A S E : Finset ℤ} {C X : ℝ}

theorem prob_or (hp : ∀ z, 0 ≤ p z ∧ p z ≤ 1) (E : Finset ℤ)
    (F G : Signs → Prop) :
    siteProb p E (fun w => F w ∨ G w) ≤ siteProb p E F + siteProb p E G := by
  unfold siteProb
  rw [← siteMean_add]
  apply siteMean_mono hp
  intro w
  by_cases hf : F w <;> by_cases hg : G w <;> simp [hf, hg]

theorem prob_guard (hp : ∀ z, 0 ≤ p z ∧ p z ≤ 1) (E : Finset ℤ)
    (G : Prop) (F : Signs → Prop) {b : ℝ} (hb : 0 ≤ b) (h : G → siteProb p E F ≤ b) :
    siteProb p E (fun w => G ∧ F w) ≤ b := by
  by_cases hg : G
  · exact (siteProb_mono hp (fun _ hw => hw.2)).trans (h hg)
  · simpa only [siteProb, hg, false_and, if_false, siteMean_const] using hb

/-- A uniform cap is only charged on the exceptional configurations. -/
theorem mean_on (hp : ∀ z, 0 ≤ p z ∧ p z ≤ 1) (E : Finset ℤ)
    {f : Signs → ℝ} {F : Signs → Prop} {m b : ℝ} (hb : 0 ≤ b)
    (hm : ∀ w, f w ≤ m) (hf : ∀ w, ¬ F w → f w ≤ b) :
    siteMean p E f ≤ b + m * siteProb p E F := by
  have h : siteMean p E f ≤
      siteMean p E (fun w => b + m * (if F w then 1 else 0)) := by
    apply siteMean_mono hp
    intro w
    by_cases he : F w
    · simpa only [if_pos he, mul_one] using (hm w).trans (le_add_of_nonneg_left hb)
    · simpa only [if_neg he, mul_zero, add_zero] using hf w he
  rw [siteMean_add, siteMean_const, siteMean_const_mul] at h
  exact h

/-- The inductive input is needed only for positive, strictly shorter carriers. -/
def Shorter (p : Profile) (C : ℝ) (n : ℕ) : Prop :=
  ∀ B T : Finset ℤ, 0 < B.card → B.card < n → (0 : ℤ) ∈ T →
    (trial B T C true).mean p ≤ target C B.card

namespace Query

def exceeds (q : Query) (A : Finset ℤ) (C : ℝ) (b : Bool) (w : Signs) : Prop :=
  2 * target C (q.sites A).card < (trial (q.sites A) q.2 C b).signal w

def failure (q : Query) (A : Finset ℤ) (C X : ℝ) (w : Signs) : Prop :=
  ((Near X (q.sites A).card ∧ (0 : ℤ) ∈ q.2) ∧ q.exceeds A C true w) ∨
  ((Near X (q.sites A).card ∧ q.2.card = ⌊X⌋₊) ∧ q.exceeds A C false w)

theorem probability {q : Query} (hq : q ∈ queries A S X) (hX : X = scale A.card)
    (hp : Sparse p) (hc : 1 ≤ C) (ih : Shorter p C A.card) :
    siteProb p (ambient A S) (q.failure A C X) ≤ 2 * Real.exp (-(X^13)) := by
  have hs := (mem_queries.mp hq).2.2
  have he (b : Bool) : (trial (q.sites A) q.2 C b).inputs ⊆ ambient A S :=
    query_subset hq
  have hd := (Real.exp_pos (-(X^13))).le
  rw [two_mul]
  unfold failure
  refine (prob_or hp.unit _ _ _).trans (add_le_add
    (prob_guard hp.unit _ _ _ hd ?_) (prob_guard hp.unit _ _ _ hd ?_))
  · rintro ⟨hn, hz⟩
    exact trial_tail hn hs hc hp true (he true) (ih _ _ hn.nonempty (hn.smaller hX) hz)
  · rintro ⟨hn, hcard⟩
    exact trial_tail hn hs hc hp false (he false) (truncated_mean hn hp hc hcard)

end Query

def smallerFailure (A S : Finset ℤ) (C X : ℝ) (w : Signs) : Prop :=
  ∃ q ∈ queries A S X, q.failure A C X w

theorem simultaneous (hX : X = scale A.card) (hx : 16 ≤ X) (hs : S.card ≤ ⌊X⌋₊)
    (hp : Sparse p) (hc : 1 ≤ C) (ih : Shorter p C A.card) :
    siteProb p (ambient A S) (smallerFailure A S C X) ≤ 1 / X^5000 := by
  refine (siteProb_union hp.unit _ (queries A S X) (fun q => q.failure A C X)).trans ?_
  have h := sum_le_sum (s := queries A S X)
    (fun _ hq => Query.probability hq hX hp hc ih)
  rw [sum_const, nsmul_eq_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_right (queries_real hX hx hs)
    (mul_nonneg zero_le_two (Real.exp_pos _).le)).trans (query_decay hx))

#print axioms mean_on
#print axioms Query.probability
#print axioms simultaneous
end SparsePenalty
