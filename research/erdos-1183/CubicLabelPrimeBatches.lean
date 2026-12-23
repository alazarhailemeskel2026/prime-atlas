import CubicLabelPrimeCount
import CubicLabelGap
import Mathlib.Data.Finset.Max

/-!
# Choosing the prime factors at each signing stage

Apply the finite supply theorem with exponent `r = 2(i+5)`.
The fixed shift accommodates every small index. Out of primes not used
earlier, select a minimum-cardinality subset whose log sum reaches
`2^i`. Removing any prime drops that sum below the target, proving the
overshoot bound. The construction depends only on the stage index.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel.Supply
open Finset Real

noncomputable section

def lower (i : ℕ) : ℕ := 2 * (i + 5)
def upper (i : ℕ) : ℕ := 64 * (i + 5)

def suitable (i p : ℕ) : Prop :=
  p.Prime ∧ p % 3 = 1 ∧ 2 ^ lower i < p ∧ p ≤ 2 ^ upper i

def bits (s : Finset ℕ) : ℝ := ∑ p ∈ s, logb 2 p

structure Batch (i : ℕ) (used chosen : Finset ℕ) : Prop where
  fresh : Disjoint chosen used
  good : ∀ p ∈ chosen, suitable i p
  count : chosen.card ≤ 2 ^ i
  reached : (2 : ℝ) ^ i ≤ bits chosen
  cost : bits chosen ≤ (2 : ℝ) ^ i + upper i

variable {i j p : ℕ} {s U : Finset ℕ}

lemma suitable.bounds (h : suitable i p) :
    (lower i : ℝ) ≤ logb 2 p ∧ logb 2 p ≤ upper i := by
  constructor
  · rw [← log_power (lower i)]
    exact logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h.2.2.1.le)
  · rw [← log_power (upper i)]
    exact logb_le_logb_of_le (by norm_num) (by exact_mod_cast h.1.pos)
      (by exact_mod_cast h.2.2.2)

lemma enough_fresh (i : ℕ) (hu : U.card ≤ 2 ^ i) :
    ∃ D : Finset ℕ, D.card = 2 ^ i ∧ Disjoint D U ∧ ∀ p ∈ D, suitable i p := by
  obtain ⟨T, ht, hg⟩ := prime_supply (lower i) (by unfold lower; omega)
  have hsize : 32 * (2 * 2 ^ i) ≤ 2 ^ lower i := by
    calc
      _ = 2 ^ (6 + i) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold lower; omega)
  have hd := le_card_sdiff U T
  have hc : 2 ^ i ≤ (T \ U).card := by omega
  obtain ⟨D,hD,hcD⟩ := exists_subset_card_eq hc
  refine ⟨D,hcD, disjoint_left.mpr (fun _ hp => (mem_sdiff.mp (hD hp)).2), ?_⟩
  intro p hp
  have hh := hg p (mem_sdiff.mp (hD hp)).1
  rw [show 32 * lower i = upper i by unfold lower upper; ring] at hh
  exact hh

theorem batch_exists (i : ℕ) (hu : U.card ≤ 2 ^ i) : ∃ s, Batch i U s := by
  classical
  obtain ⟨D,hD,hfresh,hgood⟩ := enough_fresh i hu
  have ht : (2 : ℝ) ^ i ≤ bits D := by
    calc
      _ = ∑ _p ∈ D, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, hD]; norm_cast
      _ ≤ _ := sum_le_sum fun p hp => by
        apply le_trans _ (hgood p hp).bounds.1
        exact_mod_cast (show 1 ≤ lower i by unfold lower; omega)
  let F := D.powerset.filter (fun t => (2 : ℝ) ^ i ≤ bits t)
  have hmem : D ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, ht⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image F Finset.card ⟨D,hmem⟩
  have hsub := mem_powerset.mp (mem_filter.mp hs).1
  have hreach := (mem_filter.mp hs).2
  refine ⟨s,hfresh.mono_left hsub,fun p hp => hgood p (hsub hp),(hmin D hmem).trans hD.le,
    hreach,?_⟩
  have hne : s.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, bits, sum_empty] at hreach
    exact (not_le_of_gt (by positivity : (0 : ℝ) < 2 ^ i)) hreach
  obtain ⟨p,hp⟩ := hne
  have hlt : bits (s.erase p) < (2 : ℝ) ^ i := by
    by_contra! hh
    have hf : s.erase p ∈ F := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset p s).trans hsub), hh⟩
    exact (not_le_of_gt (card_erase_lt_of_mem hp)) (hmin _ hf)
  calc
    bits s = bits (s.erase p) + logb 2 p := (sum_erase_add _ _ hp).symm
    _ ≤ _ := add_le_add hlt.le (hgood p (hsub hp)).bounds.2

lemma squarefree_product (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact squarefree_one
  | @insert p s hn ih =>
    have hs (q) (hq : q ∈ s) := hp q (mem_insert_of_mem hq)
    have ht := hp p (mem_insert_self p s)
    have hc : p.Coprime (∏ q ∈ s, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes ht (hs q hq)).mpr fun e => hn (e ▸ hq)
    rw [prod_insert hn, Nat.squarefree_mul hc]
    exact ⟨ht.prime.irreducible.squarefree, ih hs⟩

lemma Batch.valid (h : Batch i U s) : Valid (∏ p ∈ s, p) := by
  have hp : ∀ p ∈ s, p.Prime := fun p h₁ => (h.good p h₁).1
  refine ⟨squarefree_product s hp, ?_⟩
  rw [Nat.primeFactors_prod hp]
  exact fun p h₁ => (h.good p h₁).2.1

lemma Batch.log_eq (h : Batch i U s) : logb 2 ((∏ p ∈ s, p : ℕ) : ℝ) = bits s := by
  rw [Nat.cast_prod]
  exact logb_prod s (fun p => (p : ℝ))
    (fun p hp => show (p : ℝ) ≠ 0 by exact_mod_cast (h.good p hp).1.ne_zero)

#print axioms batch_exists
#print axioms Batch.valid

end
end Erdos1183.CubicLabel.Supply
