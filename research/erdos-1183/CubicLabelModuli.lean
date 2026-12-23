import CubicLabelPrimeBatches

/-!
# A sequence of independent cubic moduli

This defines all batches recursively, remembering only the set of
previously used primes. Each modulus is squarefree, has only prime
factors 1 modulo 3, and is coprime to every other stage modulus.
The explicit bounds imply log Q_i = 2^i + O(i) and
ω(Q_i) comparable to 2^i/i for positive i. The construction also
provides the large-prime and width hypotheses for the binary saving.
Index zero is a harmless initial batch and need not be used in the key.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel.Supply
open Finset Real
noncomputable section

def chooseBatch (i : ℕ) (s : {s : Finset ℕ // s.card ≤ 2 ^ i}) : Finset ℕ :=
  Classical.choose (batch_exists i s.property)

theorem chooseBatch_spec (i : ℕ) (s : {s : Finset ℕ // s.card ≤ 2 ^ i}) :
    Batch i s.val (chooseBatch i s) :=
  Classical.choose_spec (batch_exists i s.property)

/-- At most 2^i primes have been used before stage i. -/
def used : (i : ℕ) → {s : Finset ℕ // s.card ≤ 2 ^ i}
  | 0 => ⟨∅, by simp⟩
  | i + 1 =>
    let u := used i
    ⟨u.val ∪ chooseBatch i u, (card_union_le _ _).trans
      ((Nat.add_le_add u.property (chooseBatch_spec i u).count).trans
        (by rw [pow_succ, mul_two]))⟩

def stage (i : ℕ) : Finset ℕ := chooseBatch i (used i)

def modulus (i : ℕ) : ℕ := ∏ p ∈ stage i, p

lemma stage_spec (i : ℕ) : Batch i (used i).val (stage i) := chooseBatch_spec i (used i)

lemma used_step (i : ℕ) : (used (i+1)).val = (used i).val ∪ stage i := by
  rw [used]
  rfl

lemma used_mono : Monotone (fun i => (used i).val) := by
  apply monotone_nat_of_le_succ
  intro i
  change (used i).val ⊆ (used (i+1)).val
  rw [used_step]
  exact subset_union_left

lemma stage_disjoint {i j : ℕ} (h : i < j) : Disjoint (stage i) (stage j) := by
  have hs : stage i ⊆ (used (i+1)).val := by rw [used_step]; exact subset_union_right
  exact ((stage_spec j).fresh.mono_right (hs.trans (used_mono h))).symm

theorem modulus_valid (i : ℕ) : Valid (modulus i) := (stage_spec i).valid

theorem modulus_factors (i : ℕ) : (modulus i).primeFactors = stage i :=
  Nat.primeFactors_prod fun p hp => ((stage_spec i).good p hp).1

theorem moduli_coprime : Pairwise (fun i j => (modulus i).Coprime (modulus j)) := by
  intro i j hij
  rw [← Nat.disjoint_primeFactors (modulus_valid i).sq.ne_zero (modulus_valid j).sq.ne_zero,
    modulus_factors, modulus_factors]
  rcases lt_or_gt_of_ne hij with h | h
  · exact stage_disjoint h
  · exact (stage_disjoint h).symm

theorem modulus_log (i : ℕ) :
    (2 : ℝ) ^ i ≤ logb 2 (modulus i) ∧
    logb 2 (modulus i) ≤ (2 : ℝ) ^ i + 64 * (i + 5 : ℝ) := by
  have hs := stage_spec i
  unfold modulus
  rw [hs.log_eq]
  refine ⟨hs.reached, hs.cost.trans ?_⟩
  unfold upper
  push_cast
  exact le_rfl

lemma width_eq (i : ℕ) : width (modulus i) = (stage i).card := by
  rw [width, modulus_factors]

theorem width_bounds (i : ℕ) :
    2 ^ i ≤ width (modulus i) * upper i ∧
    width (modulus i) * lower i ≤ 2 ^ i + upper i := by
  rw [width_eq]
  have hs := stage_spec i
  have lower_bound : (stage i).card * (lower i : ℝ) ≤ bits (stage i) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p hp => ((hs.good p hp).bounds).1
  have upper_bound : bits (stage i) ≤ (stage i).card * (upper i : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p hp => ((hs.good p hp).bounds).2
  exact ⟨by exact_mod_cast hs.reached.trans upper_bound,
    by exact_mod_cast lower_bound.trans hs.cost⟩

theorem width_rates {i : ℕ} (hi : 0 < i) :
    2 ^ i ≤ 384 * i * width (modulus i) ∧
    i * width (modulus i) ≤ 385 * 2 ^ i := by
  have hu : upper i ≤ 384 * i := by unfold upper; omega
  have hl : i ≤ lower i := by unfold lower; omega
  have hpow : i ≤ 2 ^ i := Nat.lt_two_pow_self.le
  obtain ⟨ha,hb⟩ := width_bounds i
  constructor
  · rw [mul_comm _ (width (modulus i))]
    exact ha.trans (Nat.mul_le_mul_left _ hu)
  · rw [mul_comm i]
    exact (Nat.mul_le_mul_left _ hl).trans (hb.trans (by omega))

lemma grows_linearly (c i₀ : ℕ) (hbase : c * i₀ ≤ 2 ^ i₀) (hpos : 0 < i₀)
    (i : ℕ) (hi : i₀ ≤ i) : c * i ≤ 2 ^ i := by
  induction i, hi using Nat.le_induction with
  | base => exact hbase
  | succ i hi ih =>
    have h : c ≤ c * i := Nat.le_mul_of_pos_right c (hpos.trans_le hi)
    rw [pow_succ, mul_add, mul_one]
    omega

theorem modulus_large (i : ℕ) (hi : 40 ≤ i) : Large (modulus i) := by
  constructor
  · rw [modulus_factors]
    intro p hp
    apply le_trans _ ((stage_spec i).good p hp).2.2.1.le
    exact Nat.pow_le_pow_right (by decide) (by unfold lower; omega)
  · have h := grows_linearly (384 * 32) 40 (by decide) (by decide) i hi
    have he := h.trans (width_rates (i := i) (by omega)).1
    rw [mul_right_comm 384 32 i] at he
    exact Nat.le_of_mul_le_mul_left he (by omega)

#print axioms modulus_valid
#print axioms moduli_coprime
#print axioms modulus_log
#print axioms width_rates
#print axioms modulus_large

end
end Erdos1183.CubicLabel.Supply
