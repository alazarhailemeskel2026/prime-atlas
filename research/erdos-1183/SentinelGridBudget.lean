import LocalDeletionActivity
import Mathlib.Tactic.FieldSimp

/-!
# Summing the dyadic charges in the finite grid experiment

A site belongs to at most two to the integer part of m/1000 tests
of scale m. A geometric bound controls the total charge on any finite
set of scales above 4096. The second estimate pays for deleting
neighbors when a test uses at most m/1000 sites.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelGrid
open Finset
open scoped Classical

def decay (m : ℕ) : ℝ := ((2:ℝ)^m)⁻¹

theorem decay_pos (m : ℕ) : 0 < decay m := by unfold decay; positivity

theorem decay_step (m : ℕ) : decay (m+1) = decay m / 2 := by
  rw [decay,decay,pow_succ,mul_inv,div_eq_mul_inv]

theorem decay_range (n : ℕ) : (∑ i ∈ range n, decay i) = 2 - 2 * decay n := by
  induction n with
  | zero => simp [decay]
  | succ n ih =>
    rw [sum_range_succ,ih,decay_step]
    ring

theorem decay_sum (A : Finset ℕ) : (∑ i ∈ A, decay i) ≤ 2 := by
  have hs : A ⊆ range (A.sup id + 1) :=
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => (decay_pos i).le)).trans ?_
  rw [decay_range]
  exact sub_le_self _ (mul_nonneg (by norm_num) (decay_pos _).le)

theorem decay_blocks (A : Finset ℕ) : (∑ i ∈ A, decay (i / 64)) ≤ 128 := by
  let f := fun i : ℕ => i/64
  have hm : ∀ i ∈ A, f i ∈ A.image f := fun i hi => mem_image_of_mem _ hi
  change (∑ i ∈ A, decay (f i)) ≤ _
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ k ∈ A.image f, 64 * decay k := by
      apply sum_le_sum
      intro k _
      let B := A.filter (fun i => f i = k)
      have hc : B.card ≤ 64 := by
        rw [← card_range 64]
        apply card_le_card_of_injOn (fun i : ℕ => i % 64)
        · exact fun i _ => mem_range.mpr (Nat.mod_lt i (by decide))
        · intro i hi j hj he
          have hi' : i / 64 = k := (mem_filter.mp hi).2
          have hj' : j / 64 = k := (mem_filter.mp hj).2
          change i % 64 = j % 64 at he
          omega
      calc
        _ = ∑ _i ∈ B, decay k := sum_congr rfl (fun i hi => congrArg decay (mem_filter.mp hi).2)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (decay_pos _).le
    _ ≤ _ := by rw [← mul_sum]; linarith [decay_sum (A.image f)]

theorem count_decay {m n : ℕ} (hl : 4096 ≤ m) (hn : n ≤ 2^(m/1000)) :
    (n : ℝ) * decay (m/32) ≤ decay (m/64) / 256 := by
  have he : m/1000 + m/64 + 8 ≤ m/32 := by omega
  have hh : n * 2^(m/64) * 256 ≤ 2^(m/32) := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)).trans ?_
    rw [show 256 = (2:ℕ)^8 by decide,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) he
  unfold decay
  field_simp
  have hh' : (n:ℝ) * 2^(m/64) * 256 ≤ 2^(m/32) := by exact_mod_cast hh
  linarith

theorem site_budget {ι : Type} (A : Finset ι) (f : ι → ℕ)
    (hlarge : ∀ i ∈ A, 4096 ≤ f i)
    (hcnt : ∀ m, (A.filter (fun i => f i = m)).card ≤ 2^(m/1000)) :
    (∑ i ∈ A, decay (f i / 32)) ≤ 1/2 := by
  have hm : ∀ i ∈ A, f i ∈ A.image f := fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ m ∈ A.image f, decay (m/64) / 256 := by
      apply sum_le_sum
      intro m h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      calc
        _ = ∑ _j ∈ A.filter (fun j => f j = f i), decay (f i/32) := by
          apply sum_congr rfl
          intro j hj
          rw [(mem_filter.mp hj).2]
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact count_decay (hlarge i hi) (hcnt _)
    _ ≤ _ := by
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul]
      linarith [decay_blocks (A.image f)]

theorem exp_nat (t : ℕ) : Real.exp t ≤ (2:ℝ)^(2*t) := by
  have he : Real.exp (1/2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg] at h
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (1/2)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h'
    linarith
  have h₁ : Real.exp 1 ≤ (2:ℝ)^2 := by
    rw [show (1:ℝ) = 1/2 + 1/2 by norm_num,Real.exp_add,← pow_two]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he _
  rw [pow_mul,← mul_one (t:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h₁ _

theorem activity_decay {m t : ℕ} (hl : 4096 ≤ m) (hf : 1000*t ≤ m) :
    decay (m/20) * Real.exp t ≤ decay (m/32) := by
  refine (mul_le_mul_of_nonneg_left (exp_nat t) (decay_pos _).le).trans ?_
  have he : 2 * t + m/32 ≤ m/20 := by omega
  have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) he
  rw [pow_add] at hp
  unfold decay
  field_simp
  linarith

#print axioms decay_blocks
#print axioms site_budget
#print axioms exp_nat
#print axioms activity_decay

end SentinelGrid
