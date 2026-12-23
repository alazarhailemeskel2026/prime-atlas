import MonitorListsPlan

/-!
# From a weighted product sum to dyadic upper tails

The contribution from raising a cap x to 2x is at most x times
the mass of records at or above x. There is no need to encode the
upper endpoint of any bin, even if all products are precisely powers
of two. The last point 2^m is covered by the final cap.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace MonitorLists.System

variable {α β : Type} (D : MonitorLists.System α β)

def high (P : α → ℝ) (x : ℝ) : Finset α := D.U.filter fun w => x ≤ P w
def tail (P : α → ℝ) (x : ℝ) : ℝ := ∑ w ∈ D.high P x, D.p w
def clip (P : α → ℝ) (x : ℝ) : ℝ := ∑ w ∈ D.U, D.p w * min (P w) x

theorem tail_le (P : α → ℝ) (x : ℝ) : D.tail P x ≤ 1 := by
  apply le_trans _ D.subprob
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun w hw _ => D.nonneg w hw)

theorem clip_one (P : α → ℝ) : D.clip P 1 ≤ 1 := by
  apply le_trans _ D.subprob
  exact sum_le_sum fun w hw => mul_le_of_le_one_right (D.nonneg w hw) (min_le_right _ _)

theorem step_clip (P : α → ℝ) {x : ℝ} :
    D.clip P (x*2) ≤ D.clip P x + D.tail P x * x := by
  unfold clip tail high
  rw [sum_mul, sum_filter, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro w hw
  have hw' := D.nonneg w hw
  split
  · rename_i h
    rw [min_eq_right h]
    exact (mul_le_mul_of_nonneg_left (min_le_right (P w) (x*2)) hw').trans (by
      exact le_of_eq (by ring))
  · rename_i h
    have he : P w ≤ x := (lt_of_not_ge h).le
    rw [min_eq_left he,add_zero]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hw'

theorem clip_all (P : α → ℝ) (H : ℝ) (m : ℕ)
    (hh : ∀ j < m, D.tail P (2^j) * 2^j ≤ H) :
    D.clip P (2^m) ≤ 1 + (m : ℝ)*H := by
  induction m with
  | zero => simpa using D.clip_one P
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact (D.step_clip P (x := 2^m)).trans (add_le_add
      (ih (fun j hj => hh j (Nat.lt_succ_of_lt hj))) (hh m (Nat.lt_succ_self m)))

theorem sum_of_tails (P : α → ℝ) {H : ℝ} {m : ℕ}
    (hb : ∀ w ∈ D.U, P w ≤ 2^m)
    (hh : ∀ j < m, D.tail P (2^j) * 2^j ≤ H) :
    (∑ w ∈ D.U, D.p w * P w) ≤ 1 + (m : ℝ)*H := by
  apply le_trans _ (D.clip_all P H m hh)
  exact le_of_eq (sum_congr rfl fun w hw => by rw [min_eq_left (hb w hw)])

#print axioms sum_of_tails
end MonitorLists.System
