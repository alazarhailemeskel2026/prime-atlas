import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging the costs of deleting a coordinate

For each row and each candidate coordinate, the fiber size d counts
the rows yielding the same deletion. A truncated upper bound on their
sum leads to a lower bound on the sum of reciprocals. Over all rows,
the reciprocals sum to the number of distinct outputs of the deletion.
-/

set_option autoImplicit false
namespace ShortFactor
namespace Rows
open Finset
variable {ι α γ : Type} {C L j d : ℕ}

private theorem inverse (hd : 0 < d) (h : 2*C ≤ j*(L+1)) :
    2*(j : ℝ)*C ≤ (C : ℝ)^2 * (1 / (d : ℝ)) + (j : ℝ)^2 * (min d (L+1) : ℕ) := by
  rcases le_total d (L+1) with hsmall | hlarge
  · rw [min_eq_left hsmall, mul_one_div, ← sub_le_iff_le_add,
      le_div_iff₀ (Nat.cast_pos.mpr hd)]
    nlinarith only [sq_nonneg ((C : ℝ) - j*d)]
  rw [min_eq_right hlarge]
  have h' : 2 * (C : ℝ) ≤ (j : ℝ) * ((L+1 : ℕ) : ℝ) := by exact_mod_cast h
  apply le_add_of_nonneg_of_le (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) j)]

private theorem reciprocals (S : Finset ι) (f : ι → ℕ) (hp : ∀ i ∈ S, 0 < f i)
    (hC : 0 < C) (h : 2*C ≤ S.card*(L+1)) (hc : ∑ i ∈ S, min (f i) (L+1) ≤ C) :
    (S.card : ℝ)^2 ≤ (C : ℝ) * ∑ i ∈ S, (1 : ℝ) / (f i : ℝ) := by
  have hs := sum_le_sum (s := S) (fun i hi => inverse (hp i hi) h)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at hs
  have hh : (∑ i ∈ S, ((min (f i) (L+1) : ℕ) : ℝ)) ≤ C := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hC : 0 < (C : ℝ))
  linarith only [hs, mul_le_mul_of_nonneg_left hh (sq_nonneg (S.card : ℝ))]

private theorem sum_inverse [DecidableEq γ] (A : Finset α) (f : α → γ) :
    (∑ x ∈ A, (1 : ℝ) / ((A.filter fun y => f y = f x).card : ℝ)) = (A.image f).card := by
  have hm : ∀ x ∈ A, f x ∈ A.image f := fun x h => mem_image_of_mem f h
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ = ∑ _ ∈ A.image f, (1 : ℝ) := by
      apply sum_congr rfl
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      let B := A.filter (fun y => f y = f x)
      have hb : 0 < B.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
      calc
        _ = ∑ _ ∈ B, (1 : ℝ) / (B.card : ℝ) := by
          apply sum_congr rfl
          intro y hy
          rw [(mem_filter.mp hy).2]
        _ = 1 := by
          rw [sum_const,nsmul_eq_mul,mul_one_div,div_self (Nat.cast_pos.mpr hb).ne']
    _ = _ := by simp

/-- At least one deletion retains a fraction of at least |S|/C of the
current number of rows. The conclusion uses integers only. -/
theorem deletion [DecidableEq γ] (A : Finset α) (S : Finset ι) (g : ι → α → γ)
    (hj : 0 < S.card) (hC : 0 < C) (h : 2*C ≤ S.card*(L+1))
    (hc : ∀ x ∈ A, ∑ i ∈ S, min (A.filter (fun y => g i y = g i x)).card (L+1) ≤ C) :
    ∃ i ∈ S, A.card * S.card ≤ C * (A.image (g i)).card := by
  have hs := sum_le_sum (s := A) (fun x hx => reciprocals S
    (fun i => (A.filter (fun y => g i y = g i x)).card)
    (fun _ _ => card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩) hC h (hc x hx))
  rw [sum_const,nsmul_eq_mul,← mul_sum, sum_comm] at hs
  simp_rw [sum_inverse] at hs
  have hn : A.card * S.card^2 ≤ C * ∑ i ∈ S, (A.image (g i)).card := by exact_mod_cast hs
  by_contra hex
  have hlt (i) (hi : i ∈ S) : C * (A.image (g i)).card < A.card * S.card :=
    lt_of_not_ge (fun h => hex ⟨i,hi,h⟩)
  have hh := sum_lt_sum_of_nonempty (card_pos.mp hj) hlt
  rw [← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,
    show S.card * (A.card * S.card) = A.card * S.card^2 by ring] at hh
  exact hh.not_ge hn

#print axioms deletion
end Rows
end ShortFactor
