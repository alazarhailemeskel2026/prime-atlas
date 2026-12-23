import MonitorListsSummary

/-!
# The choice of nonempty lists only at levels above H

The number of levels, the list length and the two normalized thresholds
are separate parameters. They can vary over the finite experiment.
The same bounded family works for all assignments of the current factors.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace MonitorLists.System
variable {α β : Type} (D : MonitorLists.System α β)

structure Selection (t : ℕ) (A H : ℝ) where
  S : ℕ → Finset (List α)
  good : ∀ j < D.m, D.Tests (S j) t
  high : ∀ j < D.m, ∀ l ∈ S j, H < (2:ℝ)^j
  cost : (∑ j ∈ range D.m, price (S j) t (2^j)) ≤
        D.m * (2 * (D.U.card + 1 : ℝ) * (32/H)^t)
  serve : ∀ F : α × β → ℝ, D.Factors F →
        (∀ w ∈ D.U, D.p w * D.value F w ≤ A) →
        (∀ j < D.m, D.Passed (S j) t (2^j) F) →
        (∑ w ∈ D.U, D.p w * D.value F w) ≤ 1 + D.m * H

theorem selection {t : ℕ} {A H : ℝ} (ht : 0 < t) (ha : 0 ≤ A) (hh : 0 < H)
    (hl : (D.blocked t : ℝ) * A ≤ H/2) : Nonempty (D.Selection t A H) := by
  have h := fun j : ℕ => D.test_tail (x := 2^j) ht ha hh (by positivity) hl
  choose S hs hprice htest using h
  let T := fun j : ℕ => if H < (2:ℝ)^j then S j else ∅
  refine ⟨⟨T,?_,?_,?_,?_⟩⟩
  · intro j _
    by_cases he : H < (2:ℝ)^j
    · simpa [T,he] using hs j
    · simp [T,he,Tests]
  · intro j _ l hl'
    by_contra he
    simp [T,he] at hl'
  · have hle (j : ℕ) : price (T j) t (2^j) ≤ 2 * (D.U.card + 1 : ℝ) * (32/H)^t := by
      by_cases he : H < (2:ℝ)^j
      · simpa [T,he] using hprice j
      · simp only [T,if_neg he,price,card_empty,Nat.cast_zero,zero_div]
        positivity
    simpa using (sum_le_sum (s := range D.m) fun j _ => hle j)
  · intro F hf hp hpass
    apply D.sum_of_tails _ (D.value_le hf)
    intro j hj
    by_cases he : H < (2:ℝ)^j
    · exact htest j F hf hp (by simpa [T,he] using hpass j hj)
    · exact (mul_le_of_le_one_left (by positivity) (D.tail_le _ _)).trans (le_of_not_gt he)

#print axioms selection
end MonitorLists.System
