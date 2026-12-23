import MonitorListsBounds

/-!
# The simultaneous weighted bound for a single anchor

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

theorem monitor {t : ℕ} {A H : ℝ} (ht : 0 < t) (ha : 0 ≤ A) (hh : 0 < H)
    (hl : (D.blocked t : ℝ) * A ≤ H/2) :
    ∃ S : ℕ → Finset (List α), (∀ j < D.m, D.Tests (S j) t) ∧
      (∑ j ∈ range D.m, price (S j) t (2^j)) ≤
        D.m * (2 * (D.U.card + 1 : ℝ) * (32/H)^t) ∧
      ∀ F : α × β → ℝ, D.Factors F →
        (∀ w ∈ D.U, D.p w * D.value F w ≤ A) →
        (∀ j < D.m, D.Passed (S j) t (2^j) F) →
        (∑ w ∈ D.U, D.p w * D.value F w) ≤ 1 + D.m * H := by
  have h := fun j : ℕ => D.test_tail (x := 2^j) ht ha hh (by positivity) hl
  choose S hs hprice htest using h
  refine ⟨S,fun j _ => hs j,?_,?_⟩
  · simpa using (sum_le_sum (s := range D.m) fun j _ => hprice j)
  · intro F hf hp hpass
    exact D.sum_of_tails _ (D.value_le hf) (fun j hj => htest j F hf hp (hpass j hj))

#print axioms monitor
end MonitorLists.System
