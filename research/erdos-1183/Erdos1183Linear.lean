import TransferConnect
import MonitorListsAssembly
import LinearConclusions

/-!
# The two-operation growth question in Erdős–Ulam problem 1183

The function f quantifies over arbitrary two-colorings. The common
upper bound is witnessed simultaneously in all dimensions by one
coloring of the ranks. Bottom and top elements of the ambient
Boolean lattice are optional. The last theorem spells out all
quantifiers using finite sets and Booleans only.
-/

set_option autoImplicit false
open Finset LinearWord
namespace Erdos1183

theorem rank_word :
    ∃ (C : ℕ) (w : ℕ → Bool), ∀ n : ℕ,
      M (rank w n) true + M (rank w n) false ≤ C * (n + 1) ∧
      (n + 2) / 2 ≤ f n ∧ f n ≤ C * (n + 1) :=
  PilotTransfer.linear_of_experiments TransferConnect.transfer MonitorLists.experiments

/-- The order of growth of the original two-operation parameter. -/
theorem linear_growth :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → n ≤ 2 * f n ∧ f n ≤ C * n := by
  obtain ⟨C,h⟩ :=
    PilotTransfer.order_of_experiments TransferConnect.transfer MonitorLists.experiments
  exact ⟨2*C,h⟩

/-- An expanded statement with no project-specific definitions in the conclusion. -/
theorem sublattices :
    ∃ (C : ℕ) (w : ℕ → Bool), ∀ n : ℕ,
      (∀ c : Finset (Fin n) → Bool, ∃ (b : Bool) (F : Finset (Finset (Fin n))),
         F.Nonempty ∧ (∀ S ∈ F, c S = b) ∧
         (∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F ∧ S ∩ T ∈ F) ∧ n+1 ≤ 2*F.card) ∧
      (∀ (b : Bool) (F : Finset (Finset (Fin n))),
         (∀ S ∈ F, w S.card = b) →
         (∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F ∧ S ∩ T ∈ F) → F.card ≤ C*(n+1)) := by
  obtain ⟨C,w,hw⟩ := rank_word
  exact ⟨C,w,expanded_of_word (C := C) (w := w) (fun n => (hw n).1)⟩

#print axioms rank_word
#print axioms linear_growth
#print axioms sublattices
end Erdos1183
