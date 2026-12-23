import LinearWord

/-!
# The statement with the quantifiers expanded

The parameter in the original sublattice problem quantifies over all
maps from the power set to the two colors. The witness for the upper
bound is a single coloring of ranks. Both parts use the same binary
operations and neither prescribes a bottom or a top.
-/

set_option autoImplicit false
open Finset LinearWord
noncomputable section
namespace Erdos1183

theorem chain_expanded (n : ℕ) (c : Finset (Fin n) → Bool) :
    ∃ (b : Bool) (F : Finset (Finset (Fin n))), F.Nonempty ∧
      (∀ S ∈ F, c S = b) ∧
      (∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F ∧ S ∩ T ∈ F) ∧ n+1 ≤ 2*F.card := by
  obtain ⟨b,F,hn,hc,hm,h⟩ := guaranteed_iff.mpr (chain_lower n) c
  exact ⟨b,F,hn,hm,hc,by omega⟩

theorem upper_expanded {w : ℕ → Bool} {C n : ℕ}
    (h : M (rank w n) true + M (rank w n) false ≤ C*(n+1))
    (b : Bool) (F : Finset (Finset (Fin n)))
    (hm : ∀ S ∈ F, w S.card = b)
    (hc : ∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F ∧ S ∩ T ∈ F) : F.card ≤ C*(n+1) := by
  have hb : F.card ≤ M (rank w n) b := card_le_M ⟨hc,hm⟩
  cases b <;> omega

/-- A consumer can check these elementary quantifiers without unfolding
any of the intermediate probabilistic or order theoretic definitions. -/
theorem expanded_of_word {C : ℕ} {w : ℕ → Bool}
    (hw : ∀ n : ℕ, M (rank w n) true + M (rank w n) false ≤ C*(n+1)) :
    ∀ n : ℕ,
      (∀ c : Finset (Fin n) → Bool, ∃ (b : Bool) (F : Finset (Finset (Fin n))),
         F.Nonempty ∧ (∀ S ∈ F, c S = b) ∧
         (∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F ∧ S ∩ T ∈ F) ∧ n+1 ≤ 2*F.card) ∧
      (∀ (b : Bool) (F : Finset (Finset (Fin n))),
         (∀ S ∈ F, w S.card = b) →
         (∀ S ∈ F, ∀ T ∈ F, S ∪ T ∈ F ∧ S ∩ T ∈ F) → F.card ≤ C*(n+1)) :=
  fun n => ⟨chain_expanded n, upper_expanded (hw n)⟩

#print axioms expanded_of_word
end Erdos1183
