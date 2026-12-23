import Erdos1183Linear
import PairOptimal

/-!
# The finite paired rate and its realization

Uyar proved the extended limit identity for the paired scores. Here
the linear rank-coloring theorem makes that limit finite. A single
rank coloring attains the resulting slope with additive constant one.
-/

set_option autoImplicit false
noncomputable section
open LinearWord Filter
open scoped Topology
namespace Erdos1183.Pair

theorem bounded : Bounded := by
  obtain ⟨C,w,hw⟩ := rank_word
  exact ⟨C,fun n => (minimal_rank w n).trans (hw n).1⟩

theorem finite_rate :
    1 ≤ η ∧
    Tendsto (fun n : ℕ => (paired n:ℝ)/n) atTop (𝓝 η) ∧
    Tendsto (fun n : ℕ => (byRank n:ℝ)/n) atTop (𝓝 η) ∧
    ∃ w : Word, ∀ n : ℕ, 0 < n → (score (rank w n):ℝ) ≤ η*n+1 :=
  ⟨one_le bounded,(paired_limit bounded).1,(paired_limit bounded).2,optimal_word bounded⟩

#print axioms bounded
#print axioms finite_rate
end Erdos1183.Pair
