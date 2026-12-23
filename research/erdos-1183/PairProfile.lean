import LinearWord
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The two paired minima and the interval transfer

The objective here adds the two separate optima in a single coloring.
Changing to the larger optimum gives the original function f. The
paired objective and its use of common endpoints are due to A. Uyar.
We keep the endpoint subtraction in the normalization.
-/

set_option autoImplicit false
noncomputable section
open Finset LinearWord
open scoped Classical
namespace Erdos1183.Pair

variable {n m : ℕ}

def score (c : Coloring n) := M c true + M c false

/-- The two minima range over all colorings and all rank words respectively. -/
def paired (n : ℕ) := Nat.find (show ∃ r : ℕ, ∃ c : Coloring n, score c = r from
    ⟨_,fun _ => false,rfl⟩)
def byRank (n : ℕ) := Nat.find (show ∃ r : ℕ, ∃ w : Word, score (rank w n) = r from
    ⟨_,fun _ => false,rfl⟩)

theorem realize (n : ℕ) : ∃ c : Coloring n, score c = paired n :=
  Nat.find_spec (show ∃ r : ℕ, ∃ c : Coloring n, score c = r from ⟨_,fun _ => false,rfl⟩)
theorem realize_rank (n : ℕ) : ∃ w : Word, score (rank w n) = byRank n :=
  Nat.find_spec (show ∃ r : ℕ, ∃ w : Word, score (rank w n) = r from ⟨_,fun _ => false,rfl⟩)

theorem minimal (c : Coloring n) : paired n ≤ score c :=
  Nat.find_min' _ ⟨c,rfl⟩

theorem minimal_rank (w : Word) (n : ℕ) : byRank n ≤ score (rank w n) :=
  Nat.find_min' _ ⟨w,rfl⟩

theorem bounds (n : ℕ) : n+1 ≤ paired n ∧ paired n ≤ byRank n := by
  obtain ⟨c,hc⟩ := realize n
  obtain ⟨w,hw⟩ := realize_rank n
  exact ⟨(chain_paired c).trans_eq hc,(minimal (rank w n)).trans_eq hw⟩

theorem compare_f (n : ℕ) : f n ≤ paired n ∧ paired n ≤ 2*f n := by
  obtain ⟨c,hc⟩ := realize n
  refine ⟨(f_le_paired c).trans_eq hc,?_⟩
  by_contra! hn
  have h : Guarantee n (f n + 1) := by
    intro u
    have hle := minimal u
    unfold score at hle
    have ex : ∃ b : Bool, f n + 1 ≤ M u b := by
      by_cases hh : f n + 1 ≤ M u true
      · exact ⟨true,hh⟩
      exact ⟨false,by omega⟩
    obtain ⟨b,hb⟩ := ex
    obtain ⟨F,hF,hsize⟩ := M_attained u b
    exact ⟨b,F,card_pos.mp (by omega),hF.1,hF.2,hb.trans_eq hsize.symm⟩
  exact (Nat.lt_succ_self _).not_ge (guaranteed_iff.mp h)

theorem prefix_of_scores {x y m : ℕ}
    (h : ∀ w : Word, ∃ l : ℕ, 0 < l ∧ l ≤ m ∧
      x*l+y ≤ y * score (rank w l)) : PrefixBound m x y := by
  intro w
  obtain ⟨l,h₁,h₂,hs⟩ := h w
  obtain ⟨R,hr,hr'⟩ := M_attained (rank w l) true
  obtain ⟨B,hb,hb'⟩ := M_attained (rank w l) false
  refine ⟨l,h₁,h₂,R,B,hr.1,hb.1,hr.2,hb.2,?_⟩
  rw [hr',hb']
  exact hs

theorem full_prefix (hm : 0 < m) : PrefixBound m (byRank m-1) m := by
  apply prefix_of_scores
  intro w
  refine ⟨m,hm,le_rfl,?_⟩
  have h := (bounds m).1.trans (bounds m).2
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ byRank m), Nat.mul_comm]
  exact Nat.mul_le_mul_left m (minimal_rank w m)

theorem move_bound {x y : ℕ} (h : PrefixBound m x y) :
    ∃ L : ℕ, ∀ n : ℕ, x*n+y ≤ y*paired n + x*L := by
  obtain ⟨L,hL⟩ := pairedTransfer h
  refine ⟨L,fun n => ?_⟩
  obtain ⟨c,he⟩ := realize n
  obtain ⟨R,B,hr,hb,hs⟩ := hL n c
  rw [← he]
  unfold score
  refine hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add ?_ ?_)) _)
  · exact card_le_M (c := c) (b := true) ⟨hr.1,fun S hS => (hr.2 _ hS).2.2⟩
  · exact card_le_M (c := c) (b := false) ⟨hb.1,fun S hS => (hb.2 _ hS).2.2⟩

#print axioms bounds
#print axioms compare_f
#print axioms full_prefix
#print axioms move_bound
end Erdos1183.Pair
