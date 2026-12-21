import GJUnary
import GJSplit

/-!
# Exposing nonlinear constraints with a uniform budget

The budget B is chosen from the coefficient family only. All shifts b
share the same B, including those produced after revealing some bits.
For each shift the count is a sum of at most 2^B powers of two.
-/
namespace GJ
open Finset
open scoped Classical
noncomputable section
universe u v

private theorem powers_sum {β : Type*} (A : Finset β) (f : β → ℕ) (L : ℕ)
    (h : ∀ i, ∃ p : List ℕ, p.length ≤ L ∧ (p.map (fun e => 2^e)).sum = f i) :
    ∃ p : List ℕ, p.length ≤ A.card * L ∧ (p.map (fun e => 2^e)).sum = ∑ i ∈ A, f i := by
  induction A using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert i A hi ih =>
    obtain ⟨ps,hps,hs⟩ := ih
    obtain ⟨p,hp,hp'⟩ := h i
    refine ⟨p ++ ps, ?_, ?_⟩
    · rw [List.length_append,card_insert_of_notMem hi,Nat.add_mul,one_mul,add_comm _ L]
      exact Nat.add_le_add hp hps
    · rw [List.map_append,List.sum_append,hp',hs,sum_insert hi]

private theorem core_aux {ι : Type v} (n : ℕ) :
    ∀ {α : Type u} [Fintype α] (a : ι → α → ℝ), Fintype.card α = n →
    ∃ B : ℕ, B ≤ Fintype.card α ∧ ∀ b : ι → ℝ,
      (B+4) * (hits a b).card^2 ≤ 4 * (2 ^ Fintype.card α)^2 ∧
      ∃ p : List ℕ, p.length ≤ 2^B ∧ (p.map (fun e => 2^e)).sum = (hits a b).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α _ a hn
    by_cases hex : ∃ k, 2 ≤ Fintype.card {j // a k j ≠ 0}
    · obtain ⟨k,hk⟩ := hex
      let S : α → Prop := fun j => a k j ≠ 0
      let c := restrict (fun j => ¬ S j) a
      have hs : 2 ≤ Fintype.card {j // S j} := hk
      have hadd : Fintype.card {j // S j} + Fintype.card {j // ¬ S j} = Fintype.card α := by
        rw [Fintype.card_subtype_compl S, Nat.add_sub_of_le (Fintype.card_subtype_le S)]
      obtain ⟨B,hB,hc⟩ := ih (Fintype.card {j // ¬ S j}) (by omega) c rfl
      change B ≤ Fintype.card {j // ¬ S j} at hB
      refine ⟨Fintype.card {j // S j}+B, by omega, fun b => ⟨?_,?_⟩⟩
      · exact split_density S a b k (fun _ => Iff.rfl) hs B (fun d => (hc d).1)
      · let f (u : {j // S j} → Bool) := (hits c (moved S a b u)).card
        obtain ⟨p,hp,hp'⟩ := powers_sum univ f (2^B) (fun u => (hc (moved S a b u)).2)
        refine ⟨p,?_,?_⟩
        · rw [pow_add]
          simpa only [card_univ,Fintype.card_fun,Fintype.card_bool] using hp
        · exact hp'.trans (card_split S a b).symm
    · have hs : ∀ i j k, a i j ≠ 0 → a i k ≠ 0 → j = k := by
        intro i j k hj hk
        have hle : Fintype.card {j // a i j ≠ 0} ≤ 1 := by
          exact Nat.le_of_lt_succ (lt_of_not_ge (fun h => hex ⟨i,h⟩))
        haveI := Fintype.card_le_one_iff_subsingleton.mp hle
        exact congrArg Subtype.val (Subsingleton.elim (⟨j,hj⟩ : {j // a i j ≠ 0}) ⟨k,hk⟩)
      refine ⟨0,zero_le _,fun b => ⟨?_,?_⟩⟩
      · have h : (hits a b).card ≤ 2 ^ Fintype.card α := by
          simpa [Fintype.card_fun] using Finset.card_le_univ (hits a b)
        exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h 2)
      · rcases unary a b hs with hz|⟨m,hm⟩
        · exact ⟨[],by simp [hz]⟩
        · exact ⟨[m],by simp [hm]⟩

/-- The same exposure budget controls all shifts of a family of
affine forms. Repetitions in the list of powers are permitted. -/
theorem core_bound {α ι : Type*} [Fintype α] (a : ι → α → ℝ) :
    ∃ B : ℕ, B ≤ Fintype.card α ∧ ∀ b : ι → ℝ,
      (B+4) * (hits a b).card^2 ≤ 4 * (2 ^ Fintype.card α)^2 ∧
      ∃ powers : List ℕ, powers.length ≤ 2^B ∧
        (powers.map (fun e => 2^e)).sum = (hits a b).card :=
  core_aux _ a rfl

#print axioms core_bound
end
end GJ
