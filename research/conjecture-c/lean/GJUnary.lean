import GJModel

open Finset

namespace GJ

/-- With at most one nonzero coefficient per form, a nonempty set of
valid assignments is exactly the Cartesian product of its projections.
Each projection is a singleton or the full two-element Boolean set. -/
theorem unary {α ι : Type*} [Fintype α] (a : ι → α → ℝ) (b : ι → ℝ)
    (hs : ∀ i, ∀ j k, a i j ≠ 0 → a i k ≠ 0 → j = k) :
    (hits a b).card = 0 ∨ ∃ m : ℕ, (hits a b).card = 2^m := by
  classical
  by_cases h : (hits a b).card = 0
  · exact Or.inl h
  right
  obtain ⟨x₀,h₀⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  let S : α → Finset Bool := fun j => (hits a b).image fun x => x j
  have box : hits a b = Fintype.piFinset S := by
    ext x
    rw [Fintype.mem_piFinset]
    constructor
    · intro hx j
      exact mem_image.mpr ⟨x,hx,rfl⟩
    intro hx
    apply (mem_hits a b x).mpr
    intro i
    have witness : ∃ y ∈ hits a b, ∀ k, a i k ≠ 0 → y k = x k := by
      by_cases hi : ∃ j, a i j ≠ 0
      · obtain ⟨j,hj⟩ := hi
        obtain ⟨y,hy,hyj⟩ := mem_image.mp (hx j)
        refine ⟨y,hy,fun k hk => ?_⟩
        rw [hs i k j hk hj]
        exact hyj
      · exact ⟨x₀,h₀,fun k hk => (hi ⟨k,hk⟩).elim⟩
    obtain ⟨y,hy,hxy⟩ := witness
    have heq : value (a i) x = value (a i) y := by
      apply sum_congr rfl
      intro k _
      by_cases hk : a i k = 0
      · simp [hk]
      · rw [hxy k hk]
    rw [heq]
    exact (mem_hits a b y).mp hy i
  let e : α → ℕ := fun j => if (S j).card = 2 then 1 else 0
  have cardS (j : α) : (S j).card = 2 ^ e j := by
    have hpos : 0 < (S j).card :=
      card_pos.mpr ⟨x₀ j,mem_image.mpr ⟨x₀,h₀,rfl⟩⟩
    have hle : (S j).card ≤ 2 := by simpa using card_le_univ (S j)
    by_cases hj : (S j).card = 2
    · simp [e,hj]
    · have h1 : (S j).card = 1 := by omega
      simp [e,h1]
  refine ⟨∑ j, e j, ?_⟩
  rw [box,Fintype.card_piFinset,← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun j _ => cardS j

#print axioms unary
end GJ
