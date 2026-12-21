import BooleanBound

/-! A uniform squared bound for two-point probabilities. No asymptotic
estimate or numerical approximation of the binomial coefficient is used. -/
namespace GJ

private def oddLayer (j : ℕ) := (2*j+1).choose j

private theorem even_layer (j : ℕ) :
    (2*j+2).choose (j+1) = 2 * oddLayer j := by
  have sym : (2*j+1).choose (j+1) = oddLayer j := by
    have k : j ≤ 2*j+1 := by omega
    have h := Nat.choose_symm k
    rw [show 2*j+1-j=j+1 by omega] at h
    exact h
  rw [Nat.choose_succ_succ,sym]
  unfold oddLayer
  omega

private theorem layer_step (j : ℕ) :
    (j+2) * oddLayer (j+1) = 2*(2*j+3)*oddLayer j := by
  have h := Nat.succ_mul_choose_eq (2*j+2) (j+1)
  rw [even_layer] at h
  unfold oddLayer at *
  rw [show 2*(j+1)+1 = 2*j+3 by omega]
  change (2*j+3) * (2 * (2*j+1).choose j) = (2*j+3).choose (j+2) * (j+2) at h
  have sym := Nat.choose_symm (show j+1 ≤ 2*j+3 by omega)
  rw [show 2*j+3-(j+1)=j+2 by omega] at sym
  rw [sym] at h
  rw [Nat.mul_comm (j+2), ← h]
  ring

private theorem layer_bound (j : ℕ) (hj : 1 ≤ j) :
    (2*j+5) * oddLayer j ^ 2 ≤ 4 * (2^(2*j))^2 := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j _ ih =>
    have aux : (2*j+7)*(2*j+3)^2 ≤ 4*(j+2)^2*(2*j+5) := by
      nlinarith
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := j+2) (n := 2) (by omega))
    calc
      (j+2)^2 * ((2*(j+1)+5) * oddLayer (j+1)^2)
        =  (2*j+7) * ((j+2) * oddLayer (j+1))^2 := by ring
      _ = ((2*j+7)*(2*j+3)^2) * (4 * oddLayer j ^ 2) := by rw [layer_step]; ring
      _ ≤ 4*(j+2)^2*(2*j+5) * (4 * oddLayer j ^ 2) := Nat.mul_le_mul_right _ aux
      _ = 16*(j+2)^2 * ((2*j+5) * oddLayer j ^ 2) := by ring
      _ ≤ 16*(j+2)^2 * (4 * (2^(2*j))^2) := Nat.mul_le_mul_left _ ih
      _ = (j+2)^2 * (4 * (2^(2*(j+1)))^2) := by
        rw [Nat.mul_add, Nat.mul_one, pow_add]
        ring

theorem central_bound (m : ℕ) (hm : 2 ≤ m) :
    (m+4) * (Nat.choose (m+1) ((m+1)/2))^2 ≤ 4 * (2^m)^2 := by
  let j := m / 2
  have hj : 1 ≤ j := by dsimp [j]; omega
  have h := layer_bound j hj
  have cases : m = 2*j ∨ m = 2*j+1 := by dsimp [j]; omega
  rcases cases with he|ho
  · rw [he,show (2*j+1)/2=j by omega]
    exact (Nat.mul_le_mul_right _ (show 2*j+4 ≤ 2*j+5 by omega)).trans h
  · rw [ho,show (2*j+1+1)/2=j+1 by omega,even_layer,pow_succ (2:ℕ) (2*j)]
    nlinarith only [h]

/-- A density δ among m independent fresh input bits implies
(m+4)δ² ≤ 4 if at least two coefficients are nonzero and all m
listed coefficients are nonzero. -/
theorem support_bound {α : Type*} [Fintype α] (a : α → ℝ)
    (ha : ∀ i, a i ≠ 0) (b : ℝ) (A : Finset (α → Bool))
    (hA : ∀ x ∈ A, b + value a x = 0 ∨ b + value a x = 1)
    (hm : 2 ≤ Fintype.card α) :
    (Fintype.card α + 4) * A.card^2 ≤ 4 * (2^Fintype.card α)^2 := by
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (boolean_bound a ha b A hA) 2)).trans
    (central_bound _ hm)

#print axioms support_bound
end GJ
