import DCCount
import DCSpecial
import DCDigits

/-! Parameter choice and exact residual quotient. All bounds include width zero. -/
namespace DC

theorem array_size (y : ℕ) : ∃ W : ℕ, W*W + 6*W ≤ y ∧
    y < W*W + 8*W + 7 ∧ W ≤ Nat.sqrt y := by
  let W := Nat.sqrt (y+9) - 3
  have h : 3 ≤ Nat.sqrt (y+9) := Nat.le_sqrt.mpr (by omega)
  have a : Nat.sqrt (y+9) = W+3 := by unfold W; omega
  have hl := Nat.sqrt_le (y+9)
  have hu := Nat.lt_succ_sqrt (y+9)
  rw [a, show (W+3)*(W+3) = W*W + 6*W + 9 by ring] at hl
  rw [a, show (W+3).succ * (W+3).succ = W*W + 8*W + 16 by
    simp only [Nat.succ_eq_add_one]; ring] at hu
  exact ⟨W,by omega,by omega,Nat.le_sqrt.mpr (by omega)⟩

theorem array_value {W k : ℕ} (hs : 2^(W*W+6*W) ≤ k) (hu : k < 2^(W*W+8*W+7)) :
    ∃ (δ : Bits W) (d : ℕ), k = count δ + 2^(W*W)*d ∧ d+1 ≤ 2^(8*W+7) := by
  have hp : 0 < (2 : ℕ)^(W*W) := Nat.pow_pos (by decide)
  obtain ⟨δ,hδ⟩ := digits W _ (Nat.mod_lt (k-constantPart W) hp)
  have hc := count_partition δ
  rw [special_count, hδ] at hc
  have hck := (count_le δ).trans hs
  let q := (k-constantPart W) / 2^(W*W)
  have hq : (k-constantPart W) % 2^(W*W) + 2^(W*W)*q = k-constantPart W :=
    Nat.mod_add_div _ _
  have he : k = count δ + 2^(W*W)*(q-offset δ) := by
    rw [Nat.mul_sub]
    omega
  refine ⟨δ, q-offset δ, he, ?_⟩
  rw [add_assoc _ (8*W) 7, pow_add] at hu
  have ht : 2^(W*W)*(q-offset δ) < 2^(W*W)*2^(8*W+7) := by omega
  exact Nat.lt_of_mul_lt_mul_left ht

end DC

