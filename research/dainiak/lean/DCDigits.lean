import DCBase
import Mathlib.Algebra.BigOperators.Fin

/-! The square array encodes every residue modulo two to the number of cells. -/
namespace DC

private theorem radix (b n k : ℕ) (h : k < b^n) :
    ∃ f : Fin n → Fin b, (∑ i, (f i).val * b^i.val) = k := by
  obtain ⟨f, hf⟩ := finFunctionFinEquiv.surjective (⟨k, h⟩ : Fin (b^n))
  refine ⟨f, ?_⟩
  rw [← finFunctionFinEquiv_apply, hf]

/-- Split into base-2^W digits, then split each row into W binary digits. -/
theorem digits (W k : ℕ) (h : k < 2^(W*W)) : ∃ δ : Bits W, val δ = k := by
  rw [pow_mul] at h
  obtain ⟨row, hrow⟩ := radix (2^W) W k h
  choose bit hbit using fun t => radix 2 W (row t).val (row t).isLt
  refine ⟨fun t j => decide ((bit t j).val = 1), ?_⟩
  unfold val
  rw [← hrow]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← hbit t, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (bit t j).val = 0 ∨ (bit t j).val = 1 := by omega
  rcases e with e | e <;> simp [e, pow_add, pow_mul, Nat.mul_comm]

end DC
