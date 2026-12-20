import OptCases
import OptPay
set_option autoImplicit false

namespace Cube.Optimal

private theorem symCheck : ∀ a b c : Fin 11, T3 a.val b.val c.val = T3 b.val a.val c.val := by
  decide +kernel

private theorem symEdge (C : Code) (i j k : W 4) :
    T3 (edge C i j) (edge C i k) (edge C j k) =
      T3 (edge C i k) (edge C i j) (edge C k j) := by
  have lim (x y : W 4) : edge C x y < 11 := by unfold edge kind; omega
  rw [show edge C k j = edge C j k by unfold edge; rw [dist_symm]]
  exact symCheck ⟨_, lim i j⟩ ⟨_, lim i k⟩ ⟨_, lim j k⟩

private theorem symPair (i j k : W 4) : onPair i j k = onPair i k j := by
  have h : (j≠i ∧ k≠i ∧ k≠j) ↔ (k≠i ∧ j≠i ∧ j≠k) :=
    ⟨fun ⟨a,b,c⟩ => ⟨b,a,c.symm⟩, fun ⟨a,b,c⟩ => ⟨b,a,c.symm⟩⟩
  simp only [onPair, ind, h]

/-- Each unordered choice of two other centers supplies the two endpoint
weights. Exchanging those centers leaves the intersection unchanged. -/
theorem rowT (C : Code) (i : W 4) (B : Nat → Int) :
    2 * sum 4 (fun j => ind (j≠i) * (B (edge C i j) * tripleSum C i j)) =
    sum 4 (fun j => sum 4 (fun k => onPair i j k *
      ((B (edge C i j) + B (edge C i k)) * T3 (edge C i j) (edge C i k) (edge C j k)))) := by
  let f (j k : W 4) := onPair i j k *
    (B (edge C i j) * T3 (edge C i j) (edge C i k) (edge C j k))
  have splitSum : sum 4 (fun j => ind (j≠i) * (B (edge C i j) * tripleSum C i j)) =
      sum 4 (fun j => sum 4 (f j)) := by
    apply sum_congr
    intro j
    simp only [tripleSum, ← mul_sum]
    apply sum_congr
    intro k
    by_cases h : j=i <;> simp [f, onPair, ind, h]
    exact Int.mul_left_comm _ _ _
  have sym (j k : W 4) : f j k + f k j = onPair i j k *
      ((B (edge C i j) + B (edge C i k)) * T3 (edge C i j) (edge C i k) (edge C j k)) := by
    unfold f
    rw [symPair i k j, symEdge C i k j, Int.add_mul, Int.mul_add]
  rw [splitSum, Int.two_mul]
  conv =>
    lhs; rhs; rw [sum_comm]
  simp only [← sum_add]
  exact sum_congr (fun j => sum_congr (sym j))

#print axioms rowT
end Cube.Optimal
