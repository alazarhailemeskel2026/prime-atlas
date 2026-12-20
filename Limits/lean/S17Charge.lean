import S17Defs
set_option autoImplicit false

/-!
# Total charge for ordered pairs

At a point covered by m balls, the m(m−1) ordered pairs of distinct
indices contribute exactly 2 · 12252240 · (m−1) in total. At m = 0
the correction for a hole cancels the subtraction of one. The argument
counts indices and hence also permits repeated centers.
-/

namespace Cube.S17

private theorem evenSize : sum 15 (fun y => ind (wt y % 2 = 0)) = 16384 := by
  have h (y : W 15) :
      ind (wt y % 2 = 0) = 1 - ind (wt y % 2 = 1) := by
    unfold ind
    split <;> split <;> omega
  rw [sum_congr h, sum_sub, sum_const, odd_sum]
  decide

private theorem offDiagonal (f : Ix → Int) (hf : ∀ i, f i * f i = f i) :
    s17 (fun i => s17 (fun j => ind (i ≠ j) * f i * f j)) =
      s17 f * (s17 f - 1) := by
  have row (i : Ix) :
      s17 (fun j => ind (i ≠ j) * f i * f j) = f i * (s17 f - 1) := by
    calc
      _ = s17 (fun j => f i * f j - ind (i = j) * f i) := by
        apply s17_congr
        intro j
        by_cases h : i = j <;> simp [h, ind, hf]
      _ = _ := by rw [s17_sub, mul_s17, s17_mul, s17_delta', Int.one_mul,
                      Int.mul_sub, Int.mul_one]
  rw [s17_congr row, s17_mul]

private theorem exactDivision (m : Int) (lo : 0 ≤ m) (hi : m ≤ 17) :
    m * (m - 1) * (2 * 12252240 / m) = 2 * 12252240 * (m - 1 + ind (m = 0)) := by
  have table : ∀ d : Fin 18, (d.val : Int) * ((d.val : Int) - 1) *
      (2 * 12252240 / (d.val : Int)) =
      2 * 12252240 * ((d.val : Int) - 1 + ind ((d.val : Int) = 0)) := by
    decide +kernel
  simpa only [Int.toNat_of_nonneg lo] using table ⟨m.toNat, by omega⟩

private theorem residue (C : Code) (he : EvenCode C) (y : W 15) :
    m C y - 1 + ind (m C y = 0) = m C y - ind (wt y % 2 = 0) + hole C y := by
  by_cases hy : wt y % 2 = 0
  · have h : m C y = mass C y := by
      apply s17_congr
      intro i
      have p := dist_parity y (C i)
      have e := he i
      have d : dist y (C i) % 2 = 0 := by omega
      simp only [cap, ball, d, true_and]
    simp only [hole, h, hy, true_and, ind, ↓reduceIte]
  · have z (i : Ix) : cap (dist y (C i)) = 0 := by
      have p := dist_parity y (C i)
      have e := he i
      have d : ¬ dist y (C i) % 2 = 0 := by omega
      simp [cap, ind, d]
    have h : m C y = 0 := by unfold m; rw [s17_congr z, s17_const, Int.mul_zero]
    simp [hole, h, hy, ind]

private theorem pointCharge (C : Code) (he : EvenCode C) (y : W 15) :
    s17 (fun i => s17 (fun j =>
      ind (i ≠ j) * cap (dist y (C i)) * cap (dist y (C j)) * (2 * 12252240 / m C y))) =
      2 * 12252240 * (m C y - ind (wt y % 2 = 0) + hole C y) := by
  have lo : 0 ≤ m C y := s17_nonneg (fun _ => ind_nonneg)
  have hi : m C y ≤ 17 := by
    calc
      _ ≤ s17 (fun _ => 1) := s17_le (fun _ => ind_le_one)
      _ = 17 := by rw [s17_const]; rfl
  have sq (i : Ix) : cap (dist y (C i)) * cap (dist y (C i)) = cap (dist y (C i)) := by
    unfold cap ind
    split <;> decide
  rw [← residue C he y, ← exactDivision _ lo hi]
  simp only [s17_mul]
  rw [offDiagonal (fun i => cap (dist y (C i))) sq]
  rfl

private theorem totalMass (C : Code) : sum 15 (m C) = 25007 := by
  unfold m
  rw [sum_s17_comm, s17_congr (fun i => Optimal.capSum (C i)), s17_const]
  rfl

theorem totalCharge (C : Code) (he : EvenCode C) (_hd : Distinct C) :
    s17 (fun i => s17 (fun j => charge C i j)) = 2 * 12252240 * (8623 + holes C) := by
  calc
    _ = sum 15 (fun y => s17 (fun i => s17 (fun j =>
          ind (i ≠ j) * cap (dist y (C i)) * cap (dist y (C j)) *
            (2 * 12252240 / m C y)))) := by
      symm
      rw [sum_s17_comm]
      apply s17_congr
      intro i
      rw [sum_s17_comm]
      rfl
    _ = _ := by
      rw [sum_congr (pointCharge C he), mul_sum, sum_add, sum_sub, totalMass, evenSize]
      rfl

#print axioms totalCharge
end Cube.S17
