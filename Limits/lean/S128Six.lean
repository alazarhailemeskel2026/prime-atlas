import S128Overlap
set_option autoImplicit false

/-!
# The sixth shell about a fixed center

A repeated hit at a target covered by j can be charged to exactly one
further center there for each additional coverage. At a target missed by
j, the charge is zero. The total repeated coverage is bounded by the sum
of the individual capacities less the number of distinct covered targets.
-/
namespace Cube.S17.Adv

private def six (d : Nat) : Int := ind (d = 6)

private theorem sizeSix (x : W 15) : sum 15 (fun t => six (dist t x)) = 5005 := by
  have h := sum_inter six (fun _ => 1) x x
  simp only [Int.mul_one, dist_self] at h
  rw [h]
  decide +kernel

/-- Clipping at ten can increase the bound on single-center hits. -/
private theorem checkCap : ∀ d : Fin 16, d.val % 2 = 0 →
    inter six cap 15 d.val ≤
      715 * ind (kind d.val = 2) + 715 * ind (kind d.val = 4) +
      595 * ind (kind d.val = 6) + 420 * ind (kind d.val = 8) +
      210 * ind (kind d.val = 10) := by decide +kernel

private theorem evenEdges (C : Code) (he : EvenCode C) (i j : Ix) :
    dist (C i) (C j) % 2 = 0 := by
  rw [dist_parity]
  have := he i
  have := he j
  omega

private theorem hitsSix (C : Code) (he : EvenCode C) (i : Ix) :
    sum 15 (fun t => six (dist t (C i)) * m C t) ≤
      715 * count C i 2 + 715 * count C i 4 + 595 * count C i 6 +
      420 * count C i 8 + 210 * count C i 10 := by
  simp only [m, count, ← mul_s17, ← s17_add]
  rw [sum_s17_comm]
  apply s17_le
  intro k
  rw [sum_inter]
  exact checkCap ⟨_, Nat.lt_succ_of_le (dist_le _ _)⟩ (evenEdges C he i k)

/-- With j fixed, count common hits only with other centers. -/
private theorem repeats (f : Ix → Int) (hf : ∀ k, f k = 0 ∨ f k = 1) (i j : Ix) :
    s17 (fun k => onPair i j k * (f j * f k)) ≤ s17 f - 1 + ind (s17 f = 0) := by
  rcases hf j with zero | one
  · simp only [zero, Int.zero_mul, Int.mul_zero, s17_const]
    have h : 0 ≤ s17 f := s17_nonneg (fun k => by have := hf k; omega)
    unfold ind
    split <;> omega
  · have b (k : Ix) : onPair i j k * (f j * f k) ≤ f k - ind (k=j) := by
      by_cases eq : k = j
      · subst k
        simp [onPair, ind, one]
      · have h := hf k
        simp only [one, Int.one_mul, onPair, ind, if_neg eq]
        split <;> omega
    have h := s17_le b
    rw [s17_sub, s17_delta] at h
    exact Int.le_trans h (Int.le_add_of_nonneg_right ind_nonneg)

private theorem pointSix (C : Code) (he : EvenCode C) (i j : Ix) (t : W 15) :
    s17 (fun k => onPair i j k *
      (six (dist t (C i)) * cap (dist t (C j)) * cap (dist t (C k)))) ≤
      six (dist t (C i)) * m C t - six (dist t (C i)) + hole C t := by
  by_cases shell : dist t (C i) = 6
  · have even : wt t % 2 = 0 := by
      have := dist_parity t (C i)
      have := he i
      omega
    have eq : mass C t = m C t := by
      apply s17_congr
      intro k
      have d : dist t (C k) % 2 = 0 := by
        rw [dist_parity]
        have := he k
        omega
      simp only [ball, cap, d, true_and]
    have bit (k : Ix) : cap (dist t (C k)) = 0 ∨ cap (dist t (C k)) = 1 := by
      unfold cap ind
      split <;> simp
    simp only [show six (dist t (C i)) = 1 from if_pos shell, Int.one_mul,
      hole, even, eq, true_and]
    exact repeats (fun k => cap (dist t (C k))) bit i j
  · simp only [show six (dist t (C i)) = 0 from if_neg shell,
      Int.zero_mul, Int.mul_zero, s17_const, Int.sub_zero, Int.zero_add]
    exact ind_nonneg

/-- An upper bound on the sum of all sixth-shell overlaps with neighbor j. -/
theorem shell6 (C : Code) (he : EvenCode C) (hd : Distinct C) (hh : holes C ≤ 127)
    (i j : Ix) (ne : j ≠ i) :
    s17 (fun k => onPair i j k * F (edge C i j) (edge C i k) (edge C j k)) ≤
      715 * count C i 2 + 715 * count C i 4 + 595 * count C i 6 +
      420 * count C i 8 + 210 * count C i 10 - 4878 := by
  have pair (k : Ix) :
      onPair i j k * F (edge C i j) (edge C i k) (edge C j k) ≤
        sum 15 (fun t => onPair i j k *
          (six (dist t (C i)) * cap (dist t (C j)) * cap (dist t (C k)))) := by
    rw [mul_sum]
    by_cases hk : k ≠ i ∧ k ≠ j
    · rw [show onPair i j k = 1 from if_pos ⟨ne, hk⟩, Int.one_mul, Int.one_mul]
      exact common6 (C i) (C j) (C k) (evenEdges C he i j) (evenEdges C he i k)
        (evenEdges C he j k) (fun h => ne (hd i j h).symm)
        (fun h => hk.1 (hd i k h).symm) (fun h => hk.2 (hd j k h).symm)
    · simp [onPair, ind, hk]
  have pairs := s17_le pair
  rw [s17_sum_comm] at pairs
  have bound := Int.le_trans pairs (sum_le (pointSix C he i j))
  rw [sum_add, sum_sub, sizeSix] at bound
  have hits := hitsSix C he i
  unfold holes at hh
  omega

#print axioms shell6
end Cube.S17.Adv
