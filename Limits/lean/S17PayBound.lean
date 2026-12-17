import S17Defs
set_option autoImplicit false

/-!
# Lower bounds for the charge of an ordered pair

Each point in the intersection has multiplicity between 2 and 17.
The factor 12252240 makes division by every such multiplicity exact.
Sum the pointwise inequality over the intersection before cancelling
its size. If the intersection is empty, the hypothesis at 2 gives A ≤ 0.
-/
namespace Cube.S17

private theorem exactDiv (t : Int) (lb : 2 ≤ t) (ub : t ≤ 17) :
    (2 * 12252240 / t) * t = 2 * 12252240 := by
  have checks : ∀ j : Fin 18, 2 ≤ (j.val : Int) →
      (2 * 12252240 / (j.val : Int)) * (j.val : Int) = 2 * 12252240 := by decide +kernel
  have h := checks ⟨t.toNat, by omega⟩ (by simp only; omega)
  simpa only [Int.toNat_of_nonneg (show 0 ≤ t by omega)] using h

private theorem unitBound (t p M A B : Int) (lb : 2 ≤ t) (ub : t ≤ 17)
    (h : A*t ≤ p*(2*M + t*(t-2)*B)) :
    12252240 * (A - p * B * (t-2)) ≤ p * M * ((2 * 12252240) / t) := by
  have e := exactDiv t lb ub
  apply Int.le_of_mul_le_mul_right _ (show 0 < t by omega)
  rw [Int.mul_assoc (p*M), e]
  rw [Int.mul_assoc 12252240, show p * M * (2 * 12252240) = 12252240 * (p * (2 * M)) by ac_rfl]
  apply Int.mul_le_mul_of_nonneg_left _ (show (0:Int) ≤ 12252240 by decide)
  rw [Int.sub_mul, show p * B * (t-2) * t = p * (t * (t-2) * B) by ac_rfl]
  rw [Int.mul_add p] at h
  omega

private theorem sumBound {n : Nat} (f g : W n → Int) (p M A B : Int)
    (hp : sum n f = p)
    (ha : ∀ x, f x = 0 ∨ f x = 1 ∧ 2 ≤ g x ∧ g x ≤ 17)
    (h : ∀ t : Int, 2 ≤ t → t ≤ 17 → A * t ≤ p * (2 * M + t * (t - 2) * B)) :
    12252240 * (A - B * sum n (fun x => f x * (g x - 2))) ≤
      M * sum n (fun x => f x * ((2 * 12252240) / g x)) := by
  by_cases pos : 0 < p
  · have localBound (x : W n) :
        12252240 * (A * f x - p * B * (f x * (g x - 2))) ≤
          p * M * (f x * ((2 * 12252240) / g x)) := by
      rcases ha x with z | ⟨one, lo, hi⟩
      · simp only [z, Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.le_refl]
      · rw [one, Int.one_mul, Int.one_mul, Int.mul_one]
        exact unitBound _ _ _ _ _ lo hi (h _ lo hi)
    have step := sum_le localBound
    rw [mul_sum, sum_sub, mul_sum, hp, mul_sum, mul_sum] at step
    apply Int.le_of_mul_le_mul_left _ pos
    rw [← Int.mul_assoc p M]
    rw [Int.mul_left_comm p 12252240, Int.mul_sub, Int.mul_comm p A,
      ← Int.mul_assoc p B]
    exact step
  · have z (x : W n) : f x = 0 := by
      have le := term_le_sum (f := f) (fun u => by have := ha u; omega) x
      have := ha x
      omega
    have b := h 2 (by decide) (by decide)
    have eq : p = 0 := by
      rw [← hp, funext z, sum_const, Int.mul_zero]
    simp only [z, Int.zero_mul, sum_const, Int.mul_zero]
    rw [eq, Int.zero_mul] at b
    omega

private theorem removeTwo (f : Ix → Int) (i j : Ix) (ne : i ≠ j) :
    s17 (fun k => ind (k≠i ∧ k≠j) * f k) = s17 f - f i - f j := by
  have eq (k : Ix) : ind (k≠i ∧ k≠j) * f k =
      f k - ind (k=i) * f i - ind (k=j) * f j := by
    by_cases ki : k=i
    · subst k
      simp [ind, ne]
    by_cases kj : k=j
    · subst k
      simp [ind, ki]
    simp [ind, ki, kj]
  rw [s17_congr eq, s17_sub, s17_sub, s17_mul, s17_mul, s17_delta, s17_delta,
    Int.one_mul, Int.one_mul]

private theorem cap01 (d : Nat) : cap d = 0 ∨ cap d = 1 := by
  unfold cap ind
  split <;> simp

private theorem pairCases (a b : Nat) :
    cap a * cap b = 0 ∨ cap a = 1 ∧ cap b = 1 := by
  rcases cap01 a with x | x
  · rw [x, Int.zero_mul]; exact Or.inl rfl
  rcases cap01 b with y | y
  · rw [y, Int.mul_zero]; exact Or.inl rfl
  exact Or.inr ⟨x,y⟩

private theorem pairRange (C : Code) (i j : Ix) (ne : i ≠ j) (y : W 15) :
    cap (dist y (C i)) * cap (dist y (C j)) = 0 ∨
      cap (dist y (C i)) * cap (dist y (C j)) = 1 ∧ 2 ≤ m C y ∧ m C y ≤ 17 := by
  rcases pairCases (dist y (C i)) (dist y (C j)) with z | ⟨x, w⟩
  · exact Or.inl z
  have lo : 0 ≤ s17 (fun k => ind (k≠i ∧ k≠j) * cap (dist y (C k))) :=
    s17_nonneg (fun _ => Int.mul_nonneg ind_nonneg ind_nonneg)
  rw [removeTwo _ i j ne, x, w] at lo
  have hi : m C y ≤ s17 (fun _ => 1) := s17_le (fun _ => ind_le_one)
  rw [s17_const] at hi
  change m C y ≤ 17 at hi
  exact Or.inr ⟨by rw [x,w]; rfl, by unfold m; omega, hi⟩

private theorem evenPair (C : Code) (he : EvenCode C) (i j : Ix) :
    dist (C i) (C j) % 2 = 0 := by
  rw [dist_parity]
  have := he i
  have := he j
  omega

/-- Every shared point contributes once per additional covering center. -/
private theorem thirdCenters (C : Code) (he : EvenCode C) (hd : Distinct C)
    (i j : Ix) (ne : i ≠ j) :
    tripleSum C i j =
      sum 15 (fun y => cap (dist y (C i)) * cap (dist y (C j)) * (m C y - 2)) := by
  calc
    _ = s17 (fun k => sum 15 (fun y => cap (dist y (C i)) * cap (dist y (C j)) *
          (ind (k≠i ∧ k≠j) * cap (dist y (C k))))) := by
      apply s17_congr
      intro k
      by_cases hk : k≠i ∧ k≠j
      · simp only [show ind (k≠i ∧ k≠j) = 1 from if_pos hk, Int.one_mul]
        exact (Optimal.tripleInter (C i) (C j) (C k) (evenPair C he i j) (evenPair C he i k)
          (evenPair C he j k) (fun h => ne (hd i j h))
          (fun h => hk.1 (hd i k h).symm) (fun h => hk.2 (hd j k h).symm)).symm
      · simp only [show ind (k≠i ∧ k≠j) = 0 from if_neg hk, Int.zero_mul, Int.mul_zero, sum_const]
    _ = _ := by
      rw [s17_sum_comm]
      apply sum_congr
      intro y
      rw [mul_s17, removeTwo _ i j ne]
      rcases pairCases (dist y (C i)) (dist y (C j)) with z | ⟨x, w⟩
      · rw [z, Int.zero_mul, Int.zero_mul]
      · rw [x,w]
        simp only [Int.one_mul]
        unfold m
        omega

/-- An affine lower bound in the sum of triple intersections for this pair. -/
theorem chargeBound (C : Code) (he : EvenCode C) (hd : Distinct C)
    (i j : Ix) (ne : i ≠ j) (M A B : Int)
    (h : ∀ t : Int, 2 ≤ t → t ≤ 17 →
      A * t ≤ P (edge C i j) * (2 * M + t * (t - 2) * B)) :
    12252240 * (A - B * tripleSum C i j) ≤ M * charge C i j := by
  rw [thirdCenters C he hd i j ne]
  simp only [charge, show ind (i≠j) = 1 by simp [ind, ne], Int.one_mul]
  exact sumBound (fun y => cap (dist y (C i)) * cap (dist y (C j))) (m C)
    (P (edge C i j)) M A B
    (Optimal.pairInter (C i) (C j) (evenPair C he i j) (fun h => ne (hd i j h)))
    (pairRange C i j ne) h

#print axioms chargeBound
end Cube.S17
