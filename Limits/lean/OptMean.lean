import OptHistogram
import Average
set_option autoImplicit false

/-!
# Exact uniform mean error for fourteen binary positions

Writing u(d) for the number of radii 0, 1, 2, 3 covering a point at
distance d packages the first four sphere bounds in one sum. Two
forecasts at distance at most six lose at least twenty hits in the
last of those four bounds. If no such pair exists, the mean distance
between forecasts forces their parity extensions to be equidistant.
-/
namespace Cube.Optimal
open Cube.Simplex

def totalError (f : W 4 → W 14) := sum 14 (fun x => (nearest f x : Int))

private def credit (d : Nat) : Int := ((4-d : Nat) : Int)
private def close3 (d : Nat) := ind (d≤3)

private theorem single (a : W 14) :
    sum 14 (fun x => credit (dist x a)) = 592 := by
  have h := sum_inter credit (fun _ => 1) a a
  simp only [Int.mul_one, dist_self] at h
  rw [h]
  decide +kernel

private theorem allCredits (f : W 4 → W 14) :
    sum 14 (fun x => sum 4 (fun i => credit (dist x (f i)))) = 9472 := by
  rw [sum_comm]
  simp only [single, sum_const]
  decide

private theorem overlapCheck : ∀ d : Fin 7, 20 ≤ inter close3 close3 14 d.val := by
  decide +kernel

private theorem twoTerms (v : W 4 → Int) (hn : ∀ i, 0 ≤ v i) (i j : W 4) (ne : i ≠ j) :
    v i + v j ≤ sum 4 v := by
  have lo (k : W 4) : 0 ≤ v k - ind (k=i)*v i := by
    by_cases h : k=i <;> simp [ind,h,hn]
  have a := term_le_sum lo j
  rw [sum_sub, sum_mul, sum_delta, show ind (j=i) = 0 by simp [ind,Ne.symm ne]] at a
  omega

private theorem creditBound (f : W 4 → W 14) (i j : W 4) (ne : i ≠ j) (x : W 14) :
    4 + ind (5 ≤ nearest f x) + close3 (dist x (f i)) * close3 (dist x (f j)) ≤
      (nearest f x : Int) + sum 4 (fun k => credit (dist x (f k))) := by
  let v (k : W 4) := credit (dist x (f k))
  have vn (k : W 4) : 0 ≤ v k := Int.natCast_nonneg _
  obtain ⟨k,hk⟩ := nearest_hit f x
  have base : 4 + ind (5 ≤ nearest f x) ≤ (nearest f x : Int) + v k := by
    unfold v credit ind
    split <;> omega
  have b := term_le_sum vn k
  have extra (r : W 4) (e : k ≠ r) (h : dist x (f r) ≤ 3) : v k + 1 ≤ sum 4 v := by
    have t := twoTerms v vn k r e
    have u : 1 ≤ v r := by unfold v credit; omega
    omega
  change 4 + ind (5 ≤ nearest f x) + close3 (dist x (f i)) * close3 (dist x (f j)) ≤
    (nearest f x : Int) + sum 4 v
  by_cases h : dist x (f i) ≤ 3
  · by_cases u : dist x (f j) ≤ 3
    · rw [show close3 (dist x (f i)) = 1 by simp [close3,ind,h],
          show close3 (dist x (f j)) = 1 by simp [close3,ind,u]]
      by_cases a : k=i
      · have := extra j (by rw [a]; exact ne) u
        omega
      · have := extra i a h
        omega
    · rw [show close3 (dist x (f j)) = 0 by simp [close3,ind,u], Int.mul_zero]
      omega
  · rw [show close3 (dist x (f i)) = 0 by simp [close3,ind,h], Int.zero_mul]
    omega

/-- A close pair costs at least twenty errors beyond the four small-radius
sphere bounds and the number of failures at radius four. -/
theorem mean_close_pair (f : W 4 → W 14) (i j : W 4) (ne : i ≠ j)
    (close : dist (f i) (f j) ≤ 6) : 56084 + holes14 f ≤ totalError f := by
  have h := sum_le (creditBound f i j ne)
  have lo := overlapCheck ⟨dist (f i) (f j), Nat.lt_succ_of_le close⟩
  rw [sum_add, sum_add, sum_const, nearest_holes, sum_inter, sum_add, allCredits] at h
  unfold totalError
  simp only at lo
  omega

/-- The mean off-diagonal distance of sixteen words in fifteen positions
is at most eight, so a lower bound of eight forces every pair to attain it. -/
theorem equidistant_of_gap (f : W 4 → W 14)
    (sep : ∀ i j, i ≠ j → 7 ≤ dist (f i) (f j)) :
    Equidistant (parityCode f) := by
  let C := parityCode f
  let v (i j : W 4) : Int := (dist (C i) (C j) : Int) - (8 - 8 * ind (j=i))
  have lo (i j : W 4) : 0 ≤ v i j := by
    by_cases h : j=i
    · subst j
      simp [v, ind]
    have d := sep i j (Ne.symm h)
    have a : dist (f i) (f j) ≤ dist (C i) (C j) := by
      unfold C parityCode appendParity
      rw [dist]
      omega
    have p := dist_parity (C i) (C j)
    have pi : wt (C i) % 2 = 0 := parityCode_even f i
    have pj : wt (C j) % 2 = 0 := parityCode_even f j
    simp only [v, ind, if_neg h]
    omega
  have bound : sum 4 (fun i => sum 4 (v i)) ≤ 0 := by
    have h := distance_bound C
    simp only [v, sum_sub, sum_const, mul_sum, sum_delta]
    omega
  intro i j h
  have a := term_le_sum (lo i) j
  have b := term_le_sum (fun s => sum_nonneg (lo s)) i
  have z := Int.le_trans a (Int.le_trans b bound)
  have p := lo i j
  simp only [v, ind, if_neg (Ne.symm h)] at z p
  change dist (C i) (C j) = 8
  omega

theorem mean_equidistant (f : W 4 → W 14) (eq : Equidistant (parityCode f)) :
    totalError f = 56768 := by
  have check : ∀ d : Fin 7, (d.val : Int) =
      ind (d.val=1) + 2*ind (d.val=2) + 3*ind (d.val=3) +
      4*ind (d.val=4) + 5*ind (d.val=5) + 6*ind (d.val=6) := by decide +kernel
  have h := sum_congr (fun x => check ⟨nearest f x, Nat.lt_succ_of_le (nearest_le_six f eq x)⟩)
  simp only [sum_add, mul_sum] at h
  change totalError f = histogram f 1 + 2*histogram f 2 + 3*histogram f 3 +
      4*histogram f 4 + 5*histogram f 5 + 6*histogram f 6 at h
  simp only [hist_eq f eq] at h
  exact h

theorem mean_gap (lower : ∀ f : W 4 → W 14, 688 ≤ holes14 f) (f : W 4 → W 14) :
    Equidistant (parityCode f) ∨ 56772 ≤ totalError f := by
  let p (i j : W 4) := i≠j ∧ dist (f i) (f j) ≤ 6
  have dec (i : W 4) : (∃ j, p i j) ∨ ¬ ∃ j, p i j := by
    rcases cube_search (p i) (fun _ => by unfold p; exact Decidable.em _) with h|h
    · exact Or.inl h
    · exact Or.inr (fun ⟨j,e⟩ => h j e)
  rcases cube_search _ dec with ⟨i,j,ne,h⟩|none
  · right
    have := mean_close_pair f i j ne h
    have := lower f
    omega
  · left
    apply equidistant_of_gap
    intro i j ne
    have h : ¬ dist (f i) (f j) ≤ 6 := fun e => none i ⟨j, ne, e⟩
    omega

theorem mean_optimal (lower : ∀ f : W 4 → W 14, 688 ≤ holes14 f) (f : W 4 → W 14) :
    56768 ≤ totalError f ∧
    (totalError f = 56768 ↔ Equidistant (parityCode f)) := by
  rcases mean_gap lower f with eq | gap
  · exact ⟨Int.le_of_eq (mean_equidistant f eq).symm,
      fun _ => eq, mean_equidistant f⟩
  · refine ⟨by omega, fun h => ?_, mean_equidistant f⟩
    exfalso
    omega

theorem mean_explicit : totalError forecast = 56768 :=
  mean_equidistant forecast equidistant

#print axioms mean_close_pair
#print axioms equidistant_of_gap
#print axioms mean_gap
#print axioms mean_optimal
#print axioms mean_explicit

end Cube.Optimal
