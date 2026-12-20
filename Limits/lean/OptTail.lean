import InterTriple
import Inter
import ExtendSimplex
import Exception
set_option autoImplicit false

/-!
# Which words require six errors?

Let dᵢ be the distances to the sixteen extended forecasts. Two identities
hold at every point in the 15-cube. The sums of dᵢ−7 and (dᵢ−7)² are
respectively 8 and 64. The pair recurrence verifies both identities by
summing squared deviations over the cube. For an odd word with every dᵢ
at least seven, some dᵢ must reach fifteen.
-/
namespace Cube.Optimal
open Cube.Simplex

private theorem square (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have n : 0 ≤ -a := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg n n

private theorem cancel (a : Int) (h : a*a ≤ 0) : a = 0 := by
  by_cases ha : 0 ≤ a
  · by_cases hz : a = 0
    · exact hz
    have p := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) ha
    omega
  · have p := Int.mul_le_mul_of_nonneg_right (show 1 ≤ -a by omega) (show 0 ≤ -a by omega)
    rw [Int.neg_mul_neg] at p
    omega

private theorem fixedSum (C : Code) (eq : Equidistant C) (u : Nat → Int)
    (hu : inter u u 15 0 + 15 * inter u u 15 8 = 0) (y : W 15) :
    sum 4 (fun i => u (dist y (C i))) = 0 := by
  let v (x : W 15) := sum 4 (fun i => u (dist x (C i)))
  have entry (i j : W 4) :
      inter u u 15 (dist (C i) (C j)) =
        inter u u 15 8 + ind (j=i) * (inter u u 15 0 - inter u u 15 8) := by
    by_cases e : j=i
    · subst j
      simp only [dist_self, ind, ↓reduceIte, Int.one_mul]
      omega
    · simp [eq i j (Ne.symm e), ind, e]
  have row (i : W 4) : sum 4 (fun j => inter u u 15 (dist (C i) (C j))) = 0 := by
    simp only [entry, sum_add, sum_const, sum_mul, sum_delta]
    omega
  have sq : sum 15 (fun x => v x * v x) = 0 := by
    unfold v
    simp only [← sum_mul]
    rw [sum_comm]
    have single (i : W 4) :
        sum 15 (fun x => u (dist x (C i)) * sum 4 (fun j => u (dist x (C j)))) = 0 := by
      simp only [← mul_sum]
      rw [sum_comm]
      exact (sum_congr (fun j => sum_inter u u (C i) (C j))).trans (row i)
    rw [sum_congr single, sum_const, Int.mul_zero]
  apply cancel
  have h := term_le_sum (f := fun x => v x * v x) (fun x => square (v x)) y
  rw [sq] at h
  exact h

theorem distances_first (C : Code) (eq : Equidistant C) (y : W 15) :
    sum 4 (fun i => ((dist y (C i) : Int) - 7)) = 8 := by
  have h := fixedSum C eq (fun d => 2*((d:Int)-7)-1) (by decide +kernel) y
  rw [sum_sub, mul_sum, sum_const] at h
  omega

theorem distances_second (C : Code) (eq : Equidistant C) (y : W 15) :
    sum 4 (fun i => ((dist y (C i) : Int) - 7) * ((dist y (C i) : Int) - 7)) = 64 := by
  have h := fixedSum C eq (fun d => ((d:Int)-7)*((d:Int)-7)-4) (by decide +kernel) y
  rw [sum_sub, sum_const] at h
  omega

private theorem reaches15 (C : Code) (eq : Equidistant C) (y : W 15)
    (lo : ∀ i, 7 ≤ dist y (C i)) : ∃ i, dist y (C i) = 15 := by
  rcases cube_search (fun i => dist y (C i) = 15) (fun _ => Decidable.em _) with found|none
  · exact found
  · exfalso
    have entry (i : W 4) : ((dist y (C i) : Int) - 7) * ((dist y (C i) : Int) - 7) ≤
        7 * ((dist y (C i) : Int) - 7) := by
      have := lo i
      have := dist_le y (C i)
      have := none i
      exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h := sum_le entry
    rw [distances_second C eq y, mul_sum, distances_first C eq y] at h
    omega

private def least : (n : Nat) → (W n → Nat) → Nat
  | 0, f => f .nil
  | n+1, f => min (least n (fun w => f (.cons false w))) (least n (fun w => f (.cons true w)))

private theorem least_le {n : Nat} (f : W n → Nat) (i : W n) : least n f ≤ f i := by
  induction i with
  | nil => exact Nat.le_refl _
  | cons a i ih =>
    rw [least]
    cases a
    · exact Nat.le_trans (Nat.min_le_left _ _) (ih (fun w => f (.cons false w)))
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih (fun w => f (.cons true w)))

private theorem least_hit {n : Nat} (f : W n → Nat) : ∃ i, least n f = f i := by
  induction n with
  | zero => exact ⟨.nil, rfl⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := ih (fun w => f (.cons false w))
    obtain ⟨j,hj⟩ := ih (fun w => f (.cons true w))
    rw [least,hi,hj]
    by_cases h : f (.cons false i) ≤ f (.cons true j)
    · exact ⟨.cons false i, Nat.min_eq_left h⟩
    · exact ⟨.cons true j, Nat.min_eq_right (by omega)⟩

def nearest (f : W 4 → W 14) (x : W 14) := least 4 (fun i => dist x (f i))

theorem nearest_le (f : W 4 → W 14) (x : W 14) (i : W 4) : nearest f x ≤ dist x (f i) :=
  least_le _ i

theorem nearest_hit (f : W 4 → W 14) (x : W 14) : ∃ i, nearest f x = dist x (f i) :=
  least_hit _

theorem gap (f : W 4 → W 14) (eq : Equidistant (parityCode f)) (i j : W 4) (h : i ≠ j) :
    7 ≤ dist (f i) (f j) ∧ dist (f i) (f j) ≤ 8 := by
  have d := eq i j h
  unfold parityCode appendParity at d
  rw [dist] at d
  split at d <;> constructor <;> omega

theorem nearest_le_six (f : W 4 → W 14) (eq : Equidistant (parityCode f)) (x : W 14) :
    nearest f x ≤ 6 := by
  by_cases h : nearest f x ≤ 6
  · exact h
  let y := appendParity x
  have entry (i : W 4) : 1 ≤ (dist y (parityCode f i) : Int) - 7 := by
    have hp := dist_parity y (parityCode f i)
    have hy : wt y % 2 = 0 := appendParity_even x
    have hi := parityCode_even f i
    have b : dist x (f i) ≤ dist y (parityCode f i) := by
      unfold y parityCode appendParity
      rw [dist]
      omega
    have := nearest_le f x i
    omega
  have s := sum_le entry
  rw [sum_const, distances_first _ eq] at s
  omega

private def oddExtension (x : W 14) : W 15 := .cons (decide (wt x % 2 = 0)) x

private theorem odd_weight (x : W 14) : wt (oddExtension x) % 2 = 1 := by
  unfold oddExtension
  rw [wt]
  by_cases p : wt x % 2 = 0
  · rw [decide_eq_true p]; simp [Bool.toNat]; omega
  · rw [decide_eq_false p]; simp [Bool.toNat]; omega

theorem six_iff (f : W 4 → W 14) (eq : Equidistant (parityCode f)) (x : W 14) :
    nearest f x = 6 ↔ ∃ i, dist x (f i) = 14 := by
  constructor
  · intro hx
    let y := oddExtension x
    have lo (i : W 4) : 7 ≤ dist y (parityCode f i) := by
      have hp := dist_parity y (parityCode f i)
      have hy : wt y % 2 = 1 := odd_weight x
      have hi := parityCode_even f i
      have b : dist x (f i) ≤ dist y (parityCode f i) := by
        unfold y oddExtension parityCode appendParity
        rw [dist]
        omega
      have := nearest_le f x i
      omega
    obtain ⟨i,d⟩ := reaches15 _ eq y lo
    refine ⟨i, ?_⟩
    have := dist_le x (f i)
    unfold y oddExtension parityCode appendParity at d
    rw [dist] at d
    split at d <;> omega
  · rintro ⟨i,d⟩
    obtain ⟨j,hj⟩ := nearest_hit f x
    have u := nearest_le_six f eq x
    by_cases e : i=j
    · subst j; omega
    have g := (gap f eq i j e).2
    have t := (tripleBounds x (f i) (f j)).1
    omega

#print axioms distances_first
#print axioms distances_second
#print axioms nearest_le_six
#print axioms six_iff
end Cube.Optimal
