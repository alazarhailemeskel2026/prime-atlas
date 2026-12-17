import S17Defs
import S128Extra
set_option autoImplicit false

/-!
# A bound on the global sum of distance scores from one center

Fix a center and count the entries disagreeing with it in each column.
A column with t disagreements contributes 2t(17−t) to the sum of all
ordered distances. The line passing through the values at r and r+1
bounds this expression from above at every integer t. Truncation raises
the score for an incident edge at both of its endpoints.
-/
namespace Cube.S17.Adv

private theorem columnLine (t r : Int) :
    17*t + 17*t - 2*(t*t) ≤ 4*((8-r)*t) + 2*(r*(r+1)) := by
  have h : 0 ≤ (t-r)*(t-r-1) := by
    by_cases p : t ≤ r
    · have a : 0 ≤ -(t-r) := by omega
      have b : 0 ≤ -(t-r-1) := by omega
      simpa only [Int.neg_mul_neg] using Int.mul_nonneg a b
    · exact Int.mul_nonneg (by omega) (by omega)
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_one, Int.mul_comm t r] at h ⊢
  omega

private theorem oneColumn (f : Ix → Bool) (i : Ix) (r : Int) :
    s17 (fun j => s17 (fun k => ind (f j ≠ f k))) ≤
      4 * ((8-r) * s17 (fun j => ind (f i ≠ f j))) + 2 * (r*(r+1)) := by
  let a (j : Ix) := ind (f i ≠ f j)
  have eq (j k : Ix) : ind (f j ≠ f k) = a j + a k - 2 * (a j * a k) := by
    unfold a
    cases f i <;> cases f j <;> cases f k <;> decide
  conv =>
    lhs
    simp only [eq, s17_sub, s17_add, mul_s17, s17_mul, s17_const]
  exact columnLine (s17 a) r

private def firstBit {n : Nat} : W (n+1) → Bool | .cons b _ => b
private def afterBit {n : Nat} : W (n+1) → W n | .cons _ x => x

private theorem splitDist {n : Nat} (x y : W (n+1)) :
    (dist x y : Int) = ind (firstBit x ≠ firstBit y) +
      (dist (afterBit x) (afterBit y) : Int) := by
  cases x with
  | cons a x =>
    cases y with
    | cons b y =>
      cases a <;> cases b <;> simp [firstBit, afterBit, dist, ind]

private theorem allColumns {n : Nat} (f : Ix → W n) (i : Ix) (r : Int) :
    s17 (fun j => s17 (fun k => (dist (f j) (f k) : Int))) ≤
      4 * ((8-r) * s17 (fun j => (dist (f i) (f j) : Int))) +
        2 * ((n : Int) * (r*(r+1))) := by
  induction n with
  | zero =>
    have z (a b : W 0) : dist a b = 0 := by cases a; cases b; rfl
    simp [z, s17_const]
  | succ n ih =>
    have h := oneColumn (fun j => firstBit (f j)) i r
    have t := ih (fun j => afterBit (f j))
    simp only [splitDist, s17_add]
    rw [Int.mul_add (8-r), Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul]
    omega

private def lost (d : Nat) : Int := ind (d = 12) + 2 * ind (d = 14)

private theorem distanceCheck : ∀ d : Fin 16, d.val % 2 = 0 →
    (d.val : Int) = 8 - 8 * ind (d.val = 0) - 2 * q (kind d.val) + 2 * lost d.val := by
  decide +kernel

private theorem rowDistance (C : Code) (he : EvenCode C) (hd : Distinct C) (i : Ix) :
    s17 (fun j => (dist (C i) (C j) : Int)) = 128 - 2 * delta C i + 2 * extra C i := by
  have eq (j : Ix) : (dist (C i) (C j) : Int) =
      8 - 8 * ind (j=i) - 2 * q (edge C i j) + 2 * lost (dist (C i) (C j)) := by
    have p : dist (C i) (C j) % 2 = 0 := by
      rw [dist_parity]
      have hi := he i
      have hj := he j
      omega
    have z : dist (C i) (C j) = 0 ↔ j = i := by
      rw [dist_zero]
      exact ⟨fun h => (hd i j h).symm, fun h => congrArg C h.symm⟩
    rw [show ind (j=i) = ind (dist (C i) (C j) = 0) by simp [ind, z]]
    exact distanceCheck ⟨_, Nat.lt_succ_of_le (dist_le _ _)⟩ p
  rw [s17_congr eq, s17_add, s17_sub, s17_sub, s17_const, mul_s17, s17_delta,
    mul_s17, mul_s17]
  rfl

private theorem twiceExtra (C : Code) (i : Ix) : 2 * extra C i ≤ s17 (extra C) := by
  have incident (j : Ix) :
      lost (dist (C i) (C j)) + ind (j=i) * extra C i ≤ extra C j := by
    by_cases e : j = i
    · subst j
      simp [lost, ind]
    · rw [show ind (j=i) = 0 by simp [ind,e], Int.zero_mul, Int.add_zero, dist_symm]
      exact term_le_s17 (f := fun k => lost (dist (C j) (C k)))
        (fun _ => Int.add_nonneg ind_nonneg (Int.mul_nonneg (by decide) ind_nonneg)) i
  have h := s17_le incident
  rw [s17_add, s17_mul, s17_delta, Int.one_mul] at h
  rw [Int.two_mul]
  exact h

theorem tangent (C : Code) (he : EvenCode C) (hd : Distinct C) (i : Ix) (r : Int) :
    1088 - 2 * (8-r) * (128 - 2 * delta C i + 2 * extra C i) -
      15 * r * (r+1) + 2 * extra C i ≤ s17 (delta C) := by
  have bound := allColumns C i r
  simp only [rowDistance C he hd, s17_add, s17_sub, s17_const, mul_s17] at bound
  have count := twiceExtra C i
  rw [Int.mul_assoc 2, Int.mul_assoc 15]
  omega

end Cube.S17.Adv
#print axioms Cube.S17.Adv.tangent
