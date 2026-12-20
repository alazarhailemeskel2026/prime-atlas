import Cube
set_option autoImplicit false
namespace Cube

/-!
# Two distances in a binary cube

For coordinates where the two fixed words differ, the running distances to
those words change by (0, 1) or (1, 0). For coordinates where they coincide,
the changes are (0, 0) or (1, 1). The two update rules commute. We can
therefore sum the whole cube using just the number of coordinates of each
kind. This proof and the small tables below use kernel arithmetic only.
-/

private def unlike (f g : Nat → Int) : Nat → Nat → Nat → Int
  | 0, i, j => f i * g j
  | d+1, i, j => unlike f g d i (j+1) + unlike f g d (i+1) j

private def alike (f g : Nat → Int) (d : Nat) : Nat → Nat → Nat → Int
  | 0, i, j => unlike f g d i j
  | e+1, i, j => alike f g d e i j + alike f g d e (i+1) (j+1)

private theorem addUnlike (f g : Nat → Int) (d e i j : Nat) :
    alike f g (d+1) e i j = alike f g d e i (j+1) + alike f g d e (i+1) j := by
  induction e generalizing i j with
  | zero => rfl
  | succ e ih =>
    simp only [alike, ih]
    omega

private theorem distBound {n : Nat} (a b : W n) : dist a b ≤ n := by
  induction a with
  | nil => cases b; exact Nat.le_refl _
  | cons x a ih =>
    cases b with
    | cons y b =>
      have := ih b
      rw [dist]
      split <;> omega

private theorem shifted {n : Nat} (f g : Nat → Int) (a b : W n) (i j : Nat) :
    sum n (fun y => f (i + dist y a) * g (j + dist y b)) =
      alike f g (dist a b) (n - dist a b) i j := by
  induction a generalizing i j with
  | nil => cases b; rfl
  | @cons n x a ih =>
    cases b with
    | cons z b =>
      have bound := distBound a b
      have add : n + 1 - dist a b = n - dist a b + 1 := by omega
      have dif : n + 1 - (1 + dist a b) = n - dist a b := by omega
      cases x <;> cases z <;>
        simp only [sum, dist, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
          Nat.zero_add, ← Nat.add_assoc, ih b, add, dif]
      · rw [alike]
      · rw [Nat.add_comm 1 _, addUnlike]
      · rw [Nat.add_comm 1 _, addUnlike, Int.add_comm]
      · rw [alike, Int.add_comm]

/-- Sum of products of functions of distances to two fixed words,
expressed using only the length and the separation of the words. -/
def inter (f g : Nat → Int) (n d : Nat) : Int := alike f g d (n-d) 0 0

theorem sum_inter {n : Nat} (f g : Nat → Int) (a b : W n) :
    sum n (fun y => f (dist y a) * g (dist y b)) = inter f g n (dist a b) := by
  simpa only [inter, Nat.zero_add] using shifted f g a b 0 0


def tInnerBand : Nat → Int
  | 2 => 286
  | 4 => 231
  | 6 => 141
  | 8 => 56
  | _ => 0

private theorem checkInnerBand : ∀ d : Fin 16,
    inter inner band 15 d.val = tInnerBand d.val := by decide +kernel

theorem sInnerBand (a b : W 15) :
    sum 15 (fun y => inner (dist y a) * band (dist y b)) = tInnerBand (dist a b) := by
  rw [sum_inter]
  exact checkInnerBand ⟨dist a b, Nat.lt_succ_of_le (distBound a b)⟩

def tBandBand : Nat → Int
  | 0 => 3003
  | 2 => 1430
  | 4 => 990
  | 6 => 720
  | 8 => 490
  | 10 => 252
  | _ => 0

private theorem checkBandBand : ∀ d : Fin 16,
    inter band band 15 d.val = tBandBand d.val := by decide +kernel

theorem sBandBand (a b : W 15) :
    sum 15 (fun y => band (dist y a) * band (dist y b)) = tBandBand (dist a b) := by
  rw [sum_inter]
  exact checkBandBand ⟨dist a b, Nat.lt_succ_of_le (distBound a b)⟩

def tInnerInner : Nat → Int
  | 0 => 470
  | 2 => 184
  | 4 => 74
  | 6 => 20
  | _ => 0

private theorem checkInnerInner : ∀ d : Fin 16,
    inter inner inner 15 d.val = tInnerInner d.val := by decide +kernel

theorem sInnerInner (a b : W 15) :
    sum 15 (fun y => inner (dist y a) * inner (dist y b)) = tInnerInner (dist a b) := by
  rw [sum_inter]
  exact checkInnerInner ⟨dist a b, Nat.lt_succ_of_le (distBound a b)⟩

def tBigBall : Nat → Int
  | 5 => 210
  | 6 => 84
  | 7 => 420
  | 8 => 175
  | 9 => 595
  | 10 => 235
  | 11 => 715
  | 12 => 220
  | 13 => 715
  | _ => 0

private theorem checkBigBall : ∀ d : Fin 16,
    inter big ball 15 d.val = tBigBall d.val := by decide +kernel

theorem sBigBall (a b : W 15) :
    sum 15 (fun y => big (dist y a) * ball (dist y b)) = tBigBall (dist a b) := by
  rw [sum_inter]
  exact checkBigBall ⟨dist a b, Nat.lt_succ_of_le (distBound a b)⟩

def tNearBall : Nat → Int
  | 0 => 15
  | 1 => 15
  | 2 => 15
  | 3 => 15
  | 4 => 4
  | 5 => 5
  | _ => 0

private theorem checkNearBall : ∀ d : Fin 16,
    inter near ball 15 d.val = tNearBall d.val := by decide +kernel

theorem sNearBall (a b : W 15) :
    sum 15 (fun y => near (dist y a) * ball (dist y b)) = tNearBall (dist a b) := by
  rw [sum_inter]
  exact checkNearBall ⟨dist a b, Nat.lt_succ_of_le (distBound a b)⟩

private theorem selfDistZero {n : Nat} (a : W n) : dist a a = 0 := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [dist, ih]

private theorem singleCount {n : Nat} (f : Nat → Int) (a : W n) :
    sum n (fun y => f (dist y a)) = inter f (fun _ => 1) n 0 := by
  simpa only [Int.mul_one, selfDistZero] using sum_inter f (fun _ => 1) a a

theorem sInner (a : W 15) :
    sum 15 (fun y => inner (dist y a)) = 470 := by
  rw [singleCount]
  decide +kernel

theorem sBand (a : W 15) :
    sum 15 (fun y => band (dist y a)) = 3003 := by
  rw [singleCount]
  decide +kernel

theorem sBig (a : W 15) :
    sum 15 (fun y => big (dist y a)) = 5005 := by
  rw [singleCount]
  decide +kernel

theorem sNear (a : W 15) :
    sum 15 (fun y => near (dist y a)) = 15 := by
  rw [singleCount]
  decide +kernel

theorem sBall (a : W 15) :
    sum 15 (fun y => ball (dist y a)) = 1941 := by
  rw [singleCount]
  decide +kernel

end Cube
