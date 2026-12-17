import Cube
set_option autoImplicit false
namespace Cube

/- Four-bit construction for fourteen sites.
   Transmit the first three bits literally. The fourth is the majority
   of the eleven remaining bits. Its decoder repeats that majority. -/

def repeatBit (b : Bool) : (n : Nat) → W n
  | 0 => .nil
  | n+1 => .cons b (repeatBit b n)

private theorem weightBound {n : Nat} (x : W n) : wt x ≤ n := by
  induction x with
  | nil => simp [wt]
  | cons c t ih => cases c <;> simp [wt,Bool.toNat] <;> omega

theorem repeatBit_dist {n : Nat} (x : W n) (b : Bool) :
    dist x (repeatBit b n) = if b then n - wt x else wt x := by
  induction x with
  | nil => cases b <;> simp [repeatBit,dist,wt]
  | cons a y ih =>
    have h := weightBound y
    cases a <;> cases b <;> simp [repeatBit,dist,wt,Bool.toNat] at * <;> omega

def forecast14 : W 4 → W 14
  | .cons a (.cons b (.cons c (.cons d .nil))) =>
      .cons a (.cons b (.cons c (repeatBit d 11)))

def encode14 : W 14 → W 4
  | .cons a (.cons b (.cons c x)) =>
      .cons a (.cons b (.cons c (.cons (decide (6 ≤ wt x)) .nil)))

theorem encode14_bound (x : W 14) : dist x (forecast14 (encode14 x)) ≤ 5 := by
  cases x with
  | cons a y =>
    cases y with
    | cons b z =>
      cases z with
      | cons c r =>
        simp only [encode14, forecast14, dist, if_true, Nat.zero_add, repeatBit_dist]
        split <;> simp_all only [decide_eq_true_eq] <;> omega

theorem extendUpper : ∃ f : W 4 → W 14, ∀ x, ∃ i, dist x (f i) ≤ 5 :=
  ⟨forecast14, fun x => ⟨encode14 x, encode14_bound x⟩⟩

#print axioms Cube.extendUpper
end Cube

