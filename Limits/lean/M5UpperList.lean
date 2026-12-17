import Cube
set_option autoImplicit false
set_option Elab.async false

/-!
This module independently checks the known upper bound K₂(14,4) ≤ 28.
The construction uses the order-14 circulant D-optimal matrix. The last
fourteen centers are the complements of the first fourteen. No prior
work on the lower bound is needed by this checker.

Each natural number mask has one bit for every possible input. The first
bit of a word selects a half of the corresponding mask. At each recursive
step the allowed distance is decreased exactly on the half with a
mismatch. Union over the given centers uses bitwise OR.
-/
namespace Cube.UpperList

def index : {n : Nat} → W n → Nat
 | 0, .nil => 0
 | k+1, .cons b x => if b then 2^k + index x else index x

theorem bound {n : Nat} (x : W n) : index x < 2^n := by
  induction x with
  | nil => decide
  | @cons k b x ih =>
    rw [index,Nat.pow_succ, Nat.mul_two]
    split <;> omega

private def join (n lo hi : Nat) := (hi <<< (2^n)) ||| (lo % 2^(2^n))

private theorem low (n a b i : Nat) (h : i < 2^n) :
    (join n a b).testBit i = a.testBit i := by
  simp [join, Nat.not_le.mpr h, h]

private theorem high (n a b i : Nat) :
    (join n a b).testBit (2^n + i) = b.testBit i := by
  have h : 2^n + i ≥ 2^n := Nat.le_add_right _ _
  simp [join,h,Nat.not_lt.mpr h]

/-- Bit x is on when the distance to c is strictly less than r. -/
def mask : {n : Nat} → W n → Nat → Nat
 | 0, .nil, r => min 1 r
 | k+1, .cons b c, r =>
   let same := mask c r
   let diff := mask c (r-1)
   if b then join k diff same else join k same diff

theorem mask_ok {n : Nat} (x c : W n) (r : Nat) :
    (mask c r).testBit (index x) = true ↔ dist x c < r := by
  induction x generalizing r with
  | nil =>
    cases c
    cases r with
    | zero => decide
    | succ t => simp [mask,index,dist]
  | @cons k a x ih =>
    cases c with
    | cons b c =>
      rw [mask,index,dist]
      cases a <;> cases b <;>
        simp only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,low _ _ _ _ (bound x),high,ih] <;>
        constructor <;> intro h <;> omega

def balls {n : Nat} (r : Nat) : List (W n) → Nat
 | [] => 0
 | c :: tail => mask c r ||| balls r tail

theorem balls_ok {n : Nat} (x : W n) (r : Nat) (L : List (W n)) :
    (balls r L).testBit (index x) = true ↔ ∃ y ∈ L, dist x y < r := by
  induction L with
  | nil => simp [balls]
  | cons c tail ih =>
    simp only [balls,Nat.testBit_or,Bool.or_eq_true,mask_ok,ih,List.mem_cons]
    constructor
    · rintro (h|⟨y,a,b⟩)
      · exact ⟨c,Or.inl rfl,h⟩
      · exact ⟨y,Or.inr a,b⟩
    · rintro ⟨y,(h|h),d⟩
      · exact Or.inl (h ▸ d)
      · exact Or.inr ⟨y,h,d⟩

private theorem ones (k i : Nat) (h : i < k) : (2^k-1 : Nat).testBit i = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have hk := Nat.two_pow_pos k
    rw [Nat.pow_succ]
    cases i with
    | zero => rw [Nat.testBit_zero]; apply decide_eq_true; omega
    | succ j =>
      rw [Nat.testBit_succ, show (2^k*2 - 1)/2 = 2^k-1 by omega]
      exact ih j (Nat.lt_of_succ_lt_succ h)

theorem certify {n : Nat} (r : Nat) (L : List (W n))
    (eq : balls (r+1) L = 2^(2^n)-1) : ∀ x, ∃ y ∈ L, dist x y ≤ r := by
  intro x
  have h : (balls (r+1) L).testBit (index x) = true := by
    rw [eq]; exact ones _ _ (bound x)
  obtain ⟨y,a,b⟩ := (balls_ok x (r+1) L).mp h
  exact ⟨y,a,Nat.le_of_lt_succ b⟩

/-- Bit zero is the first coordinate. -/
def word : (n : Nat) → Nat → W n
 | 0, _ => .nil
 | k+1, x => .cons (x%2==1) (word k (x/2))

def rows : List Nat := [1409,2818,5636,11272,6288,12576,8896,174,348,569,1138,2149,4171,8215]

def centers : List (W 14) := (rows ++ rows.map (fun x => 16383-x)).map (word 14)

theorem size : centers.length = 28 := by decide +kernel

theorem covered : ∀ x : W 14, ∃ y ∈ centers, dist x y ≤ 4 := by
  apply certify 4 centers
  decide +kernel

theorem upper28 :
    ∃ L : List (W 14), L.length = 28 ∧ ∀ x : W 14, ∃ y ∈ L, dist x y ≤ 4 :=
  ⟨centers,size,covered⟩

#print axioms upper28
end Cube.UpperList
