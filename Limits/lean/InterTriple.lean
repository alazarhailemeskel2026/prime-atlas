import Dist
set_option autoImplicit false
namespace Cube

/-!
# Three distances in a binary cube

In each coordinate the three centers either agree, or exactly one differs
from the majority. The two terms in each update correspond to choosing the
majority bit and the minority bit. Pairwise commutation lets us group all
coordinates of a given type and evaluate a sum from the three side lengths.
-/

private def sumA (f : Nat → Nat → Nat → Int) : Nat → Nat → Nat → Nat → Int
  | 0, i, j, k => f i j k
  | a+1, i, j, k => sumA f a (i+1) j k + sumA f a i (j+1) (k+1)

private def sumB (f : Nat → Nat → Nat → Int) (a : Nat) : Nat → Nat → Nat → Nat → Int
  | 0, i, j, k => sumA f a i j k
  | b+1, i, j, k => sumB f a b i (j+1) k + sumB f a b (i+1) j (k+1)

private def sumC (f : Nat → Nat → Nat → Int) (a b : Nat) : Nat → Nat → Nat → Nat → Int
  | 0, i, j, k => sumB f a b i j k
  | c+1, i, j, k => sumC f a b c i j (k+1) + sumC f a b c (i+1) (j+1) k

private def sumD (f : Nat → Nat → Nat → Int) (a b c : Nat) : Nat → Nat → Nat → Nat → Int
  | 0, i, j, k => sumC f a b c i j k
  | d+1, i, j, k => sumD f a b c d i j k + sumD f a b c d (i+1) (j+1) (k+1)

private theorem swapSums (a b c d : Int) : a + b + (c + d) = a + c + (b + d) := by omega

private theorem addAB (f : Nat → Nat → Nat → Int) (a b i j k : Nat) :
    sumB f (a+1) b i j k = sumB f a b (i+1) j k + sumB f a b i (j+1) (k+1) := by
  induction b generalizing i j k with
  | zero => rfl
  | succ b ih => simp only [sumB, ih]; exact swapSums ..

private theorem addAC (f : Nat → Nat → Nat → Int) (a b c i j k : Nat) :
    sumC f (a+1) b c i j k = sumC f a b c (i+1) j k + sumC f a b c i (j+1) (k+1) := by
  induction c generalizing i j k with
  | zero => exact addAB f a b i j k
  | succ c ih => simp only [sumC, ih]; exact swapSums ..

private theorem addBC (f : Nat → Nat → Nat → Int) (a b c i j k : Nat) :
    sumC f a (b+1) c i j k = sumC f a b c i (j+1) k + sumC f a b c (i+1) j (k+1) := by
  induction c generalizing i j k with
  | zero => rfl
  | succ c ih => simp only [sumC, ih]; exact swapSums ..

private theorem addAD (f : Nat → Nat → Nat → Int) (a b c d i j k : Nat) :
    sumD f (a+1) b c d i j k =
    sumD f a b c d (i+1) j k + sumD f a b c d i (j+1) (k+1) := by
  induction d generalizing i j k with
  | zero => exact addAC f a b c i j k
  | succ d ih => simp only [sumD, ih]; exact swapSums ..

private theorem addBD (f : Nat → Nat → Nat → Int) (a b c d i j k : Nat) :
    sumD f a (b+1) c d i j k =
    sumD f a b c d i (j+1) k + sumD f a b c d (i+1) j (k+1) := by
  induction d generalizing i j k with
  | zero => exact addBC f a b c i j k
  | succ d ih => simp only [sumD, ih]; exact swapSums ..

private theorem addCD (f : Nat → Nat → Nat → Int) (a b c d i j k : Nat) :
    sumD f a b (c+1) d i j k =
    sumD f a b c d i j (k+1) + sumD f a b c d (i+1) (j+1) k := by
  induction d generalizing i j k with
  | zero => rfl
  | succ d ih => simp only [sumD, ih]; exact swapSums ..

private theorem tripleClasses {n : Nat} (f : Nat → Nat → Nat → Int) (a b c : W n) :
    ∃ A B C D : Nat, dist a b = A+B ∧ dist a c = A+C ∧ dist b c = B+C ∧
      n = A+B+C+D ∧ ∀ i j k,
        sum n (fun y => f (i + dist y a) (j + dist y b) (k + dist y c)) =
        sumD f A B C D i j k := by
  induction a with
  | nil =>
    cases b; cases c
    exact ⟨0, 0, 0, 0, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | @cons n x a ih =>
    cases b with
    | cons y b =>
      cases c with
      | cons z c =>
        obtain ⟨A, B, C, D, hab, hac, hbc, hn, hs⟩ := ih b c
        cases x <;> cases y <;> cases z
        case' false.false.false => refine ⟨A, B, C, D+1, ?_, ?_, ?_, ?_, ?_⟩
        case' false.false.true => refine ⟨A, B, C+1, D, ?_, ?_, ?_, ?_, ?_⟩
        case' false.true.false => refine ⟨A, B+1, C, D, ?_, ?_, ?_, ?_, ?_⟩
        case' false.true.true => refine ⟨A+1, B, C, D, ?_, ?_, ?_, ?_, ?_⟩
        case' true.false.false => refine ⟨A+1, B, C, D, ?_, ?_, ?_, ?_, ?_⟩
        case' true.false.true => refine ⟨A, B+1, C, D, ?_, ?_, ?_, ?_, ?_⟩
        case' true.true.false => refine ⟨A, B, C+1, D, ?_, ?_, ?_, ?_, ?_⟩
        case' true.true.true => refine ⟨A, B, C, D+1, ?_, ?_, ?_, ?_, ?_⟩
        all_goals
          try intro i j k
          try simp only [sum, dist, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
            Nat.zero_add, ← Nat.add_assoc, hs, sumD, addAD, addBD, addCD, hab, hac, hbc]
        all_goals first | exact Int.add_comm _ _ | omega

/-- The three triangle inequalities and the binary perimeter bound. -/
theorem tripleBounds {n : Nat} (a b c : W n) :
    dist a b ≤ dist a c + dist b c ∧ dist a c ≤ dist a b + dist b c ∧
    dist b c ≤ dist a b + dist a c ∧ dist a b + dist a c + dist b c ≤ 2*n := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := tripleClasses (fun _ _ _ => 0) a b c
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Sum of a function of three distances, parametrized by length and side lengths. -/
def triple (f : Nat → Nat → Nat → Int) (n e u v : Nat) : Int :=
  let A := (e+u-v)/2
  let B := (e+v-u)/2
  let C := (u+v-e)/2
  sumD f A B C (n-A-B-C) 0 0 0

theorem tripleSum {n : Nat} (f : Nat → Nat → Nat → Int) (a b c : W n) :
    sum n (fun y => f (dist y a) (dist y b) (dist y c)) =
    triple f n (dist a b) (dist a c) (dist b c) := by
  obtain ⟨A, B, C, D, hab, hac, hbc, hn, hs⟩ := tripleClasses f a b c
  have hA : (dist a b + dist a c - dist b c)/2 = A := by omega
  have hB : (dist a b + dist b c - dist a c)/2 = B := by omega
  have hC : (dist a c + dist b c - dist a b)/2 = C := by omega
  have hD : n-A-B-C = D := by omega
  simpa only [triple, hA, hB, hC, hD, Nat.zero_add] using hs 0 0 0

end Cube

