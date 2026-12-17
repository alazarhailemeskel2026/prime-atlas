import Dist
set_option autoImplicit false

/- Each position contributes at most 128 to the sum of distances
   over all 256 ordered pairs of forecasts. -/
namespace Cube
def lead {n : Nat} : W (n+1) → Bool | .cons a _ => a
def tail {n : Nat} : W (n+1) → W n | .cons _ x => x

private theorem sep (f : W 4 → Bool) :
  sum 4 (fun i => sum 4 (fun j => ind (f i ≠ f j))) ≤ 128 := by
  let a (i : W 4) : Int := (f i).toNat
  have eq : ∀ i j, ind (f i ≠ f j) = a i + a j - 2 * (a i * a j) := by
    intro i j
    unfold a
    cases f i <;> cases f j <;> decide
  have S (x : Int) : x*x ≥ 0 := by
    by_cases h : x ≥ 0
    · exact Int.mul_nonneg h h
    · have n : 0 ≤ -x := by omega
      simpa [Int.neg_mul_neg] using Int.mul_nonneg n n
  have step : sum 4 (fun i => sum 4 (fun j => ind (f i ≠ f j))) =
       16 * sum 4 a + 16 * sum 4 a - 2 * (sum 4 a * sum 4 a) := by
    simp only [eq,sum_sub,sum_add,mul_sum,sum_mul,sum_const]
    rfl
  rw [step]
  have t := S (sum 4 a - 8)
  simp only [Int.sub_mul,Int.mul_sub] at t
  omega

private theorem ds {n : Nat} (x y : W (n+1)) :
    (dist x y : Int) = ind (lead x ≠ lead y) + (dist (tail x) (tail y) : Int) := by
  cases x with
  | cons a x =>
    cases y with
    | cons b y =>
      cases a <;> cases b <;> simp [lead,tail,dist,ind]

theorem distance_bound {n : Nat} (f : W 4 → W n) :
    sum 4 (fun i => sum 4 (fun j => (dist (f i) (f j) : Int))) ≤ 128 * (n : Int) := by
  induction n with
  | zero =>
    have z (a b : W 0) : dist a b = 0 := by cases a; cases b; rfl
    simp only [z,sum_const]
    decide
  | succ n ih =>
    have h := sep (fun i => lead (f i))
    have t := ih (fun i => tail (f i))
    simp only [ds, sum_add]
    omega
end Cube
