import S128Main
import ExtendRandom
set_option autoImplicit false
namespace Cube.S17.Adv
open Cube.SharedCoins (best best_max shift shift_dist shift_sum)

def miss (L : List (W 14)) (x : W 14) : Int :=
  ind (∀ y ∈ L, 5 ≤ dist x y)

/-- For every randomized list there is some input whose miss
    probability is at least 1/128. A finite rational law is represented
    by nonnegative integer weights with positive total mass. -/
theorem weightedMiss {n : Nat} (w : W n → Int) (table : W n → List (W 14))
    (hw : ∀ s, 0 ≤ w s) (length : ∀ s, (table s).length ≤ 17) :
    ∃ x : W 14, sum n w ≤ 128 * sum n (fun s => w s * miss (table s) x) := by
  let loss (x : W 14) := sum n (fun s => w s * miss (table s) x)
  have avg : 128 * sum n w ≤ sum 14 loss := by
    unfold loss
    rw [sum_comm, Int.mul_comm, ← sum_mul]
    apply sum_le
    intro s
    rw [mul_sum]
    exact Int.mul_le_mul_of_nonneg_left (uncovered14 (table s) (length s)) (hw s)
  let x := best 14 loss
  have worst : sum 14 loss ≤ sum 14 (fun _ => loss x) := sum_le (fun y => best_max loss y)
  rw [sum_const] at worst
  refine ⟨x, ?_⟩
  change sum n w ≤ 128 * loss x
  omega

/-- Under uniform XOR translation of the full list, each input is missed
    for exactly as many translations as there are uncovered words. -/
theorem equalized (L : List (W 14)) (x : W 14) :
    sum 14 (fun s => miss (L.map (shift s)) x) = listHoles L := by
  have e (s : W 14) : miss (L.map (shift s)) x = miss L (shift x s) := by
    simp [miss,ind,shift_dist]
  rw [sum_congr e]
  exact shift_sum x (miss L)

end Cube.S17.Adv
#print axioms Cube.S17.Adv.weightedMiss
#print axioms Cube.S17.Adv.equalized
