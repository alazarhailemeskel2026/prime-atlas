import SentinelGridInteger
import GeoLabelScale
import Mathlib.Tactic.FieldSimp

/-!
# Equality of rounded phase bins forces an integer relation

The auxiliary frequency is a numerator divided by H P N. The phase
uses nearest rounding at step H, including the prescribed rule at
ties. Agreement of bins at any two arguments separated by r forces
the tested distance bound, without assumptions on the phase offsets.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelGrid
open GeoLabel

def theta (H P N j : ℕ) : ℝ := j / ((H : ℝ) * P * N)

def bin (H P N j : ℕ) (x : ℝ) : ℤ :=
  ⌊(P : ℝ) * Int.fract (theta H P N j * gridRound H x)⌋

variable {H P N j r : ℕ} {x y : ℝ}

theorem theta_mem (hH : 0 < H) (hP : 0 < P) (hj : j < N) :
    0 ≤ theta H P N j ∧ theta H P N j < 1 / ((H : ℝ) * P) := by
  have hN : 0 < N := Nat.zero_lt_of_lt hj
  unfold theta
  refine ⟨by positivity,?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (j : ℝ)]
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hj) (by positivity)

theorem bin_range (H N j : ℕ) (hP : 0 < P) (x : ℝ) :
    0 ≤ bin H P N j x ∧ bin H P N j x < P := by
  have hp : 0 < (P : ℝ) := by positivity
  rw [bin]
  refine ⟨Int.floor_nonneg.mpr (mul_nonneg hp.le (Int.fract_nonneg _)),?_⟩
  rw [Int.floor_lt,Int.cast_natCast]
  exact (mul_lt_mul_of_pos_left (Int.fract_lt_one _) hp).trans_eq (mul_one _)

private theorem same_bin (a b : ℝ)
    (h : ⌊(P : ℝ) * Int.fract a⌋ = ⌊(P : ℝ) * Int.fract b⌋) :
    |(P : ℝ) * (b - a - ((⌊b⌋ - ⌊a⌋ : ℤ) : ℝ))| ≤ 1 := by
  have ha := Int.floor_le ((P : ℝ) * Int.fract a)
  have ha' := Int.lt_floor_add_one ((P : ℝ) * Int.fract a)
  have hb := Int.floor_le ((P : ℝ) * Int.fract b)
  have hb' := Int.lt_floor_add_one ((P : ℝ) * Int.fract b)
  rw [h] at ha ha'
  rw [Int.cast_sub]
  have he : b - a - ((⌊b⌋ : ℝ) - (⌊a⌋ : ℝ)) = Int.fract b - Int.fract a := by
    rw [Int.fract,Int.fract]
    ring
  rw [he,mul_sub]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem round_term (hH : 0 < H) (hP : 0 < P) (hj : j < N) (x y : ℝ) :
    |((P : ℝ) * theta H P N j) *
      ((y - gridRound H y) - (x - gridRound H x))| ≤ 1 := by
  obtain ⟨ht,hu⟩ := theta_mem hH hP hj
  have h : 0 < (H : ℝ) := by positivity
  have hu' := (lt_div_iff₀ (show 0 < (H : ℝ) * P by positivity)).mp hu
  have hm : |(y - gridRound H y) - (x - gridRound H x)| ≤ H :=
    (abs_sub _ _).trans (by linarith [gridRound_error h x,gridRound_error h y])
  rw [abs_mul,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) ht)]
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans (by linarith)

theorem near_of_bin (hH : 0 < H) (hP : 0 < P) (hj : j < N)
    (hd : y - x = r) (he : bin H P N j x = bin H P N j y) :
    Near H P N r j := by
  let θ := theta H P N j
  let a := θ * gridRound H x
  let b := θ * gridRound H y
  let z := ⌊b⌋ - ⌊a⌋
  have hb : |(P : ℝ) * (b - a - z)| ≤ 1 := same_bin a b he
  have ht : |((P : ℝ) * θ) *
      ((y - gridRound H y) - (x - gridRound H x))| ≤ 1 := round_term hH hP hj x y
  have htotal : |(P : ℝ) * (r * θ - z)| ≤ 2 := by
    rw [← hd,show (P : ℝ) * ((y - x) * θ - z) =
      P * (b - a - z) + (P * θ) * ((y - gridRound H y) - (x - gridRound H x)) by
        unfold b a
        ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hN : 0 < N := Nat.zero_lt_of_lt hj
  have hmul : (r : ℝ) * j - z * ((H : ℝ) * P * N) =
      (P * (r * θ - z)) * (H * (N : ℝ)) := by
    unfold θ theta
    field_simp
  have hdist : |(r : ℝ) * j - z * ((H : ℝ) * P * N)| ≤ 2 * (H * (N : ℝ)) := by
    rw [hmul,abs_mul,abs_of_nonneg (show 0 ≤ (H : ℝ)*N by positivity)]
    exact mul_le_mul_of_nonneg_right htotal (by positivity)
  obtain ⟨hlo,hhi⟩ := abs_le.mp hdist
  by_cases hz : 0 ≤ z
  · have hz' : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
    refine ⟨z.toNat,?_,?_⟩
    · have hu : (r : ℝ)*j ≤ z.toNat*((H : ℝ)*P*N) + 2*(H*(N:ℝ)) := by
        rw [hz']
        linarith
      exact_mod_cast hu
    · have hu : (z.toNat : ℝ)*((H : ℝ)*P*N) ≤ r*(j:ℝ) + 2*(H*(N:ℝ)) := by
        rw [hz']
        linarith
      exact_mod_cast hu
  · have hu : (z : ℝ) ≤ 0 := Int.cast_nonpos.mpr (le_of_not_ge hz)
    have hv := mul_nonpos_of_nonpos_of_nonneg hu (show 0 ≤ (H : ℝ) * P * N by positivity)
    have hw : (r : ℝ) * j ≤ 2 * (H * (N : ℝ)) := by linarith
    exact ⟨0,by simpa using (show r*j ≤ 2*(H*N) by exact_mod_cast hw),by simp⟩

#print axioms theta_mem
#print axioms bin_range
#print axioms near_of_bin

end SentinelGrid
