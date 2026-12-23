import SparsePenaltyWidth
import SparsePenaltySize

/-!
# The cost of high active-set widths

If a retained model exceeds the base dyadic threshold, charge it to
the last integer j for which D^40000 > 2^j. The model has size at most
n 2^(j+1). The charge is supported on the width failure at j. Its total
expectation after division by n is bounded by four using a finite
geometric sum. This suffices for a linear bound.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedLevel
open PilotTransfer (Candidate Profile Signs siteMean siteProb siteMean_sum siteMean_const_mul)
open scoped Classical

variable {p : Profile} {A : Finset ℤ} {K : Candidate} {w : Signs} {j₀ m : ℕ}

/-- Finite upper bound on D for a candidate supported in A. -/
theorem active_cap (h : Matches K A) : D K.carrier ≤ 2 ^ A.card := by
  obtain ⟨t, _, e⟩ := D_attained K.carrier
  have hu : Fintype.card ↥(U K.carrier t) ≤ Fintype.card K.carrier := by
    rw [Fintype.card_coe]
    exact card_le_univ _
  have hs := sites_lower (A := A) (s := K.shift) K.positive h
  rw [← e]
  exact (support_bounds (fun _ : U K.carrier t => 1) (fun _ => Nat.zero_lt_one)).2.2.trans
    (Nat.pow_le_pow_right (by decide) (hu.trans (by omega)))

theorem size_active (h : Matches K A) :
    K.size ≤ A.card * D K.carrier :=
  (fitted_card (s := K.shift) K.positive h).trans
    (Nat.mul_le_mul_left _ (width_bound K.carrier))

def indices (A : Finset ℤ) (m : ℕ) := (range (A.card * 40000)).filter (m ≤ ·)

def payment (A : Finset ℤ) (j : ℕ) (w : Signs) : ℝ :=
  (2 : ℝ)^(j+1) * (if widthFailure A j w then 1 else 0)

def excess (A : Finset ℤ) (m : ℕ) (w : Signs) : ℝ :=
  ∑ j ∈ indices A m, payment A j w

theorem payment_nonneg (A : Finset ℤ) (j : ℕ) (w : Signs) : 0 ≤ payment A j w := by
  unfold payment
  split <;> positivity

theorem excess_nonneg (A : Finset ℤ) (m : ℕ) (w : Signs) : 0 ≤ excess A m w :=
  sum_nonneg (fun j _ => payment_nonneg A j w)

private theorem clog_power_le {d n : ℕ} (h : d ≤ 2 ^ n) (a : ℕ) :
    Nat.clog 2 (d ^ a) ≤ n * a := by
  rw [Nat.clog_le_iff_le_pow (by decide), pow_mul]
  exact Nat.pow_le_pow_left h a

theorem high_width (ha : Matches K A)
    (ht : ∀ I ∈ ideals K.carrier, w (K.rank I) = true)
    (hd : (2 : ℝ)^m < (D K.carrier : ℝ)^40000) :
    (K.size : ℝ) ≤ A.card * excess A m w := by
  let q := Nat.clog 2 ((D K.carrier)^40000)
  have hq : m < q := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by exact_mod_cast hd)
  have he : q ≤ A.card * 40000 := clog_power_le (active_cap ha) 40000
  let j := q - 1
  have hj : j ∈ indices A m :=
    mem_filter.mpr ⟨mem_range.mpr (by unfold j; omega), by unfold j; omega⟩
  have hjq : j < q := by unfold j; omega
  have hj' : 2^j < (D K.carrier)^40000 := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hjq
  have hb : widthFailure A j w := ⟨K, fun I hi => ⟨ha I hi, ht I hi⟩, by exact_mod_cast hj'⟩
  have hu : D K.carrier ≤ 2^(j+1) := by
    rw [show j+1 = q by unfold j; omega]
    exact (le_self_pow₀ (Nat.succ_le_of_lt (D_pos K.carrier))
      (by decide : (40000:ℕ) ≠ 0)).trans (Nat.le_pow_clog (by decide) _)
  have hm : payment A j w ≤ excess A m w :=
    single_le_sum (f := fun i => payment A i w) (fun i _ => payment_nonneg A i w) hj
  rw [payment, if_pos hb, mul_one] at hm
  have hx : (D K.carrier : ℝ) ≤ excess A m w :=
    (show (D K.carrier : ℝ) ≤ (2:ℝ)^(j+1) by exact_mod_cast hu).trans hm
  have hs := Nat.cast_le (α := ℝ) |>.mpr (size_active ha)
  rw [Nat.cast_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))

theorem geometric (n : ℕ) : (∑ j ∈ range n, 2 / (2:ℝ)^j) ≤ 4 := by
  have h : ∀ k : ℕ, (∑ j ∈ range k, 2 / (2:ℝ)^j) = 4 - 4 / (2:ℝ)^k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  exact sub_le_self _ (by positivity)

theorem payment_mean (hw : WidthLaw p j₀) (ha : A.card ≤ 2^m) (hm : j₀ ≤ m)
    (j : ℕ) (hj : j ∈ indices A m) :
    siteMean p A (payment A j) ≤ 2 / (2:ℝ)^j := by
  have h := (mem_filter.mp hj).2
  have hn := ha.trans (Nat.pow_le_pow_right (by decide) h)
  have hh := hw j (hm.trans h) A A hn Subset.rfl
  unfold payment
  rw [siteMean_const_mul]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  have ht : ((2:ℝ)^j)^2 ≤ ((2:ℝ)^j)^5 :=
    pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by decide)
  calc
    _ ≤ (2:ℝ)^(j+1) * (1 / ((2:ℝ)^j)^2) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ht) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

theorem excess_mean (hw : WidthLaw p j₀) (ha : A.card ≤ 2^m) (hm : j₀ ≤ m) :
    siteMean p A (excess A m) ≤ 4 := by
  unfold excess
  rw [siteMean_sum]
  refine (sum_le_sum (payment_mean hw ha hm)).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
    (geometric _)

#print axioms active_cap
#print axioms high_width
#print axioms payment_mean
#print axioms excess_mean
end SparsePenalty
