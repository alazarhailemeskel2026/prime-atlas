import GeoLabelRates
import ForcedWordBalance
import Mathlib.Data.Finset.Sort

/-!
# Uniform thresholds for the middle test

For large m the prescribed heavy letter itself occurs at least four
times. The four-position incidence estimate then replaces a count
through an arbitrary anchor and an unspecified repeated pair. Its cost
can be made smaller than any fixed positive bit rate per unit scale.
No estimate on the first retained index or the interval length is used.
-/

set_option autoImplicit false
open Filter Finset Real ForcedWord GeoLabel
open scoped Classical
noncomputable section

namespace LabelHeavy

variable {A ε : ℝ} {m x d k u : ℕ} {L : Type} {slow : ℕ → L}

structure Room (A ε : ℝ) (m : ℕ) : Prop where
  size : 16 ≤ m
  covers : Covers m
  four : 3 ≤ (m:ℝ)^(4/100:ℝ)
  cost : recordBits m (A+5590) 0 ≤ ε * m

theorem eventual_room (ha : 0 ≤ A) (he : 0 < ε) : ∀ᶠ m : ℕ in atTop, Room A ε m := by
  have hpow (b : ℝ) (hb : 0 < b) : Tendsto (fun m : ℕ => (m:ℝ)^b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16, eventually_covers,
    (hpow (4/100) (by norm_num)).eventually (eventually_ge_atTop 3),
    (hpow 0.70 (by norm_num)).eventually (eventually_ge_atTop (200 * (A+5590) / ε))]
    with m hm hc h₁ h₂
  refine ⟨hm, hc, h₁, ?_⟩
  have h : 200 * (A+5590) ≤ ε * (m:ℝ)^(0.70:ℝ) := (div_le_iff₀' he).mp h₂
  have hp : 0 < m := by omega
  refine (row_bits (A:=A+5590) (B:=0) (by omega : 1 ≤ m) (by positivity) le_rfl).trans ?_
  rw [mul_zero, add_zero]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (m:ℝ)^(0.30:ℝ))).trans ?_
  rw [mul_assoc, ← rpow_add (Nat.cast_pos.mpr hp),
    show (0.70:ℝ)+0.30 = 1 by norm_num, rpow_one]

/-- The heavy-site anchor itself supplies the four prescriptions. -/
theorem Room.four_copies (h : Room A ε m) (hu : u ∈ heavy slow m x d k) :
    ∃ e : Fin 4 ↪o ℕ, ∀ i, e i < k ∧ slow (x + e i*d) = slow (x + u*d) := by
  let J := (range k).filter fun i => slow (x + i*d) = slow (x + u*d)
  have h₃ : (3:ℝ) < J.card := lt_of_le_of_lt h.four (mem_filter.mp hu).2
  have h₄ : 4 ≤ J.card := by exact_mod_cast (show 3 < J.card by exact_mod_cast h₃)
  refine ⟨J.orderEmbOfCardLe h₄, ?_⟩
  intro i
  obtain ⟨hi,he⟩ := mem_filter.mp (J.orderEmbOfCardLe_mem h₄ i)
  exact ⟨mem_range.mp hi, he⟩

/-- The cutoff 2m is sufficient in the counting argument, independently
of the exact future cutoff used to decide which words are internal. -/
theorem span (hd : AtScale m d) (hk : k ≤ m) :
    ((k:ℝ)-1)*d < (2:ℝ)^(2*m) := by
  have hd' : (d:ℝ) ≤ 2^m := by exact_mod_cast hd.2
  have hk' : (k:ℝ) < 2^m := by exact_mod_cast (hk.trans_lt Nat.lt_two_pow_self)
  rw [two_mul, pow_add]
  calc
    _ ≤ (k:ℝ)*d := mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (Nat.cast_nonneg _)
    _ ≤ (k:ℝ)*2^m := mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg _)
    _ < (2:ℝ)^m * 2^m := mul_lt_mul_of_pos_right hk' (by positivity)

#print axioms eventual_room
#print axioms Room.four_copies
#print axioms span

end LabelHeavy
