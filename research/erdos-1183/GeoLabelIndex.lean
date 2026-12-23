import GeoLabelFit
import Mathlib.Data.Nat.Find

/-!
# Selecting an index above the restriction cutoff

For every fixed length multiplier and any retained tail of geometric
indices, a single index suffices at every sufficiently large dyadic scale
m. It works simultaneously for every step and length at that scale. In
particular, the choices at the indices below m^0.9 can be discarded for
the multiplicity estimate.
-/

set_option autoImplicit false

namespace GeoLabel

open Real Filter

noncomputable section

theorem index_mono : Monotone index :=
  fun _ _ h => Nat.floor_mono (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6/5) h)

theorem index_atTop : Tendsto index atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<6/5))

private theorem next_index (j : ℕ) :
    5 * index (j + 1) < 6 * (index j + 1) := by
  have h₁ : (index (j+1):ℝ) ≤ (6/5:ℝ)^(j+1) := Nat.floor_le (by positivity)
  have h₂ : (6/5:ℝ)^j < (index j:ℝ) + 1 := Nat.lt_floor_add_one _
  rw [pow_succ] at h₁
  have : 5 * (index (j+1):ℝ) < 6 * ((index j:ℝ) + 1) := by linarith
  exact_mod_cast this

theorem select_index {m j₀ : ℕ} (h₀ : 6 ≤ index j₀) (hm : 5*index j₀ < m) :
    ∃ j ≥ j₀, 5 * index j ≤ m - 1 ∧ m ≤ 7 * index j := by
  have hex : ∃ n, m ≤ 5 * index n := by
    obtain ⟨n, hn⟩ := (index_atTop.eventually (eventually_ge_atTop m)).exists
    exact ⟨n, by omega⟩
  let j := Nat.find hex - 1
  have hs := Nat.find_spec hex
  have hlt : j₀ < Nat.find hex := by
    by_contra hnot
    have := index_mono (le_of_not_gt hnot)
    omega
  have he : Nat.find hex = j + 1 := by unfold j; omega
  have hj : j₀ ≤ j := by omega
  have hl := Nat.find_min hex (show j < Nat.find hex by omega)
  have hj' := index_mono hj
  have hu := next_index j
  rw [he] at hs
  exact ⟨j, hj, by omega, by omega⟩

private theorem upper_part {m ℓ : ℕ} (hm : 1 ≤ m) (h : m ≤ 7 * ℓ)
    (hp : 7 ≤ (m:ℝ)^(0.1:ℝ)) : (m:ℝ)^(0.9:ℝ) ≤ ℓ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have hu : (m:ℝ) ≤ 7 * (ℓ:ℝ) := by exact_mod_cast h
  have h' := mul_le_mul_of_nonneg_left hp (rpow_nonneg hm'.le (0.9:ℝ))
  rw [← rpow_add hm', show (0.9:ℝ)+0.1 = 1 by norm_num, rpow_one] at h'
  linarith

/-- The scale choice can be made before the start, step, and length
are specified. Only a fixed upper bound on k/m is needed. -/
theorem eventually_precision (T : ℝ) (j₀ : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ j ≥ j₀, (m:ℝ)^(0.9:ℝ) ≤ index j ∧
      Large (index j) ∧
      ∀ (d : ℝ) (k : ℕ), 2^(m-1) < d → d ≤ 2^m → (k:ℝ) ≤ T * m →
      Precision (grid (index j)) (coeff (index j)) (radix (index j))
        d (width (index j)) (dim (index j)) k := by
  have t : Tendsto (fun j => (index j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp index_atTop
  have h : ∀ᶠ j in atTop, j₀ ≤ j ∧ Large (index j) ∧ 7 * T ≤ (index j:ℝ) :=
    (eventually_ge_atTop j₀).and ((index_atTop.eventually eventually_large).and
      (t.eventually (eventually_ge_atTop (7*T))))
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  have h₁ : Tendsto (fun m : ℕ => (m:ℝ)^(0.1:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.1)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (5 * index n), h₁.eventually (eventually_ge_atTop 7)]
    with m hm hp
  obtain ⟨j, hj, hl, hu⟩ := select_index (hn n le_rfl).2.1.lower hm
  obtain ⟨hj₀, hL, hT⟩ := hn j hj
  refine ⟨j, hj₀, upper_part (by omega) hu hp, hL, ?_⟩
  intro d k hd₁ hd₂ hk
  apply hL.precision
  · unfold grid
    rw [← pow_mul, Nat.mul_comm]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl).trans hd₁.le
  · unfold grid
    rw [← pow_mul, Nat.mul_comm]
    exact hd₂.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hu)
  · have hu' : (m:ℝ) ≤ 7 * (index j:ℝ) := by exact_mod_cast hu
    linarith only [hk, mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) (index j))]

#print axioms select_index
#print axioms eventually_precision

end
end GeoLabel
