import GeoLabelRates
import GeoLabelReading
import Mathlib.Algebra.Ring.GeomSum

/-!
# Completing the low geometric coordinates

At one missing geometric index the uniform cells, centered cells and
parity together cost at most 12000 ℓ bits. Summing the actual geometric
subsequence gives at most 144000 u bits below u. This is enough for
the projected four-site assertion.
-/

set_option autoImplicit false

namespace GeoLabel

open Real MatrixLabel Finset

noncomputable section

variable {α : Type*} {P : α → Prop} {ℓ : ℕ}

private theorem resolution_le (h : Large ℓ) :
    resolution ℓ ≤ ℓ^(12 + cutoff ℓ) := by
  have hh := cutoff_le (by exact_mod_cast h.base : 1 ≤ ℓ)
  have hb := (dilation_le ℓ).trans (Nat.pow_le_pow_left hh (cutoff ℓ))
  unfold resolution
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ hb

private theorem low_log (h : Large ℓ) :
    logb 2 (resolution ℓ) ≤ 2600 * (ℓ:ℝ)^(0.975:ℝ) := by
  have hp := zero_lt_one.trans_le h.base
  have hR : 0 < (resolution ℓ:ℝ) :=
    by exact_mod_cast resolution_pos (by exact_mod_cast h.base : 1 ≤ ℓ)
  have hc : (cutoff ℓ:ℝ) ≤ (ℓ:ℝ)^(0.965:ℝ) := Nat.floor_le (by positivity)
  have hs : ((12+cutoff ℓ:ℕ):ℝ) ≤ 13 * (ℓ:ℝ)^(0.965:ℝ) := by
    push_cast
    linarith only [hc, one_le_rpow h.base (by norm_num : (0:ℝ) ≤ 0.965)]
  have h₁ : (resolution ℓ:ℝ) ≤ (ℓ:ℝ)^(12+cutoff ℓ) := by
    exact_mod_cast resolution_le h
  apply (logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hR h₁).trans
  rw [logb_pow]
  apply (mul_le_mul hs (log_power hp) (logb_nonneg (by norm_num) h.base)
    (by positivity)).trans
  rw [mul_mul_mul_comm, ← rpow_add hp, show (0.965:ℝ)+0.01 = 0.975 by norm_num]
  norm_num

theorem uniform_alphabet (h : Large ℓ) (x d : α → ℝ) (j : ℕ) :
    Bits P (fun a => xObs ℓ (x a) (d a) j) (5200 * (ℓ:ℝ)) := by
  have hp := zero_lt_one.trans_le h.base
  have hR := resolution_pos (by exact_mod_cast h.base : 1 ≤ ℓ)
  have hC : Cost P (fun a => xObs ℓ (x a) (d a) j) ((resolution ℓ)^(dim ℓ)) := by
    refine (Cost.power (P:=P) (m:=resolution ℓ) (v:=fun a => xObs ℓ (x a) (d a) j) ?_).bound
      (by rw [Fintype.card_fin])
    intro t
    exact Cost.bounded fun a _ => (samples ℓ (x a) (d a)).cell_range _ _ _ hR
  apply (Bits.of_power hR hC).bound
  have hD : (dim ℓ:ℝ) ≤ 2 * (ℓ:ℝ)^(0.005:ℝ) := by
    have hc : (dim ℓ:ℝ) < (ℓ:ℝ)^(0.005:ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hc, one_le_rpow h.base (by norm_num : (0:ℝ) ≤ 0.005)]
  have hl : 1 ≤ (resolution ℓ:ℝ) := by exact_mod_cast (show 1 ≤ resolution ℓ from hR)
  apply (mul_le_mul hD (low_log h) (logb_nonneg (by norm_num) hl) (by positivity)).trans
  rw [mul_mul_mul_comm, ← rpow_add hp]
  have hu := rpow_le_rpow_of_exponent_le h.base (by norm_num : (0.005:ℝ) + 0.975 ≤ 1)
  rw [rpow_one] at hu
  linarith only [hu]

private theorem any_centered (h : Large ℓ) (y : α → ℝ) :
    Cost P (fun a => yCell ℓ (y a)) (ℓ^16) := by
  let F (t : Test ℓ) (z : ℝ) := z - cut ℓ t
  have hF (t : Test ℓ) : IsAffine (F t) := by
    intro x y r
    simp [F]
    ring
  have hc : Cost P (fun a => yCell ℓ (y a))
      (regions (Fintype.card (Test ℓ)) 1) := by
    refine (Cost.affine (P:=P) (f:=fun a => yCell ℓ (y a)) univ F (fun t _ => hF t) y
      ?_).bound (by rw [card_univ, Module.finrank_self])
    intro a ha b hb he
    funext t
    apply propext
    exact (show cut ℓ t ≤ y a ↔ cut ℓ t ≤ y b by
      simpa only [F, sub_nonneg] using MatrixLabel.sign_nonneg_iff (he t (mem_univ _)))
  apply hc.bound
  apply (regions_le _ _).trans
  rw [test_count, pow_one]
  have hp : 1 ≤ ℓ^13 := Nat.pow_pos (by exact_mod_cast h.base : 1 ≤ ℓ)
  have h₃ : 46 ≤ ℓ^3 := le_trans (by decide : 46 ≤ 6^3) (Nat.pow_le_pow_left h.lower _)
  calc
    _ ≤ ℓ^13 * 46 := by omega
    _ ≤ ℓ^13 * ℓ^3 := Nat.mul_le_mul_left _ h₃
    _ = ℓ^16 := by rw [← pow_add]

private theorem centered_alphabet (h : Large ℓ) (x d : α → ℝ) (j : ℕ) :
    Bits P (fun a => yObs ℓ (x a) (d a) j) (6400 * (ℓ:ℝ)) := by
  have hp := zero_lt_one.trans_le h.base
  have hc : Cost P (fun a => yObs ℓ (x a) (d a) j) ((ℓ^16)^(dim ℓ)) := by
    refine (Cost.power (P:=P) (m:=ℓ^16) (v:=fun a => yObs ℓ (x a) (d a) j) ?_).bound
      (by rw [Fintype.card_fin])
    intro t
    exact any_centered h (fun a => center (adaptiveFreq ℓ t * (samples ℓ (x a) (d a)).ticks j))
  rw [← pow_mul] at hc
  apply (Bits.of_power (by exact_mod_cast h.base : 1 ≤ ℓ) hc).bound
  have hD : (dim ℓ:ℝ) ≤ 2 * (ℓ:ℝ)^(0.005:ℝ) := by
    have hc' : (dim ℓ:ℝ) < (ℓ:ℝ)^(0.005:ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hc', one_le_rpow h.base (by norm_num : (0:ℝ) ≤ 0.005)]
  have hv := mul_le_mul hD (log_power hp) (logb_nonneg (by norm_num) h.base) (by positivity)
  rw [mul_mul_mul_comm, ← rpow_add hp] at hv
  have hu := rpow_le_rpow_of_exponent_le h.base (by norm_num : (0.005:ℝ)+0.01 ≤ 1)
  rw [rpow_one] at hu
  push_cast
  linarith only [hu, hv]

theorem reading_bits (h : Large ℓ) (x d : α → ℝ) (j : ℕ) :
    Bits P (fun a => reading ℓ (x a) (d a) j) (12000 * (ℓ:ℝ)) := by
  have hc : Cost P (fun a => bit ℓ (x a) (d a) j) 2 :=
    Cost.modulo (fun a => (samples ℓ (x a) (d a)).ticks j) (by decide)
  have hb : Bits P (fun a => bit ℓ (x a) (d a) j) 1 := ⟨_, hc, by norm_num⟩
  exact ((uniform_alphabet h x d j).pair ((centered_alphabet h x d j).pair hb)).bound
    (by linarith only [h.base])

/-- Summing the geometric indices themselves suffices here. -/
theorem geometric_sum {u : ℝ} (hu : 1 ≤ u) (S : Finset ℕ)
    (hs : ∀ j ∈ S, (index j:ℝ) < u) :
    (∑ j ∈ S, (index j:ℝ)) ≤ 12 * u := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · rw [sum_empty]
    linarith
  let r := S.max' h
  have hr := hs r (S.max'_mem h)
  have hsub : S ⊆ range (r+1) := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (S.le_max' j hj))
  calc
    _ ≤ ∑ j ∈ S, (6/5:ℝ)^j := sum_le_sum (fun j _ => Nat.floor_le (by positivity))
    _ ≤ ∑ j ∈ range (r+1), (6/5:ℝ)^j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 12 * u := by
      have hl : (6/5:ℝ)^r < (index r:ℝ) + 1 := Nat.lt_floor_add_one _
      have he := geom_sum_mul (6/5:ℝ) (r+1)
      rw [pow_succ] at he
      linarith only [he, hr, hu, hl]

def below (m j₀ : ℕ) (u : ℝ) : Finset ℕ :=
  (range (cap m)).filter (fun j => j₀ ≤ j ∧ (index j:ℝ) < u)

theorem below_mem {m j₀ j : ℕ} {u : ℝ} (hs : Covers m) (hj : j₀ ≤ j)
    (hi : (index j:ℝ) < u) (hu : u ≤ (m:ℝ)^2) : j ∈ below m j₀ u := by
  have h : index j ≤ m^2 := by exact_mod_cast hi.le.trans hu
  exact mem_filter.mpr ⟨mem_range.mpr (hs j h), hj, hi⟩

def supplement (x d : α → ℝ) (m j₀ : ℕ) (u : ℝ) (z : ℕ) (a : α)
    (j : ↥(below m j₀ u)) := reading (index j.val) (x a) (d a) z

theorem supplement_bits {m j₀ : ℕ} {u : ℝ}
    (hL : ∀ j ≥ j₀, Large (index j)) (hu : 1 ≤ u)
    (x d : α → ℝ) (z : ℕ) :
    Bits P (supplement x d m j₀ u z) (144000 * u) := by
  let S := below m j₀ u
  have h (j : ↥S) := reading_bits (P:=P) (hL j.val (mem_filter.mp j.property).2.1) x d z
  have hc := Bits.product (v:=supplement x d m j₀ u z)
    (u:=fun j => 12000 * (index j.val:ℝ)) h
  apply hc.bound
  change (∑ j : ↥S, 12000 * (index j.val:ℝ)) ≤ 144000 * u
  rw [← mul_sum, sum_coe_sort S (fun j => (index j:ℝ))]
  linarith only [geometric_sum hu S (fun _ hj => (mem_filter.mp hj).2.2)]

#print axioms uniform_alphabet
#print axioms reading_bits
#print axioms geometric_sum
#print axioms supplement_bits

end
end GeoLabel
