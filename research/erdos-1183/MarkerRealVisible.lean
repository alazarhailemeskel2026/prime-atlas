import GeoLabelRates
import GeoLabelAt
import Mathlib.Algebra.Ring.GeomSum

/-!
# Uniform cells at a free site

Refine the single-site calculation of GeoLabelCompletion by using
log₂ ℓ ≤ 2000 ℓ^0.001. One geometric index ℓ then costs at most
52000 ℓ^0.971 bits in the uniform cells of a site. Summing over the
actual geometric subsequence preserves that exponent.
-/

set_option autoImplicit false
open Finset Real GeoLabel MatrixLabel
open scoped Classical
noncomputable section
namespace MarkerReal

variable {α : Type} {P : α → Prop} {ℓ : ℕ}

theorem log_slow {x : ℝ} (hx : 0 < x) : logb 2 x ≤ 2000 * x^(0.001:ℝ) := by
  have hb : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith
  have h := log_le_sub_one_of_pos (rpow_pos_of_pos hx (0.001:ℝ))
  rw [log_rpow hx] at h
  rw [logb, div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  exact le_trans (by linarith only [h]) (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 2000 * x^(0.001:ℝ)))

private theorem resolution_le (h : Large ℓ) :
    resolution ℓ ≤ ℓ^(12 + cutoff ℓ) := by
  have hh := cutoff_le (by exact_mod_cast h.base : 1 ≤ ℓ)
  have hb := (dilation_le ℓ).trans (Nat.pow_le_pow_left hh (cutoff ℓ))
  unfold resolution
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ hb

private theorem mesh_bits (h : Large ℓ) :
    logb 2 (resolution ℓ) ≤ 26000 * (ℓ:ℝ)^(0.966:ℝ) := by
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
  apply (mul_le_mul hs (log_slow hp) (logb_nonneg (by norm_num) h.base)
    (by positivity)).trans
  rw [mul_mul_mul_comm, ← rpow_add hp, show (0.965:ℝ)+0.001 = 0.966 by norm_num]
  norm_num

theorem cell_bits (h : Large ℓ) (x d : α → ℝ) (j : ℕ) :
    Bits P (fun a => xObs ℓ (x a) (d a) j) (52000 * (ℓ:ℝ)^(0.971:ℝ)) := by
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
  apply (mul_le_mul hD (mesh_bits h) (logb_nonneg (by norm_num) hl) (by positivity)).trans
  rw [mul_mul_mul_comm, ← rpow_add hp]
  rw [show (0.005:ℝ)+0.966 = 0.971 by norm_num]
  norm_num

def rho := (6/5:ℝ)^(0.971:ℝ)
def meshConstant := 52000 * (2 * rho / (rho-1))

theorem rho_gt : 1 < rho := one_lt_rpow (by norm_num) (by norm_num)
theorem mesh_pos : 0 < meshConstant := by
  have hr := sub_pos.mpr rho_gt
  have hp := zero_lt_one.trans rho_gt
  unfold meshConstant
  positivity

private theorem swap_pow (j : ℕ) : rho^j = ((6/5:ℝ)^j)^(0.971:ℝ) := by
  unfold rho
  rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6/5),
    ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 6/5),mul_comm]

/-- The fractional powers sum with a constant independent of the first
and last retained indices. -/
theorem geo_sum {u : ℝ} (hu : 1 ≤ u) (A : Finset ℕ)
    (hA : ∀ j ∈ A, (index j:ℝ) ≤ u) :
    (∑ j ∈ A, (index j:ℝ)^(0.971:ℝ)) ≤ (2 * rho / (rho-1)) * u^(0.971:ℝ) := by
  have hr := sub_pos.mpr rho_gt
  have hp := zero_lt_one.trans rho_gt
  have hu0 := zero_lt_one.trans_le hu
  rcases A.eq_empty_or_nonempty with rfl|hn
  · rw [sum_empty]
    positivity
  let n := A.max' hn
  have hsub : A ⊆ range (n+1) := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (A.le_max' j hj))
  have ht : rho^n ≤ 2 * u^(0.971:ℝ) := by
    have hf : (6/5:ℝ)^n < (index n:ℝ) + 1 := Nat.lt_floor_add_one _
    have hh : (6/5:ℝ)^n ≤ 2*u := by linarith [hA n (A.max'_mem hn)]
    rw [swap_pow]
    refine (rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 0.971)).trans ?_
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hu0.le]
    exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0.971:ℝ) ≤ 1)).trans_eq (rpow_one _))
      (by positivity)
  calc
    _ ≤ ∑ j ∈ A, rho^j := by
      apply sum_le_sum
      intro j _
      rw [swap_pow]
      exact rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) (by norm_num)
    _ ≤ ∑ j ∈ range (n+1), rho^j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hr,geom_sum_mul,pow_succ]
      linarith only [mul_le_mul_of_nonneg_right ht hp.le]

def lowerIndices (m j₀ : ℕ) (u : ℝ) : Finset ℕ :=
  (range (cap m)).filter fun j => j₀ ≤ j ∧ (index j:ℝ) ≤ u

def snapshot (x d : α → ℝ) (m j₀ : ℕ) (u : ℝ) (z : ℕ) (a : α)
    (j : ↥(lowerIndices m j₀ u)) := xObs (index j.val) (x a) (d a) z

theorem snapshot_bits {m j₀ : ℕ} {u : ℝ} (hu : 1 ≤ u)
    (hl : ∀ j ≥ j₀, Large (index j)) (x d : α → ℝ) (z : ℕ) :
    Bits P (snapshot x d m j₀ u z) (meshConstant * u^(0.971:ℝ)) := by
  let A := lowerIndices m j₀ u
  have h (j : ↥A) := cell_bits (P:=P) (hl j.val (mem_filter.mp j.property).2.1) x d z
  apply (Bits.product (v:=snapshot x d m j₀ u z)
    (u:=fun j => 52000 * (index j.val:ℝ)^(0.971:ℝ)) h).bound
  change (∑ j : ↥A, 52000 * (index j.val:ℝ)^(0.971:ℝ)) ≤ _
  rw [← mul_sum,sum_coe_sort A (fun j => (index j:ℝ)^(0.971:ℝ)),meshConstant,mul_assoc]
  exact mul_le_mul_of_nonneg_left (geo_sum hu A (fun _ hj => (mem_filter.mp hj).2.2))
    (by norm_num)

#print axioms mesh_bits
#print axioms snapshot_bits

end MarkerReal
end
