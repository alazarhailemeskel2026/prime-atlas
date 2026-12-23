import MaskBandModerateCells

/-!
# Charging the moderate cells

At a given label j, the switch bound gives at most 4(j+1) occurrences
of an atom. It applies both to the number of higher active atoms and
to the dyadic exponent of the band. The actual weights pay the moving
cost even though the initial cuts used capped weights.

The sum of band endpoints and moving masses, with either discount,
is bounded by a constant times the total original mass. This also
applies to the second partition, where that total is the mass of the
moving factor of the central product.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel LevelProduct MaskInduction
open scoped Classical
noncomputable section

namespace SumsetModerate.Bands.Table

variable {P : Candidate} {d r j : ℕ} {D : Finset ℕ} (A : Table P d r)
    {τ w C u : ℝ}

def spanCost (i : ℕ) : ℝ :=
  (2:ℝ)^(A.cells.band i) + WeightedPoset.mass P.weight (A.cells.base i).Q

theorem spanCost_nonneg (i : ℕ) : 0 ≤ A.spanCost i := by
  unfold spanCost
  positivity

theorem fixed (hd : D ⊆ A.cells.ids) :
    ∑ i ∈ D, (2:ℕ)^(A.cells.band i) ≤ 6*r*WeightedPoset.mass P.weight univ := by
  have hmass : WeightedPoset.mass (trim P d).weight univ ≤ WeightedPoset.mass P.weight univ :=
    sum_le_sum fun x _ => trim_le P d x
  refine le_trans (sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => Nat.zero_le _)) ?_
  exact A.cells.band_sum.trans (Nat.mul_le_mul_left _ hmass)

theorem moving (hd : D ⊆ A.cells.ids) (hl : (central A.cells).Within D j) :
    (∑ i ∈ D, WeightedPoset.mass P.weight (A.cells.base i).Q) ≤
      4 * (j+1) * WeightedPoset.mass P.weight univ := by
  have he (i : ℕ) (_ : i ∈ D) : WeightedPoset.mass P.weight (A.cells.base i).Q =
      ∑ x : P.carrier, if x ∈ (A.cells.base i).Q then P.weight x else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rfl
  rw [sum_congr rfl he,sum_comm,WeightedPoset.mass,mul_sum]
  apply sum_le_sum
  intro x _
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ ((central A.cells).occurrences hd hl
    (fun i => (A.cells.base i).Q) (fun _ _ => Subset.rfl) x)

theorem group (hd : D ⊆ A.cells.ids) (hl : (central A.cells).Within D j) :
    (∑ i ∈ D, A.spanCost i) ≤
      (6*(r:ℝ)+4) * ((j:ℝ)+1)^2 * WeightedPoset.mass P.weight univ := by
  have hf : (∑ i ∈ D, (2:ℝ)^(A.cells.band i)) ≤
      6*(r:ℝ)*WeightedPoset.mass P.weight univ := by exact_mod_cast A.fixed hd
  have hm : (∑ i ∈ D, (WeightedPoset.mass P.weight (A.cells.base i).Q:ℝ)) ≤
      4*((j:ℝ)+1)*WeightedPoset.mass P.weight univ := by exact_mod_cast A.moving hd hl
  have h₁ : 1 ≤ (j:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h₂ := le_self_pow₀ h₁ (by decide : (2:ℕ) ≠ 0)
  have h₃ := mul_le_mul_of_nonneg_left (h₁.trans h₂) (show 0 ≤ 6*(r:ℝ) by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ 4 by norm_num)
  unfold spanCost
  rw [sum_add_distrib]
  refine (add_le_add hf hm).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [h₃,h₄]

theorem weighted (f : ℕ → ℕ) (hv : 0 < τ)
    (h : ∀ j, (central A.cells).Within (A.cells.ids.filter fun i => f i = j) j) :
    (∑ i ∈ A.cells.ids, A.spanCost i * decay τ (f i)) ≤
      (6*(r:ℝ)+4) * series τ * WeightedPoset.mass P.weight univ := by
  have hmap : ∀ i ∈ A.cells.ids, f i ∈ A.cells.ids.image f :=
    fun _ => mem_image_of_mem f
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ j ∈ A.cells.ids.image f,
        (6*(r:ℝ)+4)*envelope τ j * WeightedPoset.mass P.weight univ := by
      apply sum_le_sum
      intro j _
      let D := A.cells.ids.filter fun i => f i = j
      have he : (∑ i ∈ D, A.spanCost i * decay τ (f i)) =
          (∑ i ∈ D, A.spanCost i) * decay τ j := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
      rw [he]
      exact (mul_le_mul_of_nonneg_right (A.group (filter_subset _ _) (h j))
        (decay_pos _ _).le).trans (le_of_eq (by unfold envelope; ring))
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (envelope_sum hv _) (by positivity)) (Nat.cast_nonneg _)

theorem charges (hτ : 0 < τ) (hc : 0 ≤ C) (hw : 0 ≤ w) (hu : 0 ≤ u) :
    (∑ i ∈ A.cells.ids, C*w*A.spanCost i *
      ((decay τ (A.above i) + decay 0.001 (A.cells.band i))*u)) ≤
      C*w*chargeFactor r τ * WeightedPoset.mass P.weight univ * u := by
  have hm := A.weighted A.above hτ (by
    intro j
    right
    intro i hi t ht
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact (A.above_eq hi ht).symm.le.trans he.le)
  have he := A.weighted A.cells.band (by norm_num : (0:ℝ) < 0.001) (by
    intro j
    left
    exact fun i hi => (mem_filter.mp hi).2.le)
  calc
    _ = C*w*((∑ i ∈ A.cells.ids, A.spanCost i * decay τ (A.above i)) +
        ∑ i ∈ A.cells.ids, A.spanCost i * decay 0.001 (A.cells.band i)) * u := by
      rw [← sum_add_distrib,mul_sum,sum_mul]
      apply sum_congr rfl
      intro _ _
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add hm he) (mul_nonneg hc hw)) hu).trans ?_
      exact le_of_eq (by unfold chargeFactor; ring)

#print axioms fixed
#print axioms moving
#print axioms weighted
#print axioms charges
end SumsetModerate.Bands.Table
