import MarkerRealCodes
import MarkerRealOverhead
import MatrixLabelScales

/-!
# Principal charges across the retained fourth powers

The logarithmic scale intervals bound the slope terms by a fourth-power
sum. Bin costs are at most two hundredths of slope costs. Summing only
indices below a repeat threshold gives the corresponding reduced rate.
The lower estimate holds for every putative class, including a code not
realized at the scale under consideration.
-/

set_option autoImplicit false
open Finset Real GeoLabel MatrixLabel
open scoped Classical
noncomputable section
namespace MarkerReal

variable {σ γ : Type} [Fintype σ] {M : GeoLabel.Table σ γ}
  {m U : ℕ} {c u : ℝ}

structure Calibrated (M : GeoLabel.Table σ γ) (c : ℝ) : Prop where
  rank : 2 ≤ Fintype.card σ
  pos : 0 < c
  small : c ≤ 1
  regular : ∀ j ≥ M.first, (M.scale j).Regular
  size : PrimeInterval M.first (Fintype.card σ) c (fun j => (M.scale j).Q)

def topError (s : ℕ) : ℝ := 210 + 4*s

def bottomError (s first : ℕ) (c : ℝ) : ℝ :=
  4*c + 2 * (4*c*(first:ℝ)^3 + s)

theorem topError_pos (s : ℕ) : 0 < topError s := by unfold topError; positivity

theorem bottomError_nonneg (s first : ℕ) (hc : 0 < c) :
    0 ≤ bottomError s first c := by unfold bottomError; positivity

namespace Calibrated

theorem of_schedule (S : MatrixLabel.Schedule (Fintype.card σ) c)
    (hr : 2 ≤ Fintype.card σ) (hc : 0 < c) (hc' : c ≤ 1)
    (hf : M.first = S.first) (he : M.scale = S.scale) : Calibrated M c := by
  refine ⟨hr,hc,hc',?_,?_⟩
  · rw [he]
    exact fun j _ => S.regular j
  · rw [he,hf]
    exact S.interval

variable (h : Calibrated M c)
include h

theorem slope_profile : Profile M.first c (Fintype.card σ)
    (fun j => Charge.Q (Fintype.card σ) (M.scale j)) :=
  h.size.profile (by have := h.rank; omega) h.pos.le

theorem slope_edge (hm : 1 ≤ m) (hU : Window m U) :
    ∑ j ∈ M.early U, Charge.Q (Fintype.card σ) (M.scale j) ≤
      c*m + topError (Fintype.card σ) * (m:ℝ)^(3/4:ℝ) := by
  have hh : 1 ≤ (U:ℝ) := by exact_mod_cast hm.trans hU.low
  have hj (j : ℕ) (hj : j ∈ M.early U) : M.first ≤ j ∧ (j:ℝ)^4 ≤ U := by
    obtain ⟨ha,hb⟩ := M.early_iff.mp hj
    exact ⟨ha,by exact_mod_cast hb⟩
  apply (h.slope_profile.sum_le hh hj).trans
  have hu : (U:ℝ)^(3/4:ℝ) ≤ 2*(m:ℝ)^(3/4:ℝ) := by
    apply (rpow_le_rpow (Nat.cast_nonneg _) (show (U:ℝ) ≤ 2*m by exact_mod_cast hU.high)
      (by norm_num : (0:ℝ) ≤ 3/4)).trans
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (3/4:ℝ) ≤ 1)).trans_eq (rpow_one _))
      (by positivity)
  have hc := h.pos
  have ha := mul_le_mul_of_nonneg_left hU.error hc.le
  have hb := mul_le_mul_of_nonneg_right h.small (by positivity : 0 ≤ (m:ℝ)^(3/4:ℝ))
  have hd := mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 3*c+2*(Fintype.card σ:ℝ))
  unfold topError
  linarith only [ha,hb,hd,show 0 ≤ (m:ℝ)^(3/4:ℝ) by positivity]

theorem bill_one (hm : 1 ≤ m) (hU : Window m U) :
    bill M U .one ≤ 102/100 * (c*m + topError (Fintype.card σ) * (m:ℝ)^(3/4:ℝ)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.slope_edge hm hU) (by norm_num : (0:ℝ) ≤ 102/100))
  rw [mul_sum,bill]
  apply sum_le_sum
  intro j hj
  rw [Request.rule,Mode.charge]
  linarith only [Charge.F_le (Fintype.card σ) (M.scale j)
    (h.regular _ (M.early_iff.mp hj).1).F_low]

theorem bill_two (hm : 1 ≤ m) (hU : Window m U) :
    bill M U .two ≤ 2/100 * (c*m + topError (Fintype.card σ) * (m:ℝ)^(3/4:ℝ)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.slope_edge hm hU) (by norm_num : (0:ℝ) ≤ 2/100))
  rw [mul_sum,bill]
  apply sum_le_sum
  intro j hj
  exact Charge.F_le _ _ (h.regular _ (M.early_iff.mp hj).1).F_low

theorem bill_high (U : ℕ) (hu : 1 ≤ u) :
    bill M U (.high u) ≤ 102/100 *
      (c*u + topError (Fintype.card σ) * u^(3/4:ℝ)) := by
  let A := (M.early U).filter fun j : ℕ => (j:ℝ)^4 ≤ u
  have hs (j : ℕ) (hj : j ∈ A) : M.first ≤ j ∧ (j:ℝ)^4 ≤ u :=
    ⟨(M.early_iff.mp (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩
  have ht : 3*c + 2*(Fintype.card σ:ℝ) ≤ topError (Fintype.card σ) := by
    unfold topError
    linarith [h.small,Nat.cast_nonneg (α:=ℝ) (Fintype.card σ)]
  have hw := (h.slope_profile.sum_le hu hs).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht
      (rpow_nonneg (zero_le_one.trans hu) (3/4:ℝ))))
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 102/100))
  rw [mul_sum,bill]
  unfold A
  rw [sum_filter]
  apply sum_le_sum
  intro j hj
  rw [Request.rule]
  split
  · rw [Mode.charge]
    linarith only [Charge.F_le (Fintype.card σ) (M.scale j)
      (h.regular _ (M.early_iff.mp hj).1).F_low]
  · exact le_rfl

theorem fixed_le (hm : 1 ≤ m) (hU : Window m U) (f : Code) :
    bill M U (.fixed f) ≤ 102/100 * (c*m + topError (Fintype.card σ) * (m:ℝ)^(3/4:ℝ)) := by
  apply le_trans _ (h.bill_one hm hU)
  unfold bill
  apply sum_le_sum
  intro j _
  by_cases hj : f j = none
  · simp [Request.rule,hj]
  · simp only [Request.rule,hj,if_false,Mode.charge]
    exact le_add_of_nonneg_right (Charge.F_nonneg _ _)

theorem fixed_ge (hm : 1 ≤ m) (hmU : m ≤ U) (f : Code) :
    c*m - bottomError (Fintype.card σ) M.first c * (m:ℝ)^(3/4:ℝ) ≤ bill M U (.fixed f) := by
  have hh : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hj (j : ℕ) : j ∈ M.early m ↔ M.first ≤ j ∧ (j:ℝ)^4 ≤ m := by
    rw [M.early_iff]
    norm_cast
  unfold bottomError bill
  apply (h.slope_profile.sum_ge hh hj).trans
  have hsub : M.early m ⊆ M.early U := by
    intro j hj'
    obtain ⟨h₁,h₂⟩ := M.early_iff.mp hj'
    exact M.early_iff.mpr ⟨h₁,h₂.trans hmU⟩
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => Charge.Q_nonneg (Fintype.card σ) (M.scale j))).trans
  apply sum_le_sum
  intro j _
  by_cases ht : f j = none
  · simp only [Request.rule,ht,if_true,Mode.charge]
    exact le_add_of_nonneg_right (Charge.F_nonneg _ _)
  · simp only [Request.rule,ht,if_false,Mode.charge,le_refl]

theorem B_bounds (r : ForcedWord.Config) (hm : 1 ≤ m) (hU : Window m (r.U m)) (f : Code) :
    c*m - bottomError (Fintype.card σ) M.first c * (m:ℝ)^(3/4:ℝ) ≤ B M r m f ∧
    B M r m f ≤ 102/100 * (c*m + topError (Fintype.card σ) * (m:ℝ)^(3/4:ℝ)) :=
  ⟨h.fixed_ge hm hU.low f,h.fixed_le hm hU f⟩

#print axioms bill_one
#print axioms bill_two
#print axioms bill_high
#print axioms B_bounds

end Calibrated
end MarkerReal
end