import LevelProductSplit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local charging bound for a split

Two active counts identify each child. At most (u+1)^2 children
can add u persistent atoms, and at most one can add none. A finite
telescoping estimate bounds the total inverse fourth power for children
with a nonempty addition by 3/4. This gives the uniform mass budget
of four for a partition below any node.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

namespace Cell
variable {P : Type} [Fintype P] [PartialOrder P] {c d e : Cell P}

theorem Child.active_le (h : c.Child d) :
    (c.code d.lo).1 + (c.code d.lo).2 ≤ (c.added d).card := by
  have hd : Disjoint (c.early d.lo) (c.late d.lo) :=
    (pre_post_disjoint c.H_convex).mono (filter_subset _ _) (filter_subset _ _)
  change (c.early d.lo).card + (c.late d.lo).card ≤ _
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset h.early_added h.late_added)

/-- For a fixed sum, one of the two counts determines the other. -/
theorem active_fiber (c : Cell P) (i : ℕ) :
    (c.children.filter (fun d => (c.code d.lo).1 + (c.code d.lo).2 = i)).card ≤ i + 1 := by
  let S := c.children.filter (fun d => (c.code d.lo).1 + (c.code d.lo).2 = i)
  have hb : S.card ≤ (range (i+1)).card := by
    apply card_le_card_of_injOn (fun d => (c.code d.lo).1)
    · intro d hd
      have h := (mem_filter.mp hd).2
      change (c.code d.lo).1 ∈ range (i+1)
      exact mem_range.mpr (by omega)
    · intro d hd e he h
      obtain ⟨hd,h₁⟩ := mem_filter.mp hd
      obtain ⟨he,h₂⟩ := mem_filter.mp he
      change (c.code d.lo).1 = (c.code e.lo).1 at h
      apply (mem_children.mp hd).eq_of_code (mem_children.mp he)
      exact Prod.ext h (by omega)
  simpa only [card_range] using hb

theorem added_fiber (c : Cell P) (u : ℕ) :
    (c.children.filter (fun d => (c.added d).card = u)).card ≤ (u+1)^2 := by
  let S := c.children.filter (fun d => (c.added d).card = u)
  have hb : S.card ≤ (range (u+1) ×ˢ range (u+1)).card := by
    apply card_le_card_of_injOn (fun d => c.code d.lo)
    · intro d hd
      obtain ⟨hd,he⟩ := mem_filter.mp hd
      have h := (mem_children.mp hd).active_le
      change c.code d.lo ∈ range (u+1) ×ˢ range (u+1)
      exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
    · intro d hd e he h
      exact (mem_children.mp (mem_filter.mp hd).1).eq_of_code
        (mem_children.mp (mem_filter.mp he).1) h
  simpa only [card_range,card_product,pow_two] using hb

end Cell

/-- Inverse fourth-power factor for a nonempty addition. -/
def edgeCost (u : ℕ) : ℝ := if u = 0 then 0 else 1 / ((u : ℝ) + 1)^4

private def majorant (u : ℕ) : ℝ := if u = 0 then 0 else 1 / ((u : ℝ) + 1)^2

private theorem cost_majorant (n u : ℕ) (hn : n ≤ (u+1)^2) :
    (n : ℝ) * edgeCost u ≤ majorant u := by
  by_cases hu : u = 0
  · simp [edgeCost,majorant,hu]
  have ht : (n : ℝ) ≤ ((u : ℝ) + 1)^2 := by exact_mod_cast hn
  rw [edgeCost,majorant,if_neg hu,if_neg hu]
  calc
    _ ≤ ((u : ℝ)+1)^2 * (1 / ((u : ℝ)+1)^4) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by
      have h : 0 < (u : ℝ)+1 := by positivity
      field_simp

private theorem majorant_le (n : ℕ) (hn : 0 < n) :
    majorant n ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
  have h : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [majorant,if_neg hn.ne']
  calc
    _ ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by
      field_simp
      ring

private theorem majorant_tail (k : ℕ) :
    (∑ u ∈ range (k+2), majorant u) ≤ 3/4 - 1 / ((k : ℝ) + 2) := by
  induction k with
  | zero =>
    norm_num [sum_range_succ,majorant]
  | succ k ih =>
    rw [show k.succ+2 = k+2+1 by omega,sum_range_succ,Nat.cast_succ]
    have he := majorant_le (k+2) (by omega)
    rw [Nat.cast_add,Nat.cast_ofNat] at he
    rw [show (k : ℝ)+1+2 = k+2+1 by ring]
    linarith

private theorem majorant_sum (m : ℕ) : (∑ u ∈ range m, majorant u) ≤ 3/4 := by
  have hm : 0 ≤ 1 / ((m : ℝ) + 2) := by positivity
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (show m ≤ m+2 by omega)) ?_) ((majorant_tail m).trans (sub_le_self _ hm))
  intro i _ _
  unfold majorant
  split
  · exact le_rfl
  · positivity

namespace Cell
variable {P : Type} [Fintype P] [PartialOrder P]

theorem children_cost (c : Cell P) :
    (∑ d ∈ c.children, edgeCost (c.added d).card) ≤ 3/4 := by
  have hm : ∀ d ∈ c.children, (c.added d).card ∈ range (Fintype.card P + 1) :=
    fun d _ => mem_range.mpr (Nat.lt_succ_of_le (c.added d).card_le_univ)
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans (sum_le_sum ?_) (majorant_sum _)
  intro u _
  have he :
      (∑ d ∈ c.children.filter (fun d => (c.added d).card = u), edgeCost (c.added d).card) =
      ∑ _d ∈ c.children.filter (fun d => (c.added d).card = u), edgeCost u := by
    apply sum_congr rfl
    intro d hd
    rw [(mem_filter.mp hd).2]
  rw [he,sum_const,nsmul_eq_mul]
  exact cost_majorant _ _ (c.added_fiber u)

/-- A zero addition pays only for its single terminal leaf. -/
def allowance (n : ℕ) : ℝ := (if n = 0 then 1 else 0) + 4 * edgeCost n

theorem children_allowance (c : Cell P) :
    (∑ d ∈ c.children, allowance (c.added d).card) ≤ 4 := by
  have he : ((c.children.filter (fun d => (c.added d).card = 0)).card : ℝ) ≤ 1 := by
    exact_mod_cast (show (c.children.filter (fun d => (c.added d).card = 0)).card ≤ 1 from
      by simpa using c.added_fiber 0)
  unfold allowance
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
  linarith [c.children_cost]

end Cell

#print axioms Cell.active_fiber
#print axioms Cell.added_fiber
#print axioms Cell.children_cost
#print axioms Cell.children_allowance

end LevelProduct
