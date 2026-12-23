import MatrixFreqSelection
import Mathlib.Data.Complex.BigOperators

/-!
# From simultaneous character bounds to weighted cover estimates

Sites may repeat. A total weight of at most 1/d at each site is enough.
The covering tests need only dominate one on their chosen starts and
have nonnegative real parts everywhere. Their budgets add. Translation
from an absolute residue to a relative one is handled explicitly.
-/

set_option autoImplicit false

universe u v w
namespace MatrixFreq
noncomputable section
open Finset

private theorem shifted_residue {x₀ j d D r : ℕ} (hD : 0 < D) (hr : r < D)
    (hj : x₀ ≤ j ∧ j < x₀+d) (he : j % D = r) :
    j - x₀ ∈ residue d D (r + D - x₀%D) := by
  have hp : x₀ + (r + D - x₀%D) ≡ r [MOD D] := by
    apply ((Nat.mod_modEq x₀ D).symm.add_right _).trans
    rw [show x₀%D + (r + D - x₀%D) = r + D by have := Nat.mod_lt x₀ hD; omega]
    exact Nat.add_modEq_right
  have hj' : x₀ + (j - x₀) ≡ r [MOD D] := by
    rw [Nat.add_sub_of_le hj.1,Nat.ModEq,he,Nat.mod_eq_of_lt hr]
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.ModEq.add_left_cancel' x₀
    (hj'.trans hp.symm)⟩

namespace Catalog.Good

variable {κ : Type v} [Fintype κ] {C : Catalog.{u,v,w} κ} {ι α : Type*}
  {S : Finset ℕ} {m U N : ℕ} {idx : ℕ → ι} {z : Space ι κ N}

private theorem exact_cover
    (hg : C.Good S m U idx z) (E : Finset α) (start : α → ℕ) (weight : α → ℝ)
    (x₀ d D : ℕ) (t : ℝ) (A : Finset (C.Pick S))
    (hD : 0 < D) (hu : D ≤ U) (hd : D ≤ d) (hm : (2:ℕ)^m ≤ 2*d)
    (hw : ∀ a ∈ E, 0 ≤ weight a) (hs : ∀ a ∈ E, x₀ ≤ start a ∧ start a < x₀+d)
    (hatom : ∀ i, (∑ a ∈ E with start a = i, weight a) ≤ 1/(d:ℝ))
    (hn : ∀ c ∈ A, ∀ x, 0 ≤ (C.output S c idx z x).re)
    (hc : ∀ a ∈ E, ∃ c ∈ A, 1 ≤ (C.output S c idx z (t + start a)).re)
    (r : ℕ) (hr : r < D) :
    (∑ a ∈ E with start a % D = r, weight a) ≤
      (1/(d:ℝ)) * (2 * ((residue d D (r + D - x₀%D)).card:ℝ) *
        (∑ c ∈ A, C.budget S c)) := by
  let b := r + D - x₀%D
  let F := E.filter fun a => start a % D = r
  let f (i : ℕ) (c : C.Pick S) := (C.output S c idx z (t + x₀ + i)).re
  have hmap : ∀ a ∈ F, start a - x₀ ∈ residue d D b := by
    intro a ha
    obtain ⟨ha',he⟩ := mem_filter.mp ha
    exact shifted_residue hD hr (hs a ha') he
  have hf (i : ℕ) :
      (∑ a ∈ F with start a - x₀ = i, weight a) ≤ (1/(d:ℝ)) * ∑ c ∈ A, f i c := by
    have hsub : (F.filter fun a => start a - x₀ = i) ⊆
        (E.filter fun a => start a = x₀+i) := by
      intro a ha
      obtain ⟨ha',he⟩ := mem_filter.mp ha
      have he' := (mem_filter.mp ha').1
      exact mem_filter.mpr ⟨he',by have := (hs a he').1; omega⟩
    apply (sum_le_sum_of_subset_of_nonneg hsub
      (fun a ha _ => hw a (mem_filter.mp ha).1)).trans
    by_cases h : (E.filter fun a => start a = x₀+i).Nonempty
    · obtain ⟨a,ha⟩ := h
      obtain ⟨ha',he⟩ := mem_filter.mp ha
      obtain ⟨c,hc',h₁⟩ := hc a ha'
      rw [he,Nat.cast_add,← add_assoc] at h₁
      have ht : 1 ≤ ∑ c ∈ A, f i c :=
        h₁.trans (single_le_sum (f:=f i) (fun y hy => hn y hy _) hc')
      exact (hatom _).trans (le_mul_of_one_le_right (by positivity) ht)
    · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
      exact mul_nonneg (by positivity) (sum_nonneg fun c hc' => hn c hc' _)
  calc
    _ = ∑ i ∈ residue d D b, ∑ a ∈ F with start a - x₀ = i, weight a :=
      (sum_fiberwise_of_maps_to hmap weight).symm
    _ ≤ ∑ i ∈ residue d D b, (1/(d:ℝ)) * ∑ c ∈ A, f i c := sum_le_sum fun i _ => hf i
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_sum]
      refine sum_le_sum fun c _ => ?_
      unfold f
      rw [← Complex.re_sum]
      exact (Complex.re_le_norm _).trans (hg c D d b (t+x₀) hD hu hd hm)

/-- The uniform estimate for an absolute residue class. -/
theorem cover
    (hg : C.Good S m U idx z) (E : Finset α) (start : α → ℕ) (weight : α → ℝ)
    (x₀ d D : ℕ) (t : ℝ) (A : Finset (C.Pick S))
    (hD : 0 < D) (hu : D ≤ U) (hd : D ≤ d) (hm : (2:ℕ)^m ≤ 2*d)
    (hw : ∀ a ∈ E, 0 ≤ weight a) (hs : ∀ a ∈ E, x₀ ≤ start a ∧ start a < x₀+d)
    (hatom : ∀ i, (∑ a ∈ E with start a = i, weight a) ≤ 1/(d:ℝ))
    (hn : ∀ c ∈ A, ∀ x, 0 ≤ (C.output S c idx z x).re)
    (hc : ∀ a ∈ E, ∃ c ∈ A, 1 ≤ (C.output S c idx z (t + start a)).re)
    (r : ℕ) (hr : r < D) :
    (∑ a ∈ E with start a % D = r, weight a) ≤ 4*(∑ c ∈ A, C.budget S c) / D := by
  apply (exact_cover hg E start weight x₀ d D t A hD hu hd hm hw hs hatom hn hc r hr).trans
  have h₀ : 0 < d := hD.trans_le hd
  have hp : 0 ≤ ∑ c ∈ A, C.budget S c := by
    refine sum_nonneg fun c _ => ?_
    have h := hg c 1 d 0 0 (by decide) (hD.trans_le hu) h₀ hm
    rw [residue_one,card_range] at h
    exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) (by positivity)
  let L := (residue d D (r + D - x₀%D)).card
  have hs' : (L:ℝ)*D ≤ 2*d := by exact_mod_cast (residue_size (r + D - x₀%D) hD hd).2
  have hle : (1/(d:ℝ)) * (2*L) ≤ 4/(D:ℝ) := by
    field_simp
    linarith
  rw [← mul_assoc,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hle hp

/-- The full interval has no rounding loss in its cardinality. -/
theorem cover_one
    (hg : C.Good S m U idx z) (E : Finset α) (start : α → ℕ) (weight : α → ℝ)
    (x₀ d : ℕ) (t : ℝ) (A : Finset (C.Pick S))
    (hu : 1 ≤ U) (hm : (2:ℕ)^m ≤ 2*d)
    (hw : ∀ a ∈ E, 0 ≤ weight a) (hs : ∀ a ∈ E, x₀ ≤ start a ∧ start a < x₀+d)
    (hatom : ∀ i, (∑ a ∈ E with start a = i, weight a) ≤ 1/(d:ℝ))
    (hn : ∀ c ∈ A, ∀ x, 0 ≤ (C.output S c idx z x).re)
    (hc : ∀ a ∈ E, ∃ c ∈ A, 1 ≤ (C.output S c idx z (t + start a)).re) :
    (∑ a ∈ E, weight a) ≤ 2*(∑ c ∈ A, C.budget S c) := by
  have hd : 0 < d := by
    have hp : 0 < (2:ℕ)^m := by positivity
    omega
  have h := exact_cover hg E start weight x₀ d 1 t A (by decide) hu hd hm
    hw hs hatom hn hc 0 (by decide)
  rw [filter_true_of_mem (fun a _ => Nat.mod_one (start a)),residue_one,card_range] at h
  apply h.trans
  exact le_of_eq (by field_simp)

/-- Uniform budget version of the residue bound. -/
theorem cover_le
    (hg : C.Good S m U idx z) (E : Finset α) (start : α → ℕ) (weight : α → ℝ)
    (x₀ d D : ℕ) (t : ℝ) (A : Finset (C.Pick S))
    (hD : 0 < D) (hu : D ≤ U) (hd : D ≤ d) (hm : (2:ℕ)^m ≤ 2*d)
    (hw : ∀ a ∈ E, 0 ≤ weight a) (hs : ∀ a ∈ E, x₀ ≤ start a ∧ start a < x₀+d)
    (hatom : ∀ i, (∑ a ∈ E with start a = i, weight a) ≤ 1/(d:ℝ))
    (hn : ∀ c ∈ A, ∀ x, 0 ≤ (C.output S c idx z x).re)
    (hc : ∀ a ∈ E, ∃ c ∈ A, 1 ≤ (C.output S c idx z (t + start a)).re)
    (β : ℝ) (hβ : ∀ c ∈ A, C.budget S c ≤ β) (r : ℕ) (hr : r < D) :
    (∑ a ∈ E with start a % D = r, weight a) ≤ 4*A.card*β / D := by
  apply (cover hg E start weight x₀ d D t A hD hu hd hm hw hs hatom hn hc r hr).trans
  have hb := sum_le_sum hβ
  rw [sum_const,nsmul_eq_mul] at hb
  rw [mul_assoc (4:ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (Nat.cast_nonneg _)

/-- Uniform budget version for all starts. -/
theorem cover_one_le
    (hg : C.Good S m U idx z) (E : Finset α) (start : α → ℕ) (weight : α → ℝ)
    (x₀ d : ℕ) (t : ℝ) (A : Finset (C.Pick S))
    (hu : 1 ≤ U) (hm : (2:ℕ)^m ≤ 2*d)
    (hw : ∀ a ∈ E, 0 ≤ weight a) (hs : ∀ a ∈ E, x₀ ≤ start a ∧ start a < x₀+d)
    (hatom : ∀ i, (∑ a ∈ E with start a = i, weight a) ≤ 1/(d:ℝ))
    (hn : ∀ c ∈ A, ∀ x, 0 ≤ (C.output S c idx z x).re)
    (hc : ∀ a ∈ E, ∃ c ∈ A, 1 ≤ (C.output S c idx z (t + start a)).re)
    (β : ℝ) (hβ : ∀ c ∈ A, C.budget S c ≤ β) :
    (∑ a ∈ E, weight a) ≤ 2*A.card*β := by
  apply (cover_one hg E start weight x₀ d t A hu hm hw hs hatom hn hc).trans
  have hb := sum_le_sum hβ
  rw [sum_const,nsmul_eq_mul] at hb
  rw [mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

#print axioms cover
#print axioms cover_one
#print axioms cover_le
#print axioms cover_one_le
end Catalog.Good
end
end MatrixFreq