import PilotRegularWeak

/-!
# Integrating a finite weak tail

A proof by successively removing an atom of minimum value. The cumulative
mass appears inside a telescoping square root. The weights need not be
equal, so the lemma applies both to counting on an interval and to a
finite pilot distribution.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

private theorem peel {v u w A : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (h : v ^ 2 * (u+w) ≤ A) :
    2 * Real.sqrt A * Real.sqrt u + w * v ≤ 2 * Real.sqrt A * Real.sqrt (u+w) := by
  have hw' := add_nonneg hu hw
  have hp : v * Real.sqrt (u+w) ≤ Real.sqrt A := by
    simpa only [Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv] using Real.sqrt_le_sqrt h
  have hmono : Real.sqrt u ≤ Real.sqrt (u+w) := Real.sqrt_le_sqrt (by linarith)
  have hcom : v * (Real.sqrt (u+w) + Real.sqrt u) ≤ 2 * Real.sqrt A := by
    linarith [mul_le_mul_of_nonneg_left hmono hv]
  have he : (Real.sqrt (u+w) + Real.sqrt u) * (Real.sqrt (u+w) - Real.sqrt u) = w := by
    rw [← sq_sub_sq, Real.sq_sqrt hw', Real.sq_sqrt hu]
    ring
  have h' := mul_le_mul_of_nonneg_right hcom (sub_nonneg.mpr hmono)
  rw [mul_assoc, he] at h'
  linarith

/-- If the mass above every positive level times that level is at
most A, the weighted sum of the square root is at most twice the geometric
mean of A and the total mass. -/
theorem layers {α : Type} (S : Finset α) (w v : α → ℝ) {A : ℝ}
    (hA : 0 ≤ A) (hw : ∀ x ∈ S, 0 ≤ w x) (hv : ∀ x ∈ S, 0 ≤ v x)
    (ht : ∀ a : ℝ, 0 < a →
      a * (∑ x ∈ S with a < v x, w x) ≤ A) :
    ∑ x ∈ S, w x * Real.sqrt (v x) ≤ 2 * Real.sqrt A * Real.sqrt (∑ x ∈ S, w x) := by
  have hk (D : Finset α) (hD : D ⊆ S) (x : α)
      (hmin : ∀ y ∈ D, v x ≤ v y) :
      v x * (∑ y ∈ D, w y) ≤ A := by
    let m := ∑ y ∈ D, w y
    have hm : 0 ≤ m := sum_nonneg fun y hy => hw y (hD hy)
    by_cases hz : m = 0
    · change v x * m ≤ A
      simpa [hz] using hA
    have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm hz)
    rw [← le_div_iff₀ hm']
    apply le_of_forall_lt_imp_le_of_dense
    intro a ha
    by_cases hp : 0 < a
    · have sub : D ⊆ S.filter (fun i => a < v i) :=
        fun i hi => mem_filter.mpr ⟨hD hi, ha.trans_le (hmin i hi)⟩
      have hmass := sum_le_sum_of_subset_of_nonneg (f := w) sub
        (fun y hy _ => hw y (mem_filter.mp hy).1)
      have ht' := ht a hp
      exact (le_div_iff₀ hm').mpr ((mul_le_mul_of_nonneg_left hmass hp.le).trans ht')
    · exact (le_of_not_gt hp).trans (div_nonneg hA hm)
  suffices hall : ∀ D : Finset α, D ⊆ S →
      ∑ x ∈ D, w x * Real.sqrt (v x) ≤ 2 * Real.sqrt A * Real.sqrt (∑ x ∈ D, w x) from hall S (Subset.refl _)
  intro D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro hD
    rcases D.eq_empty_or_nonempty with rfl | hd
    · simp
    obtain ⟨x, hx, hmin⟩ := exists_min_image D v hd
    have hs : D.erase x ⊆ S := (erase_subset x D).trans hD
    have ih' := ih (D.erase x) (erase_ssubset hx) hs
    have h := hk D hD x hmin
    rw [← sum_erase_add D w hx] at h
    rw [← Real.sq_sqrt (hv x (hD hx))] at h
    have hp := peel (Real.sqrt_nonneg _) (sum_nonneg fun y hy => hw y (hs hy))
      (hw x (hD hx)) h
    rw [← sum_erase_add D (fun y => w y * Real.sqrt (v y)) hx, ← sum_erase_add D w hx]
    exact (add_le_add ih' (le_refl _)).trans hp

#print axioms layers
end PilotRegular
