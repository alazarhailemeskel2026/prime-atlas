import PilotTransferProducts
import PilotTransferClean

/-!
# Mean cost of a specified run at a clean scale

The clean-scale input is the absence of an elementary defect visible
from a nearby site at each start. The test step t satisfies B ≤ t²
and t ≤ B^50 at B = 2^j. For short progressions we sum complete
windows of t starts, including the one covering the final remainder.
For long progressions we use the individual tests. The mask product
is the conditional probability from PilotTransfer. The finite box
must fit the t-by-m window used by the short tests.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction PilotTransfer.DefectSystem
noncomputable section
namespace SumsetModerate

variable {P : Profile} {S : DefectSystem} {j t m r : ℕ} {x c : ℤ}

/-- A tested origin lies within the inspection radius of a clean site. -/
def Visible (S : DefectSystem) (P : Profile) (j : ℕ) (x : ℤ) : Prop :=
  ∃ y, x-y ∈ origins 1 j ∧ ¬ S.elementary j (translate y P)

theorem Visible.long_test (h : Visible S P j x) (ht : t ∈ steps j)
    (hm : m ∈ S.longSet j t) : ap S.b t m x P ≤ (2 : ℝ)^(-(S.A*m)) := by
  obtain ⟨y, hy, hg⟩ := h
  apply le_of_not_gt
  intro hfail
  apply hg
  apply long_defect hy ht hm
  exact (long_local S.A S.b t m x (x-y) P (translate y P)
    (fun _ _ => by unfold translate; congr 1; omega)).mp hfail

theorem Visible.short_test (h : Visible S P j x) (ht : t ∈ steps j)
    (hm : m ∈ S.shortSet j t) :
    window S.b t m x P ≤ S.θ.c1 * t / (2 : ℝ)^m := by
  obtain ⟨y, hy, hg⟩ := h
  apply le_of_not_gt
  intro hfail
  apply hg
  apply window_defect hy ht hm
  exact (window_local S.θ S.b t m x (x-y) P (translate y P)
    (fun _ _ => by unfold translate; congr 1; omega)).mp hfail

/-- At most t extra starts are charged by the short-test covering. -/
theorem cover_starts (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) {A : ℝ} (ha : 0 ≤ A)
    (ht : 0 < t) (hw : ∀ i < r, ∑ j ∈ range t, f (i+j) ≤ t*A) :
    ∑ i ∈ range r, f i ≤ ((r : ℝ)+t)*A := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : r = 0
    · subst r
      simp only [range_zero, sum_empty, Nat.cast_zero, zero_add]
      exact mul_nonneg (Nat.cast_nonneg _) ha
    rcases le_or_gt r t with hr' | hr'
    · have hsum := sum_le_sum_of_subset_of_nonneg (range_mono hr')
        (fun i _ _ => hf i)
      have h' : ∑ i ∈ range t, f i ≤ t*A := by
        simpa only [zero_add] using hw 0 (by omega)
      exact hsum.trans (h'.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (Nat.cast_nonneg _)) ha))
    · have hlt : r-t < r := by omega
      have hres := ih (r-t) hlt (fun i hi => hw i (hi.trans hlt))
      have he := sum_range_add f (r-t) t
      rw [Nat.sub_add_cancel hr'.le] at he
      rw [he]
      apply (add_le_add hres (hw _ hlt)).trans
      rw [Nat.cast_sub hr'.le]
      exact le_of_eq (by ring)

theorem square_cutoff (S : DefectSystem) (ht : 0 < t) (hb : 2^j ≤ t^2) :
    S.ε / 2 * j ≤ cutoff S.ε S.θ t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < 2^j)
    (show (2 : ℝ)^j ≤ (t : ℝ)^2 by exact_mod_cast hb)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), Real.logb_pow] at h
  norm_num at h
  have he := mul_le_mul_of_nonneg_left h S.ε_pos.le
  rw [cutoff, Real.logb_mul (by norm_num) ht'.ne', Real.logb_self_eq_one (by norm_num)]
  linarith only [he, S.ε_pos, S.θ.c0_min]

theorem covered_length (S : DefectSystem) (ht : 0 < t) (hm : 0 < m)
    (hb : 2^j ≤ t^2) (hspan : windowSpan t m ≤ 2*S.R+1) :
    m ∈ S.longSet j t ∨ m ∈ S.shortSet j t := by
  rcases le_or_gt (cutoff S.ε S.θ t) (m : ℝ) with h | h
  · have hsp : apSpan t m ≤ windowSpan t m := by
      have he : m*t = (m-1)*t + t := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
      unfold apSpan windowSpan
      omega
    exact .inl (mem_longSet.mpr ⟨⟨ht, hm, h⟩, (square_cutoff S ht hb).trans h, hsp.trans hspan⟩)
  · exact .inr (mem_shortSet.mpr ⟨⟨ht, hm, h⟩,
      hb.trans (Nat.pow_le_pow_right ht (by decide)), hspan⟩)

/-- Both tests imply a mean bound on the r chosen origins. -/
theorem ap_window (hA : 1 ≤ S.A)
    (hp : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p)
    (ht : 0 < t) (hm : 0 < m) (hb : 2^j ≤ t^2) (hu : t ∈ steps j)
    (hspan : windowSpan t m ≤ 2*S.R+1)
    (hv : ∀ i : ℕ, i < r → Visible S P j (x+i)) :
    ∑ i ∈ range r, ap S.b t m (x+i) P ≤
      ((r : ℝ)+t) * (S.θ.c1 * (2 : ℝ)^(-(m : ℝ))) := by
  have hc := S.θ.c1_min
  have hc' := zero_le_one.trans hc
  have hpow : 0 ≤ (2 : ℝ)^(-(m : ℝ)) := by positivity
  rcases covered_length S ht hm hb hspan with hl | hs
  · have hbound (i : ℕ) (hi : i ∈ range r) :
        ap S.b t m (x+i) P ≤ S.θ.c1 * (2 : ℝ)^(-(m : ℝ)) := by
      refine ((hv i (mem_range.mp hi)).long_test hu hl).trans ?_
      refine le_trans ?_ (le_mul_of_one_le_left hpow hc)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (neg_le_neg (le_mul_of_one_le_left (Nat.cast_nonneg _) hA))
    have h := sum_le_sum hbound
    rw [sum_const, card_range, nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) (mul_nonneg hc' hpow))
  · apply cover_starts _ (fun _ => ap_nonneg hp _ _ _ _) (mul_nonneg hc' hpow) ht
    intro i hi
    have h := (hv i hi).short_test hu hs
    rw [window] at h
    simp only [Int.natCast_add, ← add_assoc]
    exact h.trans_eq (by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, div_eq_mul_inv]; ring)

private theorem sum_sites (f : ℤ → ℝ) (x : ℤ) (r : ℕ) :
    ∑ z ∈ sites x r, f z = ∑ i ∈ range r, f (x+i) := by
  have he : sites x r = (range r).image (fun i : ℕ => x+(i : ℤ)) := by
    ext z
    rw [mem_sites, mem_image]
    constructor
    · rintro ⟨hl, hu⟩
      exact ⟨(z-x).toNat, mem_range.mpr (by omega), by omega⟩
    · rintro ⟨i, hi, rfl⟩
      have := mem_range.mp hi
      omega
  rw [he, sum_image]
  intro i _ j _ h
  exact_mod_cast add_left_cancel h

/-- The full-window estimate with every shift outside the run charged q. -/
theorem full_window {W : Finset ℤ} (J : Window) (hA : 1 ≤ S.A)
    (hp : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p)
    (h : Run W m c t) (hm : 0 < m) (hb : 2^j ≤ t^2) (hu : t ∈ steps j)
    (hspan : windowSpan t m ≤ 2*S.R+1)
    (hv : ∀ z ∈ J.points, Visible S P j (z+c)) :
    ∑ z ∈ J.points, maskProduct P W S.b z ≤
      ((J.n : ℝ)+t)*S.θ.c1 * ((2 : ℝ)^(-(m : ℝ)) * (1-S.θ.p)^(W.card-m)) := by
  have hrun : ∑ z ∈ J.points, ap S.b t m (z+c) P ≤
      ((J.n : ℝ)+t) * (S.θ.c1 * (2 : ℝ)^(-(m : ℝ))) := by
    have ha := ap_window (x := J.l+c) (r := J.n) hA hp h.1 hm hb hu hspan (by
      intro i hi
      rw [add_right_comm]
      exact hv _ (Window.mem_points.mpr ⟨by omega, by omega⟩))
    rw [Window.points, sum_sites]
    simpa only [add_right_comm J.l c] using ha
  refine (sum_le_sum (s := J.points) fun z _ => maskProduct_run hp h S.b z).trans ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right hrun (pow_nonneg (q_pos S.θ).le _)).trans_eq (by ring)

#print axioms cover_starts
#print axioms covered_length
#print axioms full_window
end SumsetModerate
