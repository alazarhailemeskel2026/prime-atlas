import IncidenceScale

/-!
# Matrix class count and projection errors at a fixed scale

Each retained matrix index contributes one of k+2 marks, including
the two possibilities with no omission. All omissions at a fixed start
are determined by single indices. The total number of classes and the
errors in their lower information bound fit the simultaneous numerical
room of the window argument.
-/

set_option autoImplicit false
open Real Finset
open scoped Classical
noncomputable section

namespace Incidence

variable {n r k m : ℕ}
  {a C K c b : ℝ}

/-- A marked index can omit at most one position. -/
theorem omission_count {p : ℕ → Option (Option ℕ)}
    {J : Finset ℕ} {U : Finset (Fin k)}
    (h : ∀ i ∈ U, ∃ x ∈ J, p x = some (some i.val)) :
    U.card ≤ J.card := by
  let f := fun i : Fin k => some (some i.val)
  have hsub : U.image f ⊆ J.image p := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hj,hx⟩ := h i hi
    exact mem_image.mpr ⟨x,hj,hx⟩
  have hinj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    simpa [f] using he
  rw [← card_image_of_injective _ hinj]
  exact (card_le_card hsub).trans card_image_le

namespace Scale
variable (s : Scale a C m)
include s

theorem exponent_lb (hC : 0 ≤ C) (hc : 3*a ≤ c)
    (hK : K ≤ C) (h : c*m - K*(m:ℝ)^(3/4:ℝ) ≤ b) :
    2*a*m ≤ b := by
  have hh := mul_le_mul hK (s.power_small (by norm_num : (3/4:ℝ) ≤ 985/1000))
    (by positivity) hC
  have hu : C*(m:ℝ)^(985/1000:ℝ) ≤ total C m := by
    unfold total
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith only [h,hh,hu,s.pilot,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) m)]

theorem omissions (hC : 0 ≤ C) (hK : K ≤ C)
    {J : Finset ℕ} (hn : (J.card:ℝ) ≤ K*(m:ℝ)^(1/4:ℝ))
    {p : ℕ → Option (Option ℕ)} {U : Finset (Fin k)}
    (h : ∀ i ∈ U, ∃ x ∈ J, p x = some (some i.val)) :
    (U.card:ℝ) ≤ C*(m:ℝ)^(985/1000:ℝ) :=
  (Nat.cast_le.mpr (omission_count h)).trans <| hn.trans
    (mul_le_mul hK (s.power_small (by norm_num)) (by positivity) hC)

theorem class_count (hC : 0 ≤ C) (hK : 3*K ≤ C) (hk : k ≤ m^2)
    (hn : (n:ℝ) ≤ K*(m:ℝ)^(1/4:ℝ))
    (hr : r ≤ (k+2)^n) :
    (r:ℝ) ≤ (2:ℝ)^(C * (m:ℝ)^(9/10:ℝ)) := by
  have hm := s.large
  have hm' := s.pos
  have hx : k+2 ≤ m^3 := by
    have h₂ : 4 ≤ m^2 := Nat.pow_le_pow_left hm 2
    have h₃ : m^2*2 ≤ m^2*m := Nat.mul_le_mul_left _ hm
    rw [show m^3 = m^2*m by ring]
    omega
  have hu := hr.trans (Nat.pow_le_pow_left hx n)
  refine (Nat.cast_le.mpr hu).trans ?_
  rw [Nat.cast_pow,Nat.cast_pow,← logb_le_iff_le_rpow (by norm_num) (by positivity),
    logb_pow,logb_pow]
  push_cast
  have hh : 3*(n:ℝ) ≤ C*(m:ℝ)^(1/4:ℝ) := by
    linarith only [hn,mul_le_mul_of_nonneg_right hK
      (show 0 ≤ (m:ℝ)^(1/4:ℝ) by positivity)]
  have h := mul_le_mul hh s.logSmall s.log_nonneg' (by positivity)
  rw [mul_assoc C,← rpow_add hm'] at h
  refine le_trans (le_of_eq (by ring)) (h.trans ?_)
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le s.one (by norm_num)) hC

end Scale
#print axioms omission_count
#print axioms Scale.exponent_lb
#print axioms Scale.omissions
#print axioms Scale.class_count
end Incidence
