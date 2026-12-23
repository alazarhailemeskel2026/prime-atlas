import PilotRegularStationary

/-!
# A stationary majorant on the finite pilot space

Each finite stationary law carries a translated cost function F. If its
2r-th moment is at most B, the maximal-function prescription of §6.1 has
mean at most 1 + 2√(3B) and satisfies the local regularity inequality
with constant 6. No bound on the number of support points, their minimum
positive weight or the size of individual orbits enters these constants.
Outcomes of weight zero are irrelevant to the mean. At them the same
pointwise conclusion holds whenever the corresponding orbit is bounded.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

open PilotTransfer

variable {F : Profile → ℝ} {r : ℕ} {X : Pilot} {B : ℝ}

/-- The weight at rank zero. Translates give the full family of weights. -/
def cost (F : Profile → ℝ) (r : ℕ) (P : Profile) := majorant (orbit F P) r 0

theorem cost_orbit (F : Profile → ℝ) (r : ℕ) (P : Profile) :
    orbit (cost F r) P = majorant (orbit F P) r := by
  funext x
  have he := maximal_orbit (fun Q => F Q ^ (2*r)) P x
  change maximal (power (orbit F (translate x P)) r) 0 =
         maximal (power (orbit F P) r) x at he
  change majorant (orbit F (translate x P)) r 0 = majorant (orbit F P) r x
  rw [majorant, majorant, he]

theorem cost_nonneg (F : Profile → ℝ) (r : ℕ) (P : Profile) : 0 ≤ cost F r P :=
  majorant_nonneg _ _ _

theorem cost_moment (hs : X.Stationary) (hr : 0 < r) (F : Profile → ℝ) :
    X.expect (fun P => cost F r P ^ r) ≤
      2 * Real.sqrt (3 * X.expect (fun P => F P ^ (2*r))) := by
  simp_rw [cost, majorant_sqrt hr]
  refine stationary_sqrt (H := fun P => F P ^ (2*r)) hs ?_
  intro P
  change 0 ≤ F P ^ (2*r)
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem cost_mean (hs : X.Stationary) (hr : 0 < r)
    (hB : X.expect (fun P => F P ^ (2*r)) ≤ B) :
    X.expect (cost F r) ≤ 1 + 2 * Real.sqrt (3 * B) := by
  calc
    _ ≤ X.expect (fun P => 1 + cost F r P ^ r) := by
      apply Pilot.expect_mono
      intro i _
      let x := cost F r (X.profile i)
      change x ≤ 1 + x ^ r
      rcases le_total x 1 with hx | hx
      · exact hx.trans (le_add_of_nonneg_right (pow_nonneg (cost_nonneg _ _ _) r))
      · have hp := pow_le_pow_right₀ hx (show 1 ≤ r from hr)
        simpa only [pow_one] using hp.trans (le_add_of_nonneg_left zero_le_one)
    _ = 1 + X.expect (fun P => cost F r P ^ r) := by
      rw [Pilot.expect_add, Pilot.expect_const]
    _ ≤ _ := add_le_add (le_refl _) ((cost_moment hs hr F).trans
      (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB (by norm_num))) (by norm_num)))

/-- Stationarity on a finite support bounds every observable along the
full orbit of each positive-mass outcome. -/
theorem bounded_orbit (hs : X.Stationary) (F : Profile → ℝ)
    {i : X.Ω} (hi : i ∈ X.support) (hw : 0 < X.weight i) :
    BddAbove (Set.range (orbit F (X.profile i))) := by
  let U := X.support.image X.profile
  have hmem (s : ℤ) : translate s (X.profile i) ∈ U := by
    let f : Profile → ℝ := fun P => if P ∈ U then 0 else 1
    have hz : X.expect f = 0 := by
      apply sum_eq_zero
      intro j hj
      have hh : X.profile j ∈ U := mem_image.mpr ⟨j, hj, rfl⟩
      simp [f, hh]
    by_contra hu
    have hle : X.weight i * f (translate s (X.profile i)) ≤
        X.expect (fun P => f (translate s P)) := by
      apply single_le_sum _ hi
      intro j hj
      apply mul_nonneg (X.nonneg _ hj)
      simp only [f]
      split <;> norm_num
    rw [hs s f, hz] at hle
    exact (not_lt_of_ge hle) (by simpa [f, hu] using hw)
  exact (U.image F).bddAbove.mono (by
    rintro _ ⟨s, rfl⟩
    exact mem_image.mpr ⟨translate s (X.profile i), hmem s, rfl⟩)

/-- A pointwise criterion on one profile. -/
structure RegularAt (F G : Profile → ℝ) (r : ℕ) (P : Profile) : Prop where
  one : ∀ i, 1 ≤ orbit F P i
  dominates : ∀ i, orbit F P i ≤ orbit G P i
  interval : ∀ a b y : ℤ, y ∈ Icc a b →
    (∑ i ∈ Icc a b, orbit G P i ^ r) ≤ 6 * orbit G P y ^ r * (Icc a b).card

theorem cost_regular (hr : 0 < r) (hF : ∀ P, 1 ≤ F P)
    {P : Profile} (hb : BddAbove (Set.range (orbit F P))) :
    RegularAt F (cost F r) r P := by
  have h0 : ∀ x, 0 ≤ orbit F P x := fun _ => zero_le_one.trans (hF _)
  refine ⟨fun _ => hF _, ?_, ?_⟩
  · rw [cost_orbit]
    exact le_majorant hr h0 hb
  · rw [cost_orbit]
    exact fun _ _ _ hy => regular_at hr h0 hb hy

/-- Stationary majorant theorem, with the expected cost and the
pointwise conclusion on every positive-mass profile. -/
theorem regularize (hs : X.Stationary) (hr : 0 < r) (hF : ∀ P, 1 ≤ F P)
    (hB : X.expect (fun P => F P ^ (2*r)) ≤ B) :
    X.expect (cost F r) ≤ 1 + 2 * Real.sqrt (3 * B) ∧
      ∀ i ∈ X.support, 0 < X.weight i → RegularAt F (cost F r) r (X.profile i) :=
  ⟨cost_mean hs hr hB, fun _ hi hw => cost_regular hr hF (bounded_orbit hs F hi hw)⟩

#print axioms cost_orbit
#print axioms cost_mean
#print axioms bounded_orbit
#print axioms regularize
end PilotRegular
