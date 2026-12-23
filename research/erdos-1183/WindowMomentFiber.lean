import WindowMomentLaw

/-!
# Conditional estimates from finite sampling kernels

For each incoming history, a kernel gives a finite law for the next
draw. A full random outcome may also encode arbitrary future decisions.
To integrate a function of the incoming history and the next draw, it
suffices that summing over these continuations gives the kernel mass
at each draw. This statement includes uniform sampling from a different
finite set at each history, as in the stage and sentinel laws. It needs
no conditional distribution on a history of mass zero.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

namespace Law

variable {Ω H Y : Type} {μ : Law Ω} {h : Ω → H} {f g r : Ω → ℝ}

/-- Transitivity of inequalities on fibers. -/
theorem GivenLE.trans (h₁ : μ.GivenLE h f g) (h₂ : μ.GivenLE h g r) :
    μ.GivenLE h f r :=
  fun w hw => (h₁ w hw).trans (h₂ w hw)

theorem GivenLE.of_le (h₁ : ∀ w ∈ μ.support, f w ≤ g w) : μ.GivenLE h f g := by
  intro w _
  apply sum_le_sum
  intro v hv
  have hmem := (mem_filter.mp hv).1
  exact mul_le_mul_of_nonneg_left (h₁ v hmem) (μ.nonneg v hmem)

theorem GivenLE.mul_const (h₁ : μ.GivenLE h f g) {a : ℝ} (ha : 0 ≤ a) :
    μ.GivenLE h (fun w => f w * a) (fun w => g w * a) :=
  h₁.mul_right (u := fun _ => a) (fun _ _ _ _ _ => rfl) (fun _ _ => ha)

/-- All outcomes with a specified incoming history. -/
def fiber (μ : Law Ω) (h : Ω → H) (u : H) : Finset Ω :=
  μ.support.filter fun w => h w = u

/-- A condition on the weights alone for a sampling step. The draws
are read from the full outcomes by y. The next law depends on h. -/
structure Follows (μ : Law Ω) (h : Ω → H) (y : Ω → Y) (κ : H → Law Y) : Prop where
  mem : ∀ w ∈ μ.support, y w ∈ (κ (h w)).support
  mass : ∀ u, ∀ a ∈ (κ u).support,
    (∑ v ∈ μ.fiber h u with y v = a, μ.weight v) =
      (∑ v ∈ μ.fiber h u, μ.weight v) * (κ u).weight a

variable {y : Ω → Y} {κ : H → Law Y}

theorem Follows.sum (hy : μ.Follows h y κ) (u : H) (F : H → Y → ℝ) :
    (∑ v ∈ μ.fiber h u, μ.weight v * F (h v) (y v)) =
      (∑ v ∈ μ.fiber h u, μ.weight v) * (κ u).expect (F u) := by
  have hm : ∀ v ∈ μ.fiber h u, y v ∈ (κ u).support := by
    intro v hv
    obtain ⟨hv', e⟩ := mem_filter.mp hv
    exact e ▸ hy.mem v hv'
  rw [← sum_fiberwise_of_maps_to hm, expect, mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [← mul_assoc, ← hy.mass u a ha, sum_mul]
  apply sum_congr rfl
  intro v hv
  obtain ⟨hv', hvy⟩ := mem_filter.mp hv
  rw [(mem_filter.mp hv').2, hvy]

/-- An estimate for a single sampling kernel supplies the comparison
used by reverse integration. An arbitrary realization of the random
quantity f can be used if it is majorized by F at this draw. -/
theorem Follows.given (hy : μ.Follows h y κ) (F : H → Y → ℝ)
    (hf : ∀ w ∈ μ.support, f w ≤ F (h w) (y w))
    (hg : μ.Observed h g)
    (hm : ∀ w ∈ μ.support, (κ (h w)).expect (F (h w)) ≤ g w) :
    μ.GivenLE h f g := by
  refine (GivenLE.of_le (h := h) hf).trans ?_
  intro w hw
  change (∑ v ∈ μ.fiber h (h w), μ.weight v * F (h v) (y v)) ≤
    ∑ v ∈ μ.fiber h (h w), μ.weight v * g v
  rw [hy.sum]
  have hn : 0 ≤ ∑ v ∈ μ.fiber h (h w), μ.weight v :=
    sum_nonneg fun v hv => μ.nonneg v (mem_filter.mp hv).1
  refine (mul_le_mul_of_nonneg_left (hm w hw) hn).trans_eq ?_
  rw [sum_mul]
  apply sum_congr rfl
  intro v hv
  obtain ⟨hv', he⟩ := mem_filter.mp hv
  rw [hg w hw v hv' he]

/-- Uniform kernel on a nonempty set of configurations. -/
def uniform (U : Finset Y) (hu : U.Nonempty) : Law Y where
  support := U
  weight _ := (U.card : ℝ)⁻¹
  nonneg _ _ := by positivity
  total := by
    have hp : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hu)
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hp.ne']

theorem expect_uniform (U : Finset Y) (hu : U.Nonempty) (F : Y → ℝ) :
    (uniform U hu).expect F = (∑ a ∈ U, F a) / U.card := by
  change (∑ a ∈ U, (U.card : ℝ)⁻¹ * F a) = _
  rw [← mul_sum, inv_mul_eq_div]

#print axioms Follows.sum
#print axioms Follows.given
#print axioms expect_uniform

end Law
end WindowMoment
