import WindowMomentFiber
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Composing finite samplers with history messages

A step takes a finite law on the old states, a fresh draw whose law
depends on the old state, and a deterministic update. Different paths
may enter the same new state. The construction adds their weights and
proves both the expectation identity and the support formula.

The fiber arguments prove that retained observations keep their
conditional laws after such a step. The current draw has the desired
conditional law whenever the update records its input message and the
draw. These claims hold even on incoming messages of zero mass.
-/

set_option autoImplicit false
open Finset WindowMoment
open scoped Classical
noncomputable section

namespace StageLaw

variable {Ω Λ Y H X : Type}

/-- A one-step extension, possibly followed by forgetting coordinates. -/
structure Step (μ : Law Ω) (ν : Law Λ) (κ : Ω → Law Y) (update : Ω → Y → Λ) : Prop where
  realize : ∀ z ∈ ν.support, ∃ w ∈ μ.support, ∃ y ∈ (κ w).support, update w y = z
  formula : ∀ f : Λ → ℝ, ν.expect f =
    μ.expect fun w => (κ w).expect fun y => f (update w y)

private def pairs (μ : Law Ω) (κ : Ω → Law Y) : Finset (Σ _ : Ω, Y) :=
  μ.support.sigma fun w => (κ w).support

private def density (μ : Law Ω) (κ : Ω → Law Y) (p : Σ _ : Ω, Y) :=
  μ.weight p.1 * (κ p.1).weight p.2

private def out (update : Ω → Y → Λ) (p : Σ _ : Ω, Y) := update p.1 p.2

private theorem density_total (μ : Law Ω) (κ : Ω → Law Y) :
    (∑ p ∈ pairs μ κ, density μ κ p) = 1 := by
  simp only [pairs, sum_sigma, density, ← mul_sum, Law.total, mul_one]

/-- Push the two successive draws through the update map. -/
def bind (μ : Law Ω) (κ : Ω → Law Y) (update : Ω → Y → Λ) : Law Λ where
  support := (pairs μ κ).image (out update)
  weight z := ∑ p ∈ pairs μ κ with out update p = z, density μ κ p
  nonneg _ _ := by
    apply sum_nonneg
    intro p hp
    obtain ⟨hw, hy⟩ := mem_sigma.mp (mem_filter.mp hp).1
    exact mul_nonneg (μ.nonneg _ hw) ((κ p.1).nonneg _ hy)
  total := by
    have hm : ∀ p ∈ pairs μ κ, out update p ∈ (pairs μ κ).image (out update) :=
      fun _ hp => mem_image_of_mem _ hp
    rw [sum_fiberwise_of_maps_to hm, density_total]

theorem step_bind (μ : Law Ω) (κ : Ω → Law Y) (update : Ω → Y → Λ) :
    Step μ (bind μ κ update) κ update := by
  constructor
  · intro z hz
    obtain ⟨p, hp, he⟩ := mem_image.mp hz
    obtain ⟨hw, hy⟩ := mem_sigma.mp hp
    exact ⟨p.1, hw, p.2, hy, he⟩
  · intro f
    let F := fun p => density μ κ p * f (out update p)
    have hm : ∀ p ∈ pairs μ κ, out update p ∈ (pairs μ κ).image (out update) :=
      fun _ hp => mem_image_of_mem _ hp
    calc
      _ = ∑ p ∈ pairs μ κ, F p := by
        rw [← sum_fiberwise_of_maps_to hm F]
        refine sum_congr rfl fun z _ => ?_
        change (∑ p ∈ pairs μ κ with out update p = z, density μ κ p) * f z = _
        rw [sum_mul]
        refine sum_congr rfl fun p hp => ?_
        simp only [F, (mem_filter.mp hp).2]
      _ = _ := by
        simp only [pairs, sum_sigma, Law.expect, F, density, out, mul_sum, mul_assoc]

/-- A conditional law may be checked by joint event probabilities. -/
theorem follows_iff (μ : Law Ω) (h : Ω → H) (y : Ω → Y) (κ : H → Law Y) :
    μ.Follows h y κ ↔
      (∀ w ∈ μ.support, y w ∈ (κ (h w)).support) ∧
      ∀ u, ∀ a ∈ (κ u).support,
        μ.prob (fun w => h w = u ∧ y w = a) =
        μ.prob (fun w => h w = u) * (κ u).weight a := by
  have base (u : H) :
      μ.prob (fun w => h w = u) = ∑ w ∈ μ.fiber h u, μ.weight w := by
    simp only [Law.prob, Law.expect, ind, Law.fiber, sum_filter, mul_ite, mul_one, mul_zero]
  have pair (u : H) (a : Y) : μ.prob (fun w => h w = u ∧ y w = a) =
      ∑ w ∈ μ.fiber h u with y w = a, μ.weight w := by
    simp only [Law.prob, Law.expect, ind, Law.fiber, filter_filter, sum_filter,
      mul_ite, mul_one, mul_zero]
  simp only [base, pair]
  exact ⟨fun hy => ⟨hy.mem,hy.mass⟩,fun ⟨hm,hh⟩ => ⟨hm,hh⟩⟩

namespace Step

variable {μ : Law Ω} {ν : Law Λ} {κ : Ω → Law Y} {update : Ω → Y → Λ}

/-- An old event has exactly the same probability after extension. -/
theorem prob (S : Step μ ν κ update) {A : Ω → Prop} {B : Λ → Prop}
    (e : ∀ w ∈ μ.support, ∀ z ∈ (κ w).support, B (update w z) ↔ A w) :
    ν.prob B = μ.prob A := by
  unfold Law.prob
  rw [S.formula]
  apply sum_congr rfl
  intro w hw
  apply congrArg (μ.weight w * ·)
  rw [← (κ w).const (ind A w)]
  exact sum_congr rfl fun z hz => by simp [ind, e w hw z hz]

/-- Every earlier sampling condition persists when its two messages
are retained by the updated state. -/
theorem carry (S : Step μ ν κ update)
    {h : Ω → H} {h' : Λ → H} {x : Ω → X} {x' : Λ → X} {π : H → Law X}
    (hx : μ.Follows h x π)
    (hh : ∀ w ∈ μ.support, ∀ z ∈ (κ w).support, h' (update w z) = h w)
    (hy : ∀ w ∈ μ.support, ∀ z ∈ (κ w).support, x' (update w z) = x w) :
    ν.Follows h' x' π := by
  rw [follows_iff] at hx ⊢
  constructor
  · intro u hu
    obtain ⟨w,hw,z,hz,rfl⟩ := S.realize u hu
    rw [hh w hw z hz, hy w hw z hz]
    exact hx.1 w hw
  · intro u a ha
    rw [S.prob (B := fun z => h' z = u ∧ x' z = a) (A := fun w => h w = u ∧ x w = a)
          (fun w hw z hz => by simp only [hh w hw z hz, hy w hw z hz]),
        S.prob (B := fun z => h' z = u) (A := fun w => h w = u) (fun w hw z hz => by simp only [hh w hw z hz])]
    exact hx.2 u a ha

/-- Summing the continuation weights gives exactly the specified
kernel, without dividing by the mass of a history. -/
theorem fresh {h : Ω → H} {h' : Λ → H} {y : Λ → Y} {π : H → Law Y}
    (S : Step μ ν (fun w => π (h w)) update)
    (hh : ∀ w ∈ μ.support, ∀ z ∈ (π (h w)).support, h' (update w z) = h w)
    (hy : ∀ w ∈ μ.support, ∀ z ∈ (π (h w)).support, y (update w z) = z) :
    ν.Follows h' y π := by
  rw [follows_iff]
  constructor
  · intro u hu
    obtain ⟨w,hw,z,hz,rfl⟩ := S.realize u hu
    rw [hh w hw z hz, hy w hw z hz]
    exact hz
  · intro u a ha
    have hb : ν.prob (fun w => h' w = u) = μ.prob (fun w => h w = u) :=
      S.prob fun w hw z hz => by simp only [hh w hw z hz]
    rw [hb]
    unfold Law.prob
    rw [S.formula]
    change (∑ w ∈ μ.support, μ.weight w *
      (π (h w)).expect (fun z => ind (fun v => h' v = u ∧ y v = a) (update w z))) =
      (∑ w ∈ μ.support, μ.weight w * ind (fun w => h w = u) w) * (π u).weight a
    rw [sum_mul]
    apply sum_congr rfl
    intro w hw
    rw [mul_assoc]
    apply congrArg (μ.weight w * ·)
    calc
      _ = ∑ z ∈ (π (h w)).support,
          (π (h w)).weight z * (if h w = u ∧ z = a then 1 else 0) := by
        apply sum_congr rfl
        intro z hz
        simp only [ind, hh w hw z hz, hy w hw z hz]
      _ = _ := by
        by_cases e : h w = u
        · simp [e, ind, mul_ite, ha]
        · simp [e, ind]

end Step

#print axioms step_bind
#print axioms Step.carry
#print axioms Step.fresh
end StageLaw
