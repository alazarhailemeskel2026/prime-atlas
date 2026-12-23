import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Reverse integration for finite histories

For the window moment, an outcome retains both the stage draws and any
auxiliary randomness. The event selecting good arrays can use the entire
stage history and need not be an event of the resulting probability
profile. We compare conditional means by comparing weighted sums on
each history fiber. This also covers fibers of mass zero.

The reverse-product estimate requires each earlier factor to be known
at the current history. It permits history-dependent kernels and
applies without independence between stages.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

variable {Ω H J : Type}

/-- Nonnegative weights on a finite set of outcomes, of total mass one. -/
structure Law (Ω : Type) where
  support : Finset Ω
  weight : Ω → ℝ
  nonneg : ∀ w ∈ support, 0 ≤ weight w
  total : ∑ w ∈ support, weight w = 1

/-- Indicator on the underlying outcomes. -/
def ind (E : Ω → Prop) (w : Ω) : ℝ := if E w then 1 else 0

theorem ind_nonneg (E : Ω → Prop) (w : Ω) : 0 ≤ ind E w := by
  unfold ind
  split <;> norm_num

namespace Law

def expect (μ : Law Ω) (f : Ω → ℝ) : ℝ := ∑ w ∈ μ.support, μ.weight w * f w

def prob (μ : Law Ω) (E : Ω → Prop) : ℝ := μ.expect (ind E)

variable {μ : Law Ω} {f g u : Ω → ℝ} {h : Ω → H}

theorem mono (hfg : ∀ w ∈ μ.support, f w ≤ g w) : μ.expect f ≤ μ.expect g :=
  sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hfg w hw) (μ.nonneg w hw)

theorem const (μ : Law Ω) (c : ℝ) : μ.expect (fun _ => c) = c := by
  unfold expect
  rw [← sum_mul, μ.total, one_mul]

theorem add (μ : Law Ω) (f g : Ω → ℝ) :
    μ.expect (fun w => f w + g w) = μ.expect f + μ.expect g := by
  simp only [expect, mul_add, sum_add_distrib]

theorem scale (μ : Law Ω) (c : ℝ) (f : Ω → ℝ) :
    μ.expect (fun w => c * f w) = c * μ.expect f := by
  unfold expect
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sum_expect (μ : Law Ω) (A : Finset J) (F : J → Ω → ℝ) :
    μ.expect (fun w => ∑ a ∈ A, F a w) = ∑ a ∈ A, μ.expect (F a) := by
  unfold expect
  simp_rw [mul_sum]
  rw [sum_comm]

/-- The observable is determined by the message h. -/
def Observed (μ : Law Ω) (h : Ω → H) (f : Ω → ℝ) : Prop :=
  ∀ w ∈ μ.support, ∀ v ∈ μ.support, h v = h w → f v = f w

theorem observe_prod {T : Finset J} {F : J → Ω → ℝ}
    (ho : ∀ j ∈ T, μ.Observed h (F j)) :
    μ.Observed h (fun w => ∏ j ∈ T, F j w) := by
  intro w hw v hv hvw
  exact prod_congr rfl fun j hj => ho j hj w hw v hv hvw

/-- Conditional comparison on every possible value of the message.
The masses of the fibers cancel from the normalized inequality. -/
def GivenLE (μ : Law Ω) (h : Ω → H) (f g : Ω → ℝ) : Prop :=
  ∀ w ∈ μ.support, (∑ v ∈ μ.support with h v = h w, μ.weight v * f v) ≤
                         ∑ v ∈ μ.support with h v = h w, μ.weight v * g v

theorem GivenLE.total_le (hc : μ.GivenLE h f g) : μ.expect f ≤ μ.expect g := by
  have hm : ∀ w ∈ μ.support, h w ∈ μ.support.image h := fun _ hw => mem_image_of_mem h hw
  unfold expect
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm (fun w => μ.weight w * g w)]
  apply sum_le_sum
  intro y hy
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
  exact hc w hw

theorem GivenLE.mul_right (hc : μ.GivenLE h f g) (hu : μ.Observed h u)
    (hn : ∀ w ∈ μ.support, 0 ≤ u w) :
    μ.GivenLE h (fun w => f w * u w) (fun w => g w * u w) := by
  intro w hw
  have pull (q : Ω → ℝ) :
      (∑ v ∈ μ.support with h v = h w, μ.weight v * (q v * u v)) =
      (∑ v ∈ μ.support with h v = h w, μ.weight v * q v) * u w := by
    rw [sum_mul]
    apply sum_congr rfl
    intro v hv
    obtain ⟨hv', he⟩ := mem_filter.mp hv
    rw [hu w hw v hv' he, mul_assoc]
  rw [pull, pull]
  exact mul_le_mul_of_nonneg_right (hc w hw) (hn w hw)

/-- After conditioning on all stage draws, multiply by the good-event
indicator. The event need only use those draws. -/
theorem GivenLE.on_event (hc : μ.GivenLE h f g)
    {E : Ω → Prop} (ho : μ.Observed h (ind E)) :
    μ.expect (fun w => ind E w * f w) ≤ μ.expect (fun w => ind E w * g w) := by
  simpa only [mul_comm (ind E _)] using
    (hc.mul_right ho (fun w _ => ind_nonneg E w)).total_le

/-- Integrate the last remaining stage at each step. The message
at that stage determines every earlier factor. -/
theorem reverse_product [LinearOrder J] (μ : Law Ω) (T : Finset J)
    (message : J → Ω → H) (factor : J → Ω → ℝ) (bound : J → ℝ)
    (hb : ∀ j ∈ T, 0 ≤ bound j)
    (hn : ∀ j ∈ T, ∀ w ∈ μ.support, 0 ≤ factor j w)
    (hpast : ∀ j ∈ T, ∀ i ∈ T, i < j → μ.Observed (message j) (factor i))
    (hcond : ∀ j ∈ T, μ.GivenLE (message j) (factor j) (fun _ => bound j)) :
    μ.expect (fun w => ∏ j ∈ T, factor j w) ≤ ∏ j ∈ T, bound j := by
  induction T using Finset.induction_on_max with
  | h0 =>
    simp only [prod_empty, const, le_refl]
  | step j S hlt ih =>
    have hj : j ∈ insert j S := mem_insert_self _ _
    have hs : S ⊆ insert j S := subset_insert _ _
    have hno : j ∉ S := fun h => lt_irrefl _ (hlt _ h)
    have hu : μ.Observed (message j) (fun w => ∏ i ∈ S, factor i w) :=
      observe_prod fun i hi => hpast j hj i (hs hi) (hlt i hi)
    have hv : ∀ w ∈ μ.support, 0 ≤ ∏ i ∈ S, factor i w :=
      fun w hw => prod_nonneg fun i hi => hn i (hs hi) w hw
    have key := ((hcond j hj).mul_right hu hv).total_le
    rw [scale] at key
    simp_rw [prod_insert hno]
    exact key.trans (mul_le_mul_of_nonneg_left
      (ih (fun i hi => hb i (hs hi)) (fun i hi => hn i (hs hi))
        (fun i hi k hk => hpast i (hs hi) k (hs hk))
        (fun i hi => hcond i (hs hi))) (hb j hj))

end Law

#print axioms Law.reverse_product
#print axioms Law.GivenLE.on_event

end WindowMoment
