import ForcedWordPilot
import WindowMomentFiber

/-!
# Independent sampling and pilot failures

Take any finite law on complete stage histories and any finite sentinel
law whose support satisfies the three tests. Their product is the law
used here, with the whole first coordinate available as a conditioning
message for window moments. For large steps and medium lengths the
failure of a single long test costs only the probability of the stage
exception on the selected halves. The estimates hold at each start,
before any randomization of the origin.
-/

set_option autoImplicit false
open Finset PilotTransfer WindowMoment
open scoped Classical
noncomputable section

namespace ForcedWord

variable {Ω Y L : Type} {c : Config} {N x d k m : ℕ} {s : Ω → Sign}
  {ξ : Y → Effect} {slow : ℕ → L} {p q A ε : ℝ} {θ : Params}
  {μ : Law Ω} {ν : Law Y}

/-- Independent finite laws, with arbitrary weights on both sides. -/
def joint (μ : Law Ω) (ν : Law Y) : Law (Ω × Y) where
  support := μ.support ×ˢ ν.support
  weight w := μ.weight w.1 * ν.weight w.2
  nonneg w hw := mul_nonneg (μ.nonneg _ (mem_product.mp hw).1)
    (ν.nonneg _ (mem_product.mp hw).2)
  total := by simp only [sum_product, ← mul_sum, ν.total, mul_one, μ.total]

theorem joint_expect (μ : Law Ω) (ν : Law Y) (f : Ω × Y → ℝ) :
    (joint μ ν).expect f = μ.expect fun w => ν.expect fun y => f (w,y) := by
  simp only [Law.expect, joint, sum_product, mul_assoc, mul_sum]

theorem given_stages {f g : Ω × Y → ℝ}
    (h : ∀ w ∈ μ.support, ν.expect (fun y => f (w,y)) ≤ ν.expect (fun y => g (w,y))) :
    (joint μ ν).GivenLE Prod.fst f g := by
  intro w _
  have he : ((joint μ ν).support.filter fun v => v.1 = w.1) =
      (μ.support.filter fun v => v = w.1) ×ˢ ν.support := by
    ext z
    simp only [joint, mem_filter, mem_product]
    tauto
  rw [he, sum_product, sum_product]
  apply sum_le_sum
  intro v hv
  simpa only [joint, Law.expect, mul_assoc, mul_sum] using
    mul_le_mul_of_nonneg_left (h v (mem_filter.mp hv).1) (μ.nonneg v (mem_filter.mp hv).1)

def pilot (μ : Law Ω) (ν : Law Y) (s : Ω → Sign) (ξ : Y → Effect) (q : ℝ) : Pilot where
  Ω := Ω × Y
  support := (joint μ ν).support
  weight := (joint μ ν).weight
  profile w := profile q (favored (s w.1) (ξ w.2))
  nonneg := (joint μ ν).nonneg
  total := (joint μ ν).total

theorem pilot_values (μ : Law Ω) (ν : Law Y) (s : Ω → Sign) (ξ : Y → Effect) (θ : Params) :
    TwoValued θ (pilot μ ν s ξ θ.p) :=
  fun _ _ z => profile_values _ _ z

theorem pilot_values_on (N : ℕ) (μ : Law Ω) (ν : Law Y) (s : Ω → Sign)
    (ξ : Y → Effect) (θ : Params) : TwoValuedOn θ N (pilot μ ν s ξ θ.p) :=
  fun w hw z _ _ => pilot_values μ ν s ξ θ w hw z

theorem pilot_event {E : Profile → Prop} {B : Ω → Prop}
    (h : ∀ w ∈ μ.support, ∀ y ∈ ν.support,
      E (profile q (favored (s w) (ξ y))) → B w) :
    (pilot μ ν s ξ q).prob E ≤ μ.prob B := by
  change (joint μ ν).expect (fun v => ind E (profile q (favored (s v.1) (ξ v.2)))) ≤ _
  rw [joint_expect]
  apply Law.mono
  intro w hw
  rw [← ν.const (ind B w)]
  apply Law.mono
  intro y hy
  unfold ind
  split_ifs with he hb hb
  · exact le_rfl
  · exact False.elim (hb (h w hw y hy he))
  · exact zero_le_one
  · exact le_rfl

def Supports (c : Config) (N : ℕ) (slow : ℕ → L) (p : ℝ)
    (ν : Law Y) (ξ : Y → Effect) : Prop :=
  ∀ y ∈ ν.support, Tests c N slow p (ξ y)

namespace Supports

variable (H : Supports c N slow p ν ξ)
include H

theorem long_prob (μ : Law Ω) (s : Ω → Sign) (hp : p^2 ≤ 1) (hq : Strong p θ.p A)
    (hc : Cutoffs c ε θ) (ht : Long ε θ d k) (hfit : Inside N x d k) (b : Bool) :
    (pilot μ ν s ξ θ.p).prob (longFailure A b d k x) ≤
      μ.prob (fun w => ¬Needed c slow (s w) x d k) := by
  exact pilot_event (fun w _ y hy he hn => (H y hy).long hp hq hc ht hfit hn b he)

theorem scaled_prob (μ : Law Ω) (s : Ω → Sign) (hp : p^2 ≤ 1) (hq : Strong p q A)
    (hm : c.start ≤ m) (hd : AtScale m d) (hfit : Inside N x d k)
    (hk : 2*c.t m ≤ k) (b : Bool) :
    (pilot μ ν s ξ q).prob (longFailure A b d k x) ≤
      μ.prob (fun w => k < 2*c.h m ∧ ¬Halves c slow (s w) m x d k) := by
  apply pilot_event
  intro w _ y hy he
  have hn : ¬(k < 2*c.h m → Halves c slow (s w) m x d k) :=
    fun hs => not_lt_of_ge ((H y hy).scaled hp hq hm hd hfit hk hs b) he
  exact _root_.not_imp.mp hn

theorem small_zero (μ : Law Ω) (s : Ω → Sign) (hq : Strong p q A)
    (hd : 0 < d) (hs : d ≤ c.smallLimit) (hfit : Inside N x d k)
    (hk : c.C₀ ≤ k) (b : Bool) :
    (pilot μ ν s ξ q).prob (longFailure A b d k x) = 0 := by
  unfold Pilot.prob Pilot.expect
  apply sum_eq_zero
  intro w hw
  have hb := (H w.2 (mem_product.mp hw).2).small (s w.1) hd hs hfit hk
  have he : ¬longFailure A b d k x ((pilot μ ν s ξ q).profile w) :=
    not_lt_of_ge ((hb.weaken (show p^2/2048 ≤ p^2/1024 by linarith [sq_nonneg p])).ap_le hq b)
  simp only [if_neg he, mul_zero]

theorem window_prob (μ : Law Ω) (s : Ω → Sign) (hp : p^2 ≤ 1) (hq : Strong p θ.p A)
    (hA : 1 ≤ A) (hm : c.start ≤ m) (hd : AtScale m d)
    (hfit : x + windowSpan d k ≤ N) (hk : 2 * c.t m ≤ k) (b : Bool) :
    (pilot μ ν s ξ θ.p).prob (windowFailure θ b d k x) ≤
      μ.prob (fun w => k < 2*c.h m ∧ ¬∀ i < d, Halves c slow (s w) m (x+i) d k) := by
  apply pilot_event
  intro w _ y hy he
  exact _root_.not_imp.mp (fun hs => (H y hy).window hp hq hA hm hd hfit hk hs b he)

end Supports

#print axioms given_stages
#print axioms pilot_values_on
#print axioms Supports.long_prob
#print axioms Supports.scaled_prob
#print axioms Supports.small_zero
#print axioms Supports.window_prob

end ForcedWord
