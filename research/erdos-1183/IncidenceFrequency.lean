import IncidenceMatches
import IncidenceScale
import IncidenceBudget
import SentinelGridClasses

/-!
# Substitution of collision fibers into the fresh-start budget

Prescribing matches costs at most 18 log₂ m bits, uniformly for words
of length at most m². Only the cubic interpolation overhead depends on
the late stages. The high sentinel event uses a single global bound.
-/

set_option autoImplicit false
open Finset Real
open scoped Classical
noncomputable section

namespace Incidence
open WindowMoment
variable {V Q A : Type} {d k m : ℕ} {a C : ℝ}

theorem match_pow (hm : 0 < m) : (2:ℝ)^matchBits m = (m:ℝ)^(18:ℕ) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [matchBits, show (18:ℝ) = ((18:ℕ) : ℝ) by norm_num,
    ← logb_pow,rpow_logb (by norm_num) (by norm_num) (by positivity)]

theorem match_choices (hm : 2 ≤ m) (hk : k ≤ m^2) :
    2*((k:ℝ)*(((m^2 : ℕ):ℝ)*k))^2 ≤ (2:ℝ)^matchBits m ∧
    ((k:ℝ)*(((m^2 : ℕ):ℝ)*k))^3 ≤ (2:ℝ)^matchBits m := by
  have hp : 0 < m := by omega
  have h : k * (m^2*k) ≤ m^6 := by
    refine (Nat.mul_le_mul hk (Nat.mul_le_mul_left _ hk)).trans_eq ?_
    ring
  have hh : 2 ≤ m^6 := hm.trans (by simpa using Nat.pow_le_pow_right hp (by decide : (1:ℕ) ≤ 6))
  have h₂ : 2 * (k * (m^2*k))^2 ≤ m^18 := by
    refine (Nat.mul_le_mul hh (Nat.pow_le_pow_left h 2)).trans_eq ?_
    ring
  have h₃ : (k * (m^2*k))^3 ≤ m^18 := by
    refine (Nat.pow_le_pow_left h 3).trans_eq ?_
    ring
  rw [match_pow hp]
  exact ⟨by exact_mod_cast h₂,by exact_mod_cast h₃⟩

theorem index_count {r n : ℕ} (s : Scale a C m) (hC : 0 ≤ C)
    (hr : (r:ℝ) ≤ (2 : ℝ)^(C * (m:ℝ)^(9/10:ℝ))) (hn : (n:ℝ) ≤ logb 2 m) :
    (1:ℝ) + r*((n:ℝ)+1) ≤ (2:ℝ)^indexBits C m := by
  have hp := s.pos
  have h₁ : 1 ≤ (2 : ℝ)^(C * (m:ℝ)^(9/10:ℝ)) :=
    one_le_rpow (by norm_num) (by positivity)
  have h₂ : logb 2 (m:ℝ) ≤ m := by
    rw [logb_le_iff_le_rpow (by norm_num) hp,rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self : m<2^m).le
  rw [indexBits,rpow_add (by norm_num : (0:ℝ)<2),rpow_add (by norm_num : (0:ℝ)<2),
    rpow_logb (by norm_num) (by norm_num) hp,
    show (2:ℝ)^(2:ℝ) = 4 by norm_num]
  have h₃ := mul_le_mul_of_nonneg_left (show (n:ℝ)+2 ≤ (m:ℝ)*4 by linarith [s.one])
    (by positivity : 0 ≤ (2 : ℝ)^(C * (m:ℝ)^(9/10:ℝ)))
  linarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (n:ℝ)+1 by positivity)]

namespace Boxes
variable {S : Schedule V Q d k} (B : Boxes S A)

/-- Site frequencies before summing over prescriptions. The letter
at zero and the upper sentinel class may belong to different alphabets. -/
structure Inputs (m : ℕ) (C : ℝ) (M : ℕ → ℝ) : Prop where
  high : S.main → SentinelGrid.FrequentBound S.regular S.upper m S.H
  upper : ∀ u ∈ B.all, Fibers 2 S.upper (B.cell u)
    (d * (2:ℝ)^(-B.bits u + C*(m:ℝ)^(9/10:ℝ)))
  zero : ∀ u ∈ B.all, Fibers 2 (S.label 0) (B.cell u)
    (d * (2:ℝ)^(-B.bits u + C*(m:ℝ)^(9/10:ℝ)))
  late : ∀ u ∈ B.all, ∀ j, S.i₀ < j → j ≤ S.i₁ → Fibers 3 (S.label j) (B.cell u)
    (d * (2:ℝ)^(-B.bits u - M j + C*(m:ℝ)^(9/10:ℝ) + 55*(logb 2 m)^2))

variable {B} {M : ℕ → ℝ}

private theorem pay {x y z e : ℝ} (h : x ≤ (2 : ℝ)^e) (hs : e+y ≤ -z) (d : ℕ) :
    x * (d * (2:ℝ)^y) ≤ d * (2:ℝ)^(-z) := by
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^y)).trans ?_
  rw [← rpow_add (by norm_num : (0:ℝ)<2)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) hs

theorem Inputs.rates (h : B.Inputs m C M) (hm : 2 ≤ m) (hk : k ≤ m^2) :
    B.Rates M (eventBits C m) (m^2) := by
  obtain ⟨h₂,h₃⟩ := match_choices hm hk
  refine ⟨fun hmain => (h.high hmain).marks, ?_, ?_⟩
  · intro u hu p i
    have he : ((B.cell u).filter fun x => S.pair (Function.update p i x) i) =
        ((B.cell u).filter fun x => 2 ≤ count S.upper p i x ∨ 2 ≤ count (S.label 0) p i x) := by
      ext x
      rw [mem_filter,mem_filter]
      rfl
    rw [he]
    refine (either_pair (by positivity) (h.upper u hu) (h.zero u hu) p i).trans ?_
    exact pay h₂ (by unfold eventBits; linarith [sq_nonneg (logb 2 m)]) _
  · intro u hu j hj hi p i
    refine (matches_bound (by positivity) (h.late u hu j hj hi) p i).trans ?_
    exact pay h₃ (by unfold eventBits; linarith) _

theorem Inputs.cost (h : B.Inputs m C M) (s : Scale a C m) (hC : 0 ≤ C)
    (hk : k ≤ m^2) (hn : (S.i₁:ℝ) ≤ logb 2 m)
    (hc : (B.all.card:ℝ) ≤ (2:ℝ)^(C*(m:ℝ)^(9/10:ℝ)))
    (hs : Slack S M (eventBits C m + indexBits C m))
    {W : Draw (m^2) (Fin d) → Fin (m^2) → ℝ} (hW : ∀ p i, S.Price p i (W p i)) :
    CostBound W (4 * S.ρ⁻¹ + 1) :=
  B.cost hW (s.event_nonneg hC) (h.rates s.large hk) hs (index_count s hC hc hn)

#print axioms match_choices
#print axioms index_count
#print axioms Inputs.rates
#print axioms Inputs.cost
end Boxes
end Incidence
