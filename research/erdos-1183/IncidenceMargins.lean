import IncidenceScale
import IncidenceBudget

/-!
# Comparing the stage caps with pair and triple savings

The pilot and prefix values here are the concrete inequalities used in
the window argument. A single scale condition suffices for all lengths,
matrix classes, stages and earlier lists. D and M are the cumulative
logarithmic extension weight and three-site mass, respectively.
-/

set_option autoImplicit false
open Real
noncomputable section

namespace Incidence
open WindowMoment

variable {V Q : Type} {d k i m : ℕ} {a C : ℝ} {M D : ℕ → ℝ}
    {S : Schedule V Q d k}

/-- Parameters used to pay deterministic charges. The error ceiling
C m^0.985 also covers logarithmic factors in the monitor exponent. -/
structure Values (S : Schedule V Q d k) (a C : ℝ) (m : ℕ) (D : ℕ → ℝ) : Prop where
  length : (k:ℝ) ≤ (m:ℝ)/2000
  main : S.main ↔ a*m ≤ k
  boundary : S.i₀ = cutoff m
  threshold : S.H ≤ ⌈(m:ℝ)^(985/1000 : ℝ)⌉₊
  restoration : logb 2 S.ρ⁻¹ ≤ C
  minBits : ∀ x, S.regular x → 2*a*m ≤ S.B x
  omissions : S.main → ∀ x, S.regular x → ((S.omitted x).card:ℝ) ≤ C*(m:ℝ)^(985/1000:ℝ)
  marker : (m:ℝ)^(997/1000:ℝ)/2 ≤ S.poor
  supplied : (m:ℝ)^(988/1000:ℝ) ≤ S.u
  tested : (m:ℝ)^(992/1000:ℝ) ≤ S.v
  late_bound : S.main → ∀ x, S.regular x → ∀ j, S.i₀ < j → j < S.i₁ →
    S.late x j ≤ S.B x + D j + C*(m:ℝ)^(985/1000 : ℝ)

/-- Cubic savings, including the terminal mass that pays a whole drop. -/
structure Savings (m i : ℕ) (D M : ℕ → ℝ) : Prop where
  lower : logb 2 m - 19 < i
  upper : (i:ℝ) ≤ logb 2 m
  horizon : (m:ℝ)/1000 ≤ M i
  gap : ∀ j, 80 ≤ j → j < i →
    D j - M j ≤ -((2:ℝ)^j / (12288 * j))

namespace Values
variable (v : Values S a C m D)
include v

theorem short : k ≤ m^2 := by
  have h : k ≤ m := by
    apply (Nat.cast_le (α := ℝ)).mp
    linarith [v.length,Nat.cast_nonneg (α := ℝ) m]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simpa [hm] using h
  · exact h.trans (by simpa using Nat.pow_le_pow_right hm (by decide : (1:ℕ) ≤ 2))

theorem restore_bits (s : Scale a C m) (hC : 0 ≤ C) :
    logb 2 (S.ρ⁻¹ ^ S.H) ≤ 2*C * (m:ℝ)^(985/1000 : ℝ) := by
  have h₁ := Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)^(985/1000 : ℝ) by positivity)
  have hh : (S.H : ℝ) ≤ 2*(m:ℝ)^(985/1000 : ℝ) := by
    have ht : (S.H:ℝ) ≤ (⌈(m:ℝ)^(985/1000 : ℝ)⌉₊:ℝ) := Nat.cast_le.mpr v.threshold
    linarith [one_le_rpow s.one (by norm_num : (0:ℝ) ≤ 985/1000)]
  rw [logb_pow]
  refine (mul_le_mul_of_nonneg_left v.restoration (Nat.cast_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_right hh hC).trans_eq (by ring)

theorem full (s : Scale a C m) (hC : 0 ≤ C) (hm : S.main)
    (x : Fin d) (hx : S.regular x) :
    erase S x + (eventBits C m + indexBits C m) + C*(m:ℝ)^(985/1000 : ℝ) ≤ total C m := by
  unfold erase
  linarith only [v.restore_bits s hC,v.omissions hm x hx,s.allowance hC]

theorem earlier (s : Scale a C m) (hC : 0 ≤ C) (hm : S.main)
    (x : Fin d) (hx : S.regular x) :
    erase S x + (eventBits C m + indexBits C m) ≤ total C m :=
  (le_add_of_nonneg_right (by positivity : 0 ≤ C*(m:ℝ)^(985/1000 : ℝ))).trans
    (v.full s hC hm x hx)

/-- All seven expensive branches have enough margin, uniformly over
the regular starts and the last triple stage. -/
theorem slack (s : Scale a C m) (hC : 0 ≤ C) (g : Savings m S.i₁ D M) :
    Slack S M (eventBits C m + indexBits C m) := by
  have hs := s.descriptions hC
  refine ⟨by rw [v.boundary]; exact s.cutoff_lt g.lower,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h
    linarith [s.pilot,v.main.mp h,Nat.cast_nonneg (α := ℝ) k]
  · intro h x hx
    have hk := lt_of_not_ge (mt v.main.mpr h)
    linarith [s.pilot,v.minBits x hx]
  · intro h x hx
    linarith [v.earlier s hC h x hx,s.pilot,v.minBits x hx,
      show 0 ≤ total C m by unfold total; positivity]
  · intro h x hx
    linarith [s.horizon,g.horizon,v.length,s.pilot,v.minBits x hx,
      show 0 ≤ total C m by unfold total; positivity]
  · intro h x hx
    have h₁ := rpow_le_rpow_of_exponent_le s.one
      (by norm_num : (988/1000:ℝ) ≤ 997/1000)
    linarith [s.early,v.earlier s hC h x hx,v.marker]
  · intro h x hx
    linarith [s.early,v.earlier s hC h x hx,v.supplied,
      show 0 ≤ (m:ℝ)^(988/1000:ℝ) by positivity]
  · intro h x hx
    have h₁ := rpow_le_rpow_of_exponent_le s.one
      (by norm_num : (988/1000:ℝ) ≤ 992/1000)
    linarith [s.early,v.earlier s hC h x hx,v.tested]
  · intro h x hx j hj hj'
    have hu : cutoff m < j := by rwa [← v.boundary]
    have hi := (Nat.cast_le.mpr hj'.le).trans g.upper
    linarith only [v.full s hC h x hx,v.late_bound h x hx j hj hj',
      g.gap j (s.cutoff_low.trans hu.le) hj',s.late hu hi]

end Values

#print axioms Values.short
#print axioms Values.restore_bits
#print axioms Values.slack
end Incidence
