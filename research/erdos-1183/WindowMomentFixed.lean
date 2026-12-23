import WindowMomentExponents
import CubicLabelHorizon
import StageRawLate

/-!
# The numerical schedule at a fixed step

At each scale use the same horizon, test and trigger stages as the
cubic construction and the simultaneous monitor. The late cap uses
the exact logarithmic extension weight of the step. The main-length
criterion, regular starts, labels, matrix exponents, omissions and
supply classification are supplied by the interval construction.

The scale equalities also allow this schedule to be used after a
recoding of the labels. They imply all stage and prefix comparisons
once the numerical cutoff and extension weight bound are available.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

open Erdos1183.CubicLabel.Supply Real

namespace Schedule

variable {V Q : Type} {d k : ℕ}

/-- The interval chooses the main criterion and all slow data. The
extension exponent D is common to the starts in the interval. -/
def fixed (m : ℕ) (main : Prop) (regular : Fin d → Prop)
    (upper : Fin d → Fin k → V) (label : ℕ → Fin d → Fin k → Q)
    (ρ : ℝ) (hp : 0 < ρ) (B : Fin d → ℝ) (omitted : Fin d → Finset (Fin k))
    (supply : Fin d → Prop) (D : ℕ → ℝ) : Schedule V Q d k where
  regular := regular
  upper := upper
  label := label
  main := main
  H := ⌈(m:ℝ)^(985/1000 : ℝ)⌉₊
  i₀ := StageRaw.triggerEnd m
  i₁ := horizon m
  test := StageRaw.lateStage m
  ρ := ρ
  positive := hp
  u := (m:ℝ)^(0.988:ℝ)
  v := (m:ℝ)^(0.992:ℝ)
  poor := (m:ℝ)^(0.997:ℝ) / 2
  B := B
  late x j := lateCap m j (B x) (D j)
  omitted := omitted
  supply := supply

/-- Numerical data used independently by the monitor and the charge
estimate. Equality of the late cap is required only on its actual
range of use. -/
structure Scales (S : Schedule V Q d k) (m : ℕ) (D : ℕ → ℝ) : Prop where
  H : S.H = ⌈(m:ℝ)^(985/1000 : ℝ)⌉₊
  i₀ : S.i₀ = StageRaw.triggerEnd m
  i₁ : S.i₁ = horizon m
  test : S.test = StageRaw.lateStage m
  u : S.u = (m:ℝ)^(0.988:ℝ)
  v : S.v = (m:ℝ)^(0.992:ℝ)
  poor : S.poor = (m:ℝ)^(0.997:ℝ) / 2
  late : ∀ x, ∀ j, S.i₀ < j → j < S.i₁ →
    S.late x j = lateCap m j (S.B x) (D j)

theorem fixed_scales (m : ℕ) (main : Prop) (regular : Fin d → Prop)
    (upper : Fin d → Fin k → V) (label : ℕ → Fin d → Fin k → Q)
    (ρ : ℝ) (hp : 0 < ρ) (B : Fin d → ℝ) (omitted : Fin d → Finset (Fin k))
    (supply : Fin d → Prop) (D : ℕ → ℝ) :
    (fixed m main regular upper label ρ hp B omitted supply D).Scales m D :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩

namespace Scales

variable {S : Schedule V Q d k} {m j : ℕ} {D : ℕ → ℝ} (hs : S.Scales m D)
include hs

theorem trigger_le (hm : 1 ≤ m) :
    (S.i₀:ℝ) ≤ 0.990 * logb 2 m := by
  rw [hs.i₀]
  exact Nat.floor_le (mul_nonneg (by norm_num)
    (logb_nonneg (by norm_num) (by exact_mod_cast hm)))

theorem stage_le (hm : 1 ≤ m) (hj : j ≤ S.i₁) :
    (j:ℝ) ≤ logb 2 m := by
  rw [hs.i₁] at hj
  exact (Nat.cast_le.mpr hj).trans (horizon_size hm).2.2

theorem star {T : Finset ℕ} (hm : 2 ^ 250 ≤ m)
    (ht : ∀ j, 2 ^ j ≤ m → j ∈ T) :
    S.main → S.i₀ < S.test ∧ S.test ∈ T := by
  intro _
  rw [hs.i₀, hs.test]
  obtain ⟨h₁,h₂,_⟩ := StageRaw.late_stage_bounds hm
  exact ⟨h₁, ht _ h₂⟩

/-- The monitor reads a prefix included in the finite signing
experiment whenever the current scale is present. -/
theorem stages {T : Finset ℕ} (hm : 1 ≤ m) (ht : ∀ j, 2 ^ j ≤ m → j ∈ T)
    (hj : j ≤ S.i₁) : ∀ r ≤ j, r ∈ T := by
  intro r hr
  apply ht
  have h : (2:ℝ) ^ r ≤ (m:ℝ) := by
    rw [hs.i₁] at hj
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hr.trans hj)).trans
      (horizon_size hm).1
  exact_mod_cast h

theorem exponent (x : Fin d) (hm : 1 ≤ m)
    (hroom : 4780 * (m:ℝ)^(0.990:ℝ) ≤ (m:ℝ)^(0.992:ℝ) / 2)
    (hj : j < S.i₁) (hd : D j ≤ 3080 * (2:ℝ)^j) :
    S.incoming m j x + 3 * MonitorExp.r m + D j ≤ S.prefixCap x j :=
  S.prefix_exponent x hm hroom (hs.trigger_le hm) (hs.stage_le hm hj.le) hd
    hs.poor.le hs.v.ge (fun h => (hs.late x j h hj).ge)

theorem late_price (x : Fin d) {C : ℝ} (hm : 1 ≤ m) (hc : 1700 ≤ C)
    (h₀ : S.i₀ < j) (h₁ : j < S.i₁) :
    S.late x j ≤ S.B x + D j + C * (m:ℝ)^(985/1000:ℝ) := by
  rw [hs.late x j h₀ h₁, show (985/1000:ℝ) = 0.985 by norm_num]
  exact lateCap_le hm (hs.stage_le hm h₁.le) hc _ _

#print axioms star
#print axioms stages
#print axioms exponent
#print axioms late_price

end Scales
end Schedule
end WindowMoment
