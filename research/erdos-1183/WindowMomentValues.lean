import WindowMomentFixed
import IncidenceMargins

/-!
# The incidence parameters of the canonical window

The numerical schedule fixes both the powers in the mask payments
and the stage boundary used by the triple estimates. The local
geometric inputs still needed here are the length regime, restoration
rate, lower matrix exponent and the omission count. All other scalar
inequalities in Incidence.Values follow from the schedule.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

namespace Schedule.Scales
variable {V Q : Type} {d k m : ℕ} {S : Schedule V Q d k} {D : ℕ → ℝ} {a C : ℝ}

/-- The scale used for incidence already meets the late-test cutoff. -/
theorem scale_large (s : Incidence.Scale a C m) : 2 ^ 250 ≤ m := by
  have hl : ((250:ℕ):ℝ) ≤ Real.logb 2 m := by
    exact (by norm_num : ((250:ℕ):ℝ) ≤ 4000).trans s.logLarge
  have h := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) s.pos).mp hl
  rw [Real.rpow_natCast] at h
  exact_mod_cast h

/-- No extra scale restriction is needed to absorb the early prefix. -/
theorem room_of_incidence (s : Incidence.Scale a C m) :
    4780 * (m:ℝ)^(0.990:ℝ) ≤ (m:ℝ)^(0.992:ℝ) / 2 := by
  have he := mul_le_mul s.power s.power (by norm_num) (by positivity)
  rw [← Real.rpow_add s.pos] at he
  have h := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg s.pos.le (0.990:ℝ))
  rw [← Real.rpow_add s.pos, show (1/1000:ℝ) + 1/1000 + 0.990 = 0.992 by norm_num] at h
  linarith only [h, Real.rpow_nonneg s.pos.le (0.990:ℝ)]

theorem values (hs : S.Scales m D) (hm : 1 ≤ m) (hC : 1700 ≤ C)
    (hlen : (k:ℝ) ≤ (m:ℝ)/2000) (hmain : S.main ↔ a*m ≤ k)
    (hρ : Real.logb 2 S.ρ⁻¹ ≤ C) (hb : ∀ x, S.regular x → 2*a*m ≤ S.B x)
    (ho : S.main → ∀ x, S.regular x → ((S.omitted x).card:ℝ) ≤ C*(m:ℝ)^(985/1000:ℝ)) :
    Incidence.Values S a C m D where
  length := hlen
  main := hmain
  boundary := by
    rw [hs.i₀, StageRaw.triggerEnd, Incidence.cutoff, show (990/1000:ℝ) = 0.990 by norm_num]
  threshold := hs.H.le
  restoration := hρ
  minBits := hb
  omissions := ho
  marker := by rw [hs.poor, show (997/1000:ℝ) = 0.997 by norm_num]
  supplied := by rw [hs.u, show (988/1000:ℝ) = 0.988 by norm_num]
  tested := by rw [hs.v, show (992/1000:ℝ) = 0.992 by norm_num]
  late_bound := fun _ x _ _ h₀ h₁ => hs.late_price x hm hC h₀ h₁

#print axioms scale_large
#print axioms room_of_incidence
#print axioms values
end Schedule.Scales
end WindowMoment
