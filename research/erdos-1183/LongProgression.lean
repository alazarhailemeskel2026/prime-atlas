import LongProgressionBox
import LongProgressionAverage

/-!
# Arbitrary-length masks containing a specified progression

The theorem applies in a finite pilot box, with explicit hypotheses
for the single-center service and the moderate-length estimate.
Strong induction on the window length handles all shorter masks on
the full ambient set. Neither a progression induction hypothesis nor
a terminal charge estimate is required as external input.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction PilotRegular
open scoped Classical
noncomputable section
namespace LongProgression

variable {S : DefectSystem} {Λ : Finset ℕ} {c ν C₀ : ℝ}
    {P : Profile} {n m M j₀ d₀ : ℕ} {s : Scale} {G : Profile → ℝ}

theorem Box.progressions (h : Box S Λ c ν P n j₀ d₀ m M)
    (hK : Ready S.θ s.K) (hg : RegularAt (S.weight Λ) G (r₀ S.θ) P)
    (hm : Moderate S Λ P s.K d₀ C₀ (orbit G P)) (hc₀ : 0 ≤ C₀)
    (hc : LongProgression.cost (S.coefficient j₀) C₀ ≤ s.C) :
    Progressions S.θ s (sites 0 (n+1)) P (orbit G P) S.b := by
  suffices hh : ∀ r, ∀ I : Window, I.n = r → ∀ T, I.valid (sites 0 (n+1)) T →
      ∀ k ≥ s.K, ∀ a d, Run T k a d → d ≤ I.n →
        I.mean P T S.b ≤ s.C * progCost S.θ k T.card * (I.move a).weight (orbit G P)
      from fun I => hh I.n I rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro I he T hi k hk a d ht hd
    have hk' : 0 < k := (by decide : 0 < 2).trans_le (hK.large.trans hk)
    obtain ⟨hi',hb,hs,hr⟩ := LongProgression.radius hi h.radius ht hk' hd
    rcases le_or_gt I.n ((max d₀ d)^41) with hn | hn
    · exact short_bound (hm.enlarge ((cost_ge _ hc₀).trans hc) hg.one_le)
        ht hk hd hn hb hs hr
    have hprior : Prior S.θ s.K s.C (sites 0 (n+1)) P (orbit G P) S.b I := by
      intro J hj
      exact ih J.n (hj.trans_eq he) J rfl
    exact LongProgression.average hK hi (h.large d) hn ht hk hm hc₀ hc h.profile
      hb hs hr hg hprior (h.rows hi' ht hk' hs)

#print axioms Box.progressions
end LongProgression
