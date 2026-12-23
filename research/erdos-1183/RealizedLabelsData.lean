import RealizedLabelsParameters
import RealizedLabelsInput
import IncidenceCanonical
import StageLawPilot

/-!
# A common experiment and window convention

The size of the auxiliary grid and the incidence cost are fixed
before choosing the forcing plan. Every later window uses the same
literal slow and enlarged alphabets. The regularity predicate is
stated on absolute starts, so it also makes sense on the outside
of a window when used in the array tests.
-/

set_option autoImplicit false
open GeoLabel ForcedWord
open PilotTransfer (windowSpan)
open scoped Classical
noncomputable section

namespace RealizedLabels

abbrev Spec {ε : ℝ} (D : Dimensions ε) (A : ℝ) :=
  ForcedWord.Plan D.lower D.α (incidenceRate gridSize) A

variable {ε A : ℝ} {D : Dimensions ε}
  {σ γ : Type} [Fintype σ] {c : Config} {N x m d k : ℕ}

theorem bias_pos (u : Spec D A) : 0 < adjusted u.p u.q :=
  adjusted_pos u.p_pos u.strong.q_pos u.strong.q_half

structure WindowAt (c : Config) (N x m d k : ℕ) : Prop where
  start : c.start ≤ m
  step : AtScale m d
  three : 3 ≤ k
  short : k < 2*c.t m
  inside : x ∈ Finset.range N
  fit : x + windowSpan d k ≤ N
  ordinary : ∀ i < d, c.ordinary m (x+i) d k

theorem WindowAt.le (h : WindowAt c N x m d k) : k ≤ m :=
  StageLaw.Program.short_length h.short

theorem WindowAt.step_le (h : WindowAt c N x m d k) : d ≤ N := by
  have hk := h.three
  have hd : d ≤ k*d := Nat.le_mul_of_pos_left _ (by omega)
  have hf := h.fit
  unfold windowSpan at hf
  omega

theorem WindowAt.scale_lt (h : WindowAt c N x m d k) : m < N := by
  have hpow : m-1 < 2^(m-1) := Nat.lt_two_pow_self
  have hd := h.step.1
  have hn := h.step_le
  omega

variable (S : Schedule) (M : Table σ γ)

def regular (m x d k : ℕ) : Prop :=
  Function.Injective fun i : Fin k => high S M ((m:ℝ)/ratio) (x+i.val*d)

def starts (x m d k : ℕ) (i : Fin d) : Prop := regular S M m (x+i.val) d k

variable (F : Aux (Slow S M))

abbrev tests (u : Spec D A) (c : Config) (N x m d k : ℕ) (supply : Fin d → Prop) :=
  Incidence.canonical S M F N x m d k c (adjusted u.p u.q) (bias_pos u)
    (starts S M x m d k) supply

open Erdos1183.CubicLabel Erdos1183.CubicLabel.Supply

theorem tests_match (u : Spec D A) (w : WindowAt c N x m d k)
    (h : threshold m ≤ (m:ℝ)/ratio) (supply : Fin d → Prop) :
    Matches S M F modulus (fun j => Erdos1183.CubicLabel.mesh (modulus j)) N x m ratio
      (tests S M F u c N x m d k supply) :=
  Incidence.canonical_matches S M F N x m d k c _ (bias_pos u)
    (starts S M x m d k) supply w.step.pos w.fit h (fun _ e => e)

theorem tests_scales (u : Spec D A) (c : Config) (N x m d k : ℕ) (supply : Fin d → Prop) :
    (tests S M F u c N x m d k supply).Scales m (Incidence.extension d) :=
  Incidence.canonical_scales _ _ _ _ _ _ _ _ _ _ _ _ _

#print axioms bias_pos
#print axioms WindowAt.le
#print axioms WindowAt.scale_lt
#print axioms tests_match
#print axioms tests_scales

end RealizedLabels
