import MaskInductionSmall
import MaskInductionSavings

/-!
# Removing marked levels

For each ordinary level its anchor is the rank of the common ideal,
and its largest active weight determines the scale. A local estimate
is an upper bound on the discarded count at one anchor, independent
of the chosen admissible candidate, with a conditional expectation
bound at this same site. We turn this into an interval estimate without
choosing the candidate before the signs.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel
open scoped Classical
noncomputable section

namespace MaskInduction

def center (H : Candidate) (J : Finset H.carrier) :=
  H.rank (A H.carrier J.card)

def largest (H : Candidate) (J : Finset H.carrier) :=
  (U H.carrier J.card).sup H.weight

structure Exceptions where
  ambient : Finset ℤ
  mark : Signs → ℤ → ℕ → Prop
  charge : ℤ → Signs → ℝ

namespace Exceptions

def removed (E : Exceptions) (H : Candidate) (K : ℕ) (w : Signs) :=
  (many H K).filter fun J => E.mark w (center H J) (largest H J)

def kept (E : Exceptions) (H : Candidate) (K : ℕ) (w : Signs) :=
  (many H K).filter fun J => ¬ E.mark w (center H J) (largest H J)

def cost (E : Exceptions) (I : Window) (w : Signs) :=
  ∑ x ∈ I.points, E.charge x w

structure Local (E : Exceptions) (θ : Params) (c : Scale) (I : Window)
    (T : Finset ℤ) (P : Profile) (g : ℤ → ℝ) (b : Bool) : Prop where
  inside : maskSites T I.l I.n ⊆ E.ambient
  positive : ∀ x ∈ I.points, ∀ w, 0 ≤ E.charge x w
  mean : ∀ x ∈ I.points,
    siteMean P E.ambient (E.charge x) ≤ c.C * decay (sigma θ) T.card * g x
  controls : ∀ w (H : Candidate), H.Admissible I.l I.n (masked T b w) →
    ∀ x ∈ I.points,
      (((E.removed H c.K w).filter fun J => center H J = x).card : ℝ) ≤ E.charge x w

variable {E : Exceptions} {θ : Params} {c : Scale} {I : Window} {T : Finset ℤ}
    {P : Profile} {g : ℤ → ℝ} {b : Bool} {w : Signs} {H : Candidate}

theorem split (E : Exceptions) (H : Candidate) (K : ℕ) (w : Signs) :
    (many H K).card = (E.removed H K w).card + (E.kept H K w).card :=
  (filter_card_add_filter_neg_card_eq_card (s := many H K)
    (fun J => E.mark w (center H J) (largest H J))).symm

theorem Local.nonneg (h : E.Local θ c I T P g b) (w : Signs) : 0 ≤ E.cost I w :=
  sum_nonneg fun x hx => h.positive x hx w

theorem Local.pointwise (h : E.Local θ c I T P g b)
    (ha : H.Admissible I.l I.n (masked T b w)) :
    ((E.removed H c.K w).card : ℝ) ≤ E.cost I w := by
  have hmap : (E.removed H c.K w).toSet.MapsTo (center H) I.points := by
    intro J _
    obtain ⟨hl, hu, _⟩ := ha (A H.carrier J.card) A_ideal
    exact Window.mem_points.mpr ⟨hl, hu⟩
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  exact sum_le_sum (h.controls w H ha)

theorem Local.average (h : E.Local θ c I T P g b) :
    siteMean P E.ambient (E.cost I) ≤
      c.C * decay (sigma θ) T.card * I.weight g := by
  unfold cost Window.weight
  rw [siteMean_sum, mul_sum]
  exact sum_le_sum h.mean

end Exceptions
#print axioms Exceptions.Local.pointwise
#print axioms Exceptions.Local.average
end MaskInduction
