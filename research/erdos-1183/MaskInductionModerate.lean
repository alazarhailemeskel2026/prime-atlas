import MaskInductionSites

/-!
# Interface of the moderate progression estimate

Both the reference-weighted bound and its clean version apply on
the finite pilot box. The clean part immediately gives the input
needed for the padded mask windows.
-/

set_option autoImplicit false
open Finset PilotTransfer
open scoped Classical
noncomputable section

namespace MaskInduction

/-- The remaining range of the moderate estimate after charging the
bounded, small-weight and nonclean cases. -/
def CleanLarge (A : DefectSystem) (Λ : Finset ℕ) (P : Profile) (K d₀ : ℕ) (C : ℝ) : Prop :=
  ∀ (T : Finset ℤ) (a : ℤ) (d k : ℕ) (I : Window),
    Run T k a d → K ≤ k → d₀ < d → 0 < I.n → I.n ≤ d^41 →
    I.n ≤ 2*A.R+1 → apSpan d k ≤ 2*A.R+1 → d^100 ≤ A.R →
    (d:ℝ)^(-0.001:ℝ) < progCost A.θ k T.card → A.CleanOn Λ d (I.l+a) I.n P →
    I.mean P T A.b ≤ C * progCost A.θ k T.card * stepLoss d I.n * I.n

def Moderate (A : DefectSystem) (Λ : Finset ℕ) (P : Profile) (K d₀ : ℕ) (C : ℝ)
    (g : ℤ → ℝ) : Prop :=
  ∀ (T : Finset ℤ) (a : ℤ) (d k : ℕ) (I : Window),
    Run T k a d → K ≤ k → 0 < I.n → I.n ≤ (max d₀ d)^41 →
    I.n ≤ 2*A.R+1 → apSpan d k ≤ 2*A.R+1 → d^100 ≤ A.R →
    I.mean P T A.b ≤ C * progCost A.θ k T.card * stepLoss d I.n * (I.move a).weight g ∧
      (A.CleanOn Λ d (I.l+a) I.n P →
        I.mean P T A.b ≤ C * progCost A.θ k T.card * stepLoss d I.n * I.n)

variable {A : DefectSystem} {Λ : Finset ℕ} {P : Profile} {K d₀ : ℕ} {C : ℝ}
    {g : ℤ → ℝ}

theorem Moderate.clean (h : Moderate A Λ P K d₀ C g) :
    CleanProgressions A Λ P K C := by
  intro T a d k I hr hK hn hl hb hs hbox
  exact (h T a d k I hr hK hn
    (hl.trans (Nat.pow_le_pow_left (le_max_right _ _) 41)) hb hs hbox).2

theorem Moderate.enlarge (h : Moderate A Λ P K d₀ C g) {C' : ℝ} (hc : C ≤ C')
    (hg : ∀ x, 1 ≤ g x) : Moderate A Λ P K d₀ C' g := by
  intro T a d k I hr hK hn hl hb hs hbox
  obtain ⟨h₁,h₂⟩ := h T a d k I hr hK hn hl hb hs hbox
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (show 0 ≤ progCost A.θ k T.card by
      unfold progCost; positivity)) (stepLoss_pos d I.n).le
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right h₃ (Window.weight_nonneg hg _)),
    fun hclean => (h₂ hclean).trans (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg _))⟩

#print axioms Moderate.clean
#print axioms Moderate.enlarge
end MaskInduction
