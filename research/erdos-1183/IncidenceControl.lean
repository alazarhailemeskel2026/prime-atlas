import IncidenceDraw
import IncidenceActual

/-!
# Substitution of the finite matrix draw

Use the same draw, scales, mark rule and step for the matrix
observations in the realized labels and for PairControl. The support
can be any subset of the current regular class, and all rates keep
the original denominator d.
-/

set_option autoImplicit false
open Finset Real
open scoped Classical
noncomputable section

namespace Incidence
open MarkerReal ForcedWord.Band
variable {σ γ V Q : Type} [Fintype σ] {m d k x₀ L s N : ℕ} {a c C K : ℝ}
    {W : WindowMoment.Schedule V Q d k} {p : ForcedWord.Config}
    {hL : 0 < L} {G : MatrixLabel.Schedule s c}
    {w : Fin L → MatrixProb.Draw σ (Fin N)}
    {mark : ℕ → ℕ → (σ → ℤ) → (σ → ℤ) → γ}

theorem main_length (p : ForcedWord.Config) (hk : k < 2 * p.t m) : k ≤ p.h m := by
  have h₁ : (k:ℝ) < 2*(p.t m:ℝ) := by exact_mod_cast hk
  have h₂ : (k:ℝ) ≤ m := by
    linarith only [h₁,p.t_le m,mul_le_mul_of_nonneg_right p.α_le (Nat.cast_nonneg m)]
  exact (Nat.cast_le.mp h₂).trans (Nat.le_mul_of_pos_left m (by have := p.B_large; omega))

theorem control
    (u : Uses W (table hL G w mark) p m x₀)
    (z : Incidence.Scale a C m) (hC : 0 ≤ C) (hK : 2*K ≤ C)
    (hshift : (p.shift:ℝ) ≤ C) (hB : (p.B:ℝ) ≤ C)
    (hσ : Fintype.card σ = s) (hm : m < L) (hd : ForcedWord.AtScale m d)
    (hk : k < 2*p.t m) (h : MatrixLabel.PairControl.{0,0} G hL w m K)
    (f : Code) :
    MatrixPairs (table hL G w mark) m x₀ k (u.classes.cell f)
      (B (table hL G w mark) p m f) (C*(m:ℝ)^(9/10:ℝ)) := by
  intro E hE i j hij he
  have hT : p.h m ≤ m^2 := by
    rw [ForcedWord.Config.h,sq]
    exact Nat.mul_le_mul_right m (Nat.cast_le.mp (z.constant_le hB))
  have hs := z.edge hshift
  have h₁ := h (window hd x₀ E) (p.U m) (p.h m) k ((m:ℝ)^(9/10:ℝ))
    (fun j => f j ≠ none) hs.1 hs.2 (main_length p hk) hT z.high.1 z.high.2
    (fun j hj x hx => marks_match u hm hj (hE hx)) i j hij.ne
  have h₂ : ∀ x ∈ E, ∀ y ∈ E, ∀ l ∈ G.prefixRoots m, (m:ℝ)^(9/10:ℝ) ≤ ((l^4:ℕ):ℝ) →
      let X := MatrixLabel.atRoot hL w (start x₀ x) d l
      let Y := MatrixLabel.atRoot hL w (start x₀ y) d l
      X.letter (G.scale l) i.val = Y.letter (G.scale l) i.val ∧
      X.letter (G.scale l) j.val = Y.letter (G.scale l) j.val := by
    intro x hx y hy l hl hu
    have h₃ := G.prefixRoots_iff.mp hl
    exact table_letters (h₃.2.trans_lt hm) (he x hx y hy l h₃.1 hu)
  intro D hD hD' r hr
  have h₄ := h₁ h₂ D hD hD' r hr
  rw [cost_agrees hL G w mark hσ p m f] at h₄
  refine h₄.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact rpow_le_rpow_of_exponent_le (by norm_num)
    (add_le_add le_rfl (z.projection_cost hC hK))

#print axioms main_length
#print axioms control
end Incidence
