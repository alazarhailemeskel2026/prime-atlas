import MatrixFreqResidues
import MatrixFreqArc

/-!
# Uniform character bounds on every translated residue class

The first estimate allows an arbitrary frequency. In the small-frequency
regime the same bound with modulus one works for all moduli. The cutoff
and the modulus are parameters of the bound, independent of the origin,
the interval length in its dyadic range, and the residue.
-/

set_option autoImplicit false

namespace MatrixFreq
noncomputable section
open Finset

variable {m d D : ℕ}

def envelope (m D : ℕ) (x : ℝ) : ℝ :=
  decay (4*D/(2:ℝ)^m) (D*x)

theorem envelope_nonneg (m D : ℕ) (x : ℝ) : 0 ≤ envelope m D x :=
  decay_nonneg (by positivity) (D*x)

theorem residue_sum (b : ℕ) (hD : 0 < D) (hd : D ≤ d) (x t : ℝ) :
    ‖∑ j ∈ residue d D b, chi ((t+j)*x)‖ =
      ‖dirichlet (residue d D b).card (D*x)‖ := by
  have he : (∑ j ∈ residue d D b, chi ((t+j)*x)) =
      chi ((t+(b%D:ℕ))*x) * dirichlet (residue d D b).card (D*x) := by
    rw [card_residue b hD hd,residue_eq b hD hd,
      sum_image (step_injective b hD).injOn,dirichlet,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← chi_add]
    congr 1
    push_cast
    ring
  rw [he,norm_mul,chi_norm,one_mul]

/-- A direct finite geometric sum, before dividing by the count. -/
theorem character (b : ℕ) (hD : 0 < D) (hd : D ≤ d) (hm : (2:ℕ)^m ≤ 2*d)
    (x t : ℝ) :
    ‖∑ j ∈ residue d D b, chi ((t+j)*x)‖ ≤
      (residue d D b).card * envelope m D x := by
  let L := (residue d D b).card
  have hlen : (2:ℝ)^m ≤ 4 * (L:ℝ) * D := by
    have h : (2:ℕ)^m ≤ 4 * L * D := by
      rw [mul_assoc]
      exact hm.trans (by have := (residue_size b hD hd).1; dsimp [L]; omega)
    exact_mod_cast h
  rw [residue_sum b hD hd, envelope, decay]
  split
  · rw [mul_one]
    exact dirichlet_bound _ _
  · rename_i ne
    have hpos := lt_of_le_of_ne (distZ_nonneg _) (Ne.symm ne)
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _),mul_one]
    refine le_min (dirichlet_bound _ _) ?_
    rw [← mul_div_assoc,le_div_iff₀ hpos,← mul_div_assoc]
    have h1 : ‖dirichlet L (D*x)‖ * distZ (D*x) ≤ 1 := by
      linarith only [dirichlet_dist L (D*x)]
    apply h1.trans
    rw [le_div_iff₀ (by positivity),one_mul]
    simpa only [L,mul_assoc,mul_left_comm,mul_comm] using hlen

theorem envelope_small (m : ℕ) {x : ℝ} (hD : 0 < D) (hx : D*|x| ≤ (1:ℝ)/2) :
    envelope m D x = envelope m 1 x := by
  have hp : 0 < (D:ℝ) := by exact_mod_cast hD
  have hx' : |x| ≤ (1:ℝ)/2 :=
    (le_mul_of_one_le_left (abs_nonneg _) (show (1:ℝ) ≤ D by exact_mod_cast hD)).trans hx
  have hdx : |(D:ℝ)*x| ≤ 1/2 := by rw [abs_mul,abs_of_pos hp]; exact hx
  simp only [envelope,Nat.cast_one,one_mul,mul_one,decay,distZ_of_half hdx,distZ_of_half hx']
  rw [abs_mul,abs_of_pos hp]
  by_cases hz : |x| = 0
  · simp [hz]
  · rw [if_neg (mul_ne_zero hp.ne' hz),if_neg hz]
    congr 1
    field_simp

theorem character_small (b : ℕ) (hD : 0 < D) (hd : D ≤ d) (hm : (2:ℕ)^m ≤ 2*d)
    (x t : ℝ) (hx : D*|x| ≤ (1:ℝ)/2) :
    ‖∑ j ∈ residue d D b, chi ((t+j)*x)‖ ≤
      (residue d D b).card * envelope m 1 x := by
  rw [← envelope_small m hD hx]
  exact character b hD hd hm x t

#print axioms residue_sum
#print axioms character
#print axioms character_small
end
end MatrixFreq
