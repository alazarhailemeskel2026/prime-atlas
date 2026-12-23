import MatrixFreqCharacter
import MatrixFreqUniform

/-!
# Conditional expectation of a circle-character bound

One normalized frequency index is uniform on Fin N. The normalized slope A
before multiplying by the modulus has magnitude between 1/W and 1. We use
only N ≥ 2^m. The scale W is 2^l Q_l for a first active index l.
-/

set_option autoImplicit false

namespace MatrixFreq
noncomputable section
open Finset

def bound (m D : ℕ) (W : ℝ) : ℝ :=
  (8 + 16 * (m:ℝ)) * (D + 2 * W) / (2:ℝ)^m

variable {N m D : ℕ}

private theorem term_small {A W : ℝ} (hA : 0 < |A|) (hD : 0 < D)
    (hw : 1 ≤ |A| * W) :
    (|D*A|+2) * 4 * (4*D / (2:ℝ)^m) * N / |D*A| ≤
      16 * (D + 2*W) / (2:ℝ)^m * N := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  rw [abs_mul,abs_of_pos hd]
  have i : 1 / |A| ≤ W := (div_le_iff₀' hA).mpr hw
  calc
    _ = 16 * (D + 2 * (1 / |A|)) / (2:ℝ)^m * N := by field_simp; ring
    _ ≤ _ := by gcongr

private theorem discrete_loss (hN : (2:ℕ)^m ≤ N) {A W : ℝ}
    (hA : |A| ≤ 1) (hw : 1 ≤ W) :
    N / ((2:ℝ)^m) + 2*(|D*A|+2) ≤
      8 * (D + 2*W) / (2:ℝ)^m * N := by
  have hN' : (2:ℝ)^m ≤ N := by exact_mod_cast hN
  have hu : |(D:ℝ)*A| ≤ D := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ D)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hA
  have hv : 1 ≤ (N:ℝ) / 2^m := (one_le_div (by positivity)).mpr hN'
  calc
    _ ≤ N/(2:ℝ)^m + 2*(|D*A|+2) * ((N:ℝ)/2^m) :=
      add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hv)
    _ = (1 + 2*(|D*A|+2)) * ((N:ℝ)/2^m) := by ring
    _ ≤ 8 * (D + 2*W) * ((N:ℝ)/2^m) :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg ((D:ℝ)*A)]) (by positivity)
    _ = _ := by ring

theorem envelope_grid (a : ℝ) {A W : ℝ} (hD : 0 < D) (hN : (2:ℕ)^m ≤ N)
    (hA : |A| ≤ 1) (hW : 0 < W) (hw : 1 ≤ |A| * W) :
    (∑ i : Fin N, envelope m D (grid a A i)) ≤ bound m D W * N := by
  have ha : 0 < |A| := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hw) hW.le
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hx : 0 < |(D:ℝ)*A| := by rw [abs_mul,abs_of_pos hd]; exact mul_pos hd ha
  have hi : 1 ≤ W := hw.trans (mul_le_of_le_one_left hW.le hA)
  have hg (i : Fin N) :
      envelope m D (grid a A i) =
      decay (4*D/(2:ℝ)^m) (grid (D*a) (D*A) i) := by
    unfold envelope grid
    congr 1
    ring
  simp_rw [hg]
  apply (decay_sum N m ((D:ℝ)*a) (b:=4*D/(2:ℝ)^m) hx (by positivity)).trans
  apply (add_le_add (discrete_loss (D:=D) hN hA hi)
    (mul_le_mul_of_nonneg_left (term_small (m:=m) (N:=N) ha hD hw) (Nat.cast_nonneg _))).trans
  exact le_of_eq (by unfold bound; ring)

theorem envelope_total {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (p : ι) (q : κ) (f : Space ι κ N → ℝ)
    {A W : ℝ} (hD : 0 < D) (hN : (2:ℕ)^m ≤ N)
    (hA : |A| ≤ 1) (hW : 0 < W) (hw : 1 ≤ |A| * W)
    (h : ∀ w, ∃ a, ∀ i : Fin N, f (renew p q w i) = grid a A i) :
    (∑ w, envelope m D (f w)) ≤ bound m D W * Fintype.card (Space ι κ N) := by
  apply conditional_sum p q (fun z => envelope m D (f z)) (lt_of_lt_of_le (by positivity) hN)
  intro w
  obtain ⟨a,ha⟩ := h w
  simp_rw [ha]
  exact envelope_grid a hD hN hA hW hw

#print axioms envelope_grid
#print axioms envelope_total
end
end MatrixFreq
