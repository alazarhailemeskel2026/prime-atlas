import MatrixFreqAsymptotic
import MatrixFreqScalar
import MatrixFreqCatalog

/-!
# Cost of a single scale

At small scales all moduli contribute. At large scales the common
small-frequency estimate costs just one term. The suffix bounds are
arranged so that the remaining exponent after all charges is at most
-(m-l)/3.
-/

set_option autoImplicit false

namespace MatrixFreq
noncomputable section

def maxD (m l U : ℕ) : ℕ := if m ≤ 2*(m-l) then U else 1

theorem maxD_cap {m l U : ℕ} (hU : (U:ℝ) ≤ (2:ℝ)^((m:ℝ)/100)) :
    (maxD m l U:ℝ) ≤ (2:ℝ)^(((m-l:ℕ):ℝ)/50) := by
  rw [maxD]
  split
  · rename_i h
    have hm : (m:ℝ) ≤ 2*((m-l:ℕ):ℝ) := by exact_mod_cast h
    exact hU.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  · rw [Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by positivity)

theorem bound_nonneg (m D : ℕ) {W : ℝ} (hw : 0 ≤ W) : 0 ≤ bound m D W := by
  unfold bound
  positivity

theorem bound_mono (m : ℕ) {D P : ℕ} (h : D ≤ P) (W : ℝ) :
    bound m D W ≤ bound m P W := by
  unfold bound
  gcongr

private theorem inner_width (l P Q : ℕ) (v : ℝ) (hv : 0 ≤ v)
    (hp : (P:ℝ) ≤ (2:ℝ)^(v/50)) (hq : (Q:ℝ) ≤ (2:ℝ)^(v/40)) :
    (P:ℝ) + 2 * ((2:ℝ)^l * Q) ≤ 3 * (2:ℝ)^((l:ℝ)+v/40) := by
  have h₁ : (P:ℝ) ≤ (2:ℝ)^((l:ℝ)+v/40) :=
    hp.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(Nat.cast_nonneg l : (0:ℝ) ≤ l)]))
  have h₂ : (2:ℝ)^l * Q ≤ (2:ℝ)^((l:ℝ)+v/40) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  linarith only [h₁,h₂]

def charge (m l U : ℕ) (W : ℝ) : ℝ :=
  let v := ((m-l:ℕ):ℝ)
  (maxD m l U:ℝ) *
    ((2:ℝ)^(v/10) * ((2:ℝ)^(v/20) * bound m (maxD m l U) W / (2:ℝ)^(-v/3)))

theorem charge_le_layer {m l U Q : ℕ} (hl : l ≤ m)
    (hU : (U:ℝ) ≤ (2:ℝ)^((m:ℝ)/100))
    (hq : (Q:ℝ) ≤ (2:ℝ)^(((m-l:ℕ):ℝ)/40)) :
    charge m l U ((2:ℝ)^l * Q) ≤ layer m l := by
  let v := ((m-l:ℕ):ℝ)
  have hv : 0 ≤ v := by unfold v; positivity
  have he : v = (m:ℝ) - l := Nat.cast_sub hl
  have hp : (maxD m l U:ℝ) ≤ (2:ℝ)^(v/50) := maxD_cap hU
  have hw := inner_width l (maxD m l U) Q v hv hp hq
  have hb : bound m (maxD m l U) ((2:ℝ)^l * Q) ≤
      (8+16*(m:ℝ)) * (3 * (2:ℝ)^((l:ℝ)+v/40)) / (2:ℝ)^m :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)
  have ht : 0 < (2:ℝ) := by norm_num
  have hz := bound_nonneg m (maxD m l U) (show (0:ℝ) ≤ 2^l * Q by positivity)
  calc
    _ ≤ (2:ℝ)^(v/50) * ((2:ℝ)^(v/10) * ((2:ℝ)^(v/20) *
          ((8+16*(m:ℝ)) * (3 * (2:ℝ)^((l:ℝ)+v/40)) / (2:ℝ)^m) / (2:ℝ)^(-v/3))) := by
      unfold charge
      exact mul_le_mul hp
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)) (by positivity))
        (by positivity) (by positivity)
    _ = (24+48*(m:ℝ)) * (2:ℝ)^(v/50 + v/10 + v/20 + ((l:ℝ)+v/40) - (m:ℝ) - (-v/3)) := by
      simp only [Real.rpow_add ht, Real.rpow_sub ht, Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show
        v/50 + v/10 + v/20 + ((l:ℝ)+v/40) - (m:ℝ) - (-v/3) ≤ -v/3 by linarith only [he,hv]))
      (by positivity)

#print axioms charge_le_layer
end
end MatrixFreq