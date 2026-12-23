import MatrixLabelRounding

/-!
# Bin units and integer products at a matrix scale

The scalar observation is the left-closed bin of a residue modulo Q.
The congruence and dilation lemmas justify reducing any representative and
clearing a positive gap in the denominator. Row operations are sums on a
finite coordinate set, with no assumptions about primality.
-/

set_option autoImplicit false

namespace MatrixLabel
open Finset
noncomputable section

variable {α σ : Type*} {P Q F r : ℕ}

/-- A real phase in units of Q/F. -/
def units (F Q : ℕ) (a : ℤ) : ℝ := (F : ℝ) / Q * a

def bin (F Q : ℕ) (a : ℤ) : ℤ := ⌊units F Q a⌋ % (F : ℤ)

theorem bin_literal (hF : 0 < F) (Q : ℕ) (a : ℤ) :
    bin F Q a = ⌊(F : ℝ) * Int.fract ((a : ℝ) / Q)⌋ := by
  rw [bin_fract F hF,bin,units]
  ring_nf

theorem bin_congr (F : ℕ) (hQ : 0 < Q) {a b : ℤ} (h : a ≡ b [ZMOD (Q : ℤ)]) :
    bin F Q a = bin F Q b := by
  obtain ⟨t,rfl⟩ := Int.modEq_iff_add_fac.mp h
  have he : units F Q (a + Q*t) = units F Q a + ((F*t : ℤ) : ℝ) := by
    unfold units
    push_cast
    rw [mul_add,← mul_assoc, div_mul_cancel₀ _ (show (Q : ℝ) ≠ 0 by positivity)]
  unfold bin
  rw [he,Int.floor_add_intCast]
  exact Int.modEq_add_fac_self.symm.eq

theorem units_scale (F Q : ℕ) (hr : 0 < r) (a : ℤ) :
    units F (r*Q) (r*a) = units F Q a := by
  unfold units
  push_cast
  have hp : (r : ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_div_div_swap, ← mul_assoc, div_mul_cancel₀ _ hp]

theorem bin_scale (F Q : ℕ) (hr : 0 < r) (a : ℤ) :
    bin F (r*Q) (r*a) = bin F Q a := by
  rw [bin,bin,units_scale _ _ hr]

theorem unit_range (hF : 0 < F) (hQ : 0 < Q) {a : ℤ} (ha : 0 ≤ a ∧ a < Q) :
    0 ≤ ⌊units F Q a⌋ ∧ ⌊units F Q a⌋ < F := by
  have hp : 0 < (F : ℝ) / Q := by positivity
  refine ⟨Int.floor_nonneg.mpr (mul_nonneg hp.le (Int.cast_nonneg.mpr ha.1)), ?_⟩
  rw [Int.floor_lt, Int.cast_natCast, units]
  have h := mul_lt_mul_of_pos_left (show (a : ℝ) < Q by exact_mod_cast ha.2) hp
  rwa [div_mul_cancel₀ _ (show (Q : ℝ) ≠ 0 by positivity)] at h

theorem units_small (hQ : 0 < Q) (hPF : P * F ≤ Q) {a : ℤ} (ha : 0 ≤ a ∧ a < P) :
    |units F Q a| ≤ 1 := by
  rw [units,abs_of_nonneg (mul_nonneg (by positivity) (Int.cast_nonneg.mpr ha.1)),
    div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,mul_comm]
  have hp : (a : ℝ) ≤ P := by exact_mod_cast ha.2.le
  exact le_trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)) (by exact_mod_cast hPF)

theorem reduced_bin (hF : 0 < F) (hQ : 0 < Q) (a : ℤ) :
    bin F Q a = ⌊units F Q (a % (Q : ℤ))⌋ := by
  rw [← bin_congr F hQ (Int.mod_modEq a (Q : ℤ))]
  have hr := unit_range hF hQ (a := a % (Q : ℤ))
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  exact Int.emod_eq_of_lt hr.1 hr.2

/-- Summation respects integral congruences. -/
theorem sum_mod {f g : σ → ℤ} {q : ℤ} (S : Finset σ)
    (h : ∀ i, f i ≡ g i [ZMOD q]) : ∑ i ∈ S, f i ≡ ∑ i ∈ S, g i [ZMOD q] := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha]; exact (h a).add ih

/-- Ordinary integer row product. -/
def dot [Fintype σ] (y x : σ → ℤ) : ℤ := ∑ l, y l * x l

def advance (x h : σ → ℤ) (j : ℤ) : σ → ℤ := fun l => x l + j * h l

def mods (x : σ → ℤ) (q : ℕ) : σ → ℤ := fun l => x l % (q : ℤ)

/-- Product after the known matrix correction has been subtracted off. -/
def phase [Fintype σ] (j D : ℤ) (Y V X H e : σ → ℤ) : ℤ :=
  D + dot (advance Y V j) (fun l => advance X H j l + e l)

variable [Fintype σ]

theorem dot_mod {y y' x x' : σ → ℤ} {q : ℤ}
    (hy : ∀ l, y l ≡ y' l [ZMOD q]) (hx : ∀ l, x l ≡ x' l [ZMOD q]) :
    dot y x ≡ dot y' x' [ZMOD q] :=
  sum_mod _ fun l => (hy l).mul (hx l)

/-- The integer quadratic identity underlying the matrix word count. -/
theorem phase_quad (j D : ℤ) (Y V X H e : σ → ℤ) :
    phase j D Y V X H e =
      D + dot Y X + j * (dot Y H + dot V X) + j^2 * dot V H + dot (advance Y V j) e := by
  unfold phase dot advance
  rw [add_assoc D,add_assoc D,add_assoc D]
  apply congrArg (D + ·)
  simp only [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro l _
  ring

/-- With a repeated x-value the rational part of the slope can be replaced
by known residues of Y and V modulo the gap. -/
theorem phase_repeat (j D : ℤ) (Y V X H e w δ : σ → ℤ)
    (hw : ∀ l, (r : ℤ)*H l = Q*w l + δ l) :
    (r : ℤ) * phase j D Y V X H e ≡
      (r*D + j*Q*dot (advance (mods Y r) (mods V r) j) w) +
      r*dot Y X + j*(r*dot V X) +
      dot (advance Y V j) (fun l => (r : ℤ)*e l + j*δ l)
        [ZMOD ((r : ℤ) * Q)] := by
  have hfull : (r : ℤ) * phase j D Y V X H e =
      (r*D + j*Q*dot (advance Y V j) w) + r*dot Y X + j*(r*dot V X) +
      dot (advance Y V j) (fun l => (r : ℤ)*e l + j*δ l) := by
    unfold phase dot advance
    rw [mul_add,add_assoc ((r : ℤ)*D),add_assoc ((r : ℤ)*D),add_assoc ((r : ℤ)*D)]
    apply congrArg ((r : ℤ)*D + ·)
    simp only [← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro l _
    linear_combination j * (Y l + j * V l) * hw l
  have hrow : dot (advance Y V j) w ≡ dot (advance (mods Y r) (mods V r) j) w
      [ZMOD (r : ℤ)] := by
    apply dot_mod _ (fun _ => Int.ModEq.rfl)
    exact fun l => (Int.mod_modEq _ _).symm.add ((Int.mod_modEq _ _).symm.mul_left j)
  have hmul := (hrow.mul_right' (c := (Q : ℤ))).mul_left j
  rw [hfull]
  apply Int.ModEq.add_right _ (Int.ModEq.add_right _ (Int.ModEq.add_right _
    (Int.ModEq.add_left _ ?_)))
  convert hmul using 1 <;> ring

#print axioms phase_quad
#print axioms phase_repeat
#print axioms bin_congr

end
end MatrixLabel
