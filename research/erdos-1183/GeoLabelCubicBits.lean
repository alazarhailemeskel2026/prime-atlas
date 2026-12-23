import GeoLabelCubic
import GeoLabelRates

/-!
# Cubic letters at one site

The letter at one stage is determined by its first cubic digit and
the site residue, both less than Q. With no prescription at that site
this costs at most twice the sum of the base-two logarithms of the
moduli. The projected four-site estimate uses this bound at each of
the four positions.
-/

set_option autoImplicit false

namespace GeoLabel.Cubics

open MatrixLabel Finset Real Erdos1183.CubicLabel

noncomputable section

variable {α : Type*} {P : α → Prop} {I m : ℕ} (C : Cubics I) (x d : α → ℕ)

def volume : ℝ := ∑ s, logb 2 (C.Q s)

private theorem pair_bits (s : Fin I) (z : ℕ) :
    Bits P (fun a => C.letter x d a z s) (2 * logb 2 (C.Q s)) := by
  let n (a : α) := x a + z * d a
  have hp := Nat.pos_of_ne_zero (C.squarefree s).ne_zero
  have ha : Cost P (fun a => A (C.Q s) (n a)) (C.Q s) :=
    below_bound fun _ _ => Nat.mod_lt _ hp
  have ht : Cost P (fun a => n a % C.Q s) (C.Q s) :=
    below_bound fun _ _ => Nat.mod_lt _ hp
  rw [two_mul]
  apply ((Bits.of_count hp ha).pair (Bits.of_count hp ht)).determines
  intro a _ b _ he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  apply Prod.ext h₁
  change C.R s * (n a % C.Q s) / C.Q s = C.R s * (n b % C.Q s) / C.Q s
  rw [h₂]

theorem letter_bits (z : ℕ) :
    Bits P (fun a => C.letter x d a z) (2 * C.volume) := by
  unfold volume
  rw [mul_sum]
  exact Bits.product (v:=fun a => C.letter x d a z)
    (u:=fun s => 2 * logb 2 (C.Q s)) (fun s => C.pair_bits x d s z)

theorem power_le_projected (hm : 1 ≤ m) (hI : (I:ℝ) ≤ 0.76 * logb 2 m) :
    (2:ℝ)^I ≤ (m:ℝ)^(0.8:ℝ) := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [← rpow_natCast]
  apply (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hI).trans
  rw [mul_comm, rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le h)]
  exact rpow_le_rpow_of_exponent_le h (by norm_num)

theorem projected_bits (hm : 1 ≤ m) (hI : (I:ℝ) ≤ 0.76 * logb 2 m)
    (hv : C.volume ≤ 770 * (2:ℝ)^I) (z : ℕ) :
    Bits P (fun a => C.letter x d a z) (1540 * (m:ℝ)^(0.8:ℝ)) := by
  apply (C.letter_bits x d z).bound
  linarith only [hv, power_le_projected hm hI]

#print axioms letter_bits
#print axioms projected_bits

end
end GeoLabel.Cubics
