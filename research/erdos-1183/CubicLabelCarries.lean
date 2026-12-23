import CubicLabelDigits

/-!
# Polynomial samples and carries

For natural sites and steps the labels have the exact integer expansions
`A(n+jd) ≡ A(n) + jB + j²C + j³D + carry` and
`T(n+jd) ≡ T(n) + jT(d) + affineCarry`. The two carries are bounded by
`j+j²` and `j`, respectively, without assumptions on the step. Periodicity
of both labels follows at the level of their integer numerators.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel

open Finset

def D (Q d : ℕ) : ℕ := d ^ 3 % Q

def carry (Q d n j : ℕ) : ℕ :=
  (num Q n % Q ^ 2 + j * (lin Q d n % Q ^ 2) + j ^ 2 * (quad Q d n % Q ^ 2)) / Q ^ 2

def affineCarry (Q P d n j : ℕ) : ℕ :=
  (P * n % Q + j * (P * d % Q)) / Q

def row (a b c f j : ℕ) : ℕ := a + j * b + j ^ 2 * c + j ^ 3 * f

variable {Q P d n m j : ℕ}

lemma num_step (Q n d j : ℕ) :
    num Q (n + j * d) =
      num Q n + j * lin Q d n + j ^ 2 * quad Q d n + Q ^ 2 * (j ^ 3 * d ^ 3) := by
  unfold num lin quad
  ring

lemma carry_lt (hQ : 0 < Q) (d n j : ℕ) : carry Q d n j < 1 + j + j ^ 2 := by
  have hh := pow_pos hQ 2
  unfold carry
  rw [Nat.div_lt_iff_lt_mul hh, add_mul, add_mul, one_mul]
  exact add_lt_add_of_lt_of_le
    (add_lt_add_of_lt_of_le (Nat.mod_lt _ hh) (Nat.mul_le_mul_left _ (Nat.mod_lt _ hh).le))
    (Nat.mul_le_mul_left _ (Nat.mod_lt _ hh).le)

lemma affineCarry_lt (hQ : 0 < Q) (P d n j : ℕ) : affineCarry Q P d n j < 1 + j := by
  unfold affineCarry
  rw [Nat.div_lt_iff_lt_mul hQ, add_mul, one_mul]
  exact add_lt_add_of_lt_of_le (Nat.mod_lt _ hQ) (Nat.mul_le_mul_left _ (Nat.mod_lt _ hQ).le)

lemma decompose_num (Q d n j : ℕ) :
    num Q (n + j * d) =
      (num Q n % Q ^ 2 + j * (lin Q d n % Q ^ 2) + j ^ 2 * (quad Q d n % Q ^ 2)) +
      Q ^ 2 * row (num Q n / Q ^ 2) (lin Q d n / Q ^ 2) (quad Q d n / Q ^ 2) (d ^ 3) j := by
  calc
    _ = (num Q n % Q ^ 2 + Q ^ 2 * (num Q n / Q ^ 2)) +
        j * (lin Q d n % Q ^ 2 + Q ^ 2 * (lin Q d n / Q ^ 2)) +
        j ^ 2 * (quad Q d n % Q ^ 2 + Q ^ 2 * (quad Q d n / Q ^ 2)) +
        Q ^ 2 * (j ^ 3 * d ^ 3) := by
      simp only [Nat.mod_add_div, num_step]
    _ = _ := by unfold row; ring

theorem sample_A (hQ : 0 < Q) (n d j : ℕ) :
    A Q (n + j * d) ≡ carry Q d n j + row (A Q n) (B Q d n) (C Q d n) (D Q d) j [MOD Q] := by
  unfold A B C D carry
  rw [decompose_num, Nat.add_mul_div_left _ _ (pow_pos hQ 2)]
  apply (Nat.mod_modEq _ _).trans
  apply Nat.ModEq.add_left
  unfold row
  exact (((Nat.mod_modEq _ _).symm.add ((Nat.mod_modEq _ _).symm.mul_left j)).add
    ((Nat.mod_modEq _ _).symm.mul_left (j ^ 2))).add ((Nat.mod_modEq _ _).symm.mul_left (j ^ 3))

lemma T_read (hQ : 0 < Q) (P n : ℕ) : T Q P n ≡ P * n / Q [MOD P] := by
  have e : P * n = P * (n % Q) + Q * (P * (n / Q)) := by
    rw [← mul_left_comm P Q, ← mul_add, Nat.mod_add_div]
  rw [e, Nat.add_mul_div_left _ _ hQ]
  simp only [T, Nat.ModEq, Nat.add_mul_mod_self_left]

lemma T_lt (hQ : 0 < Q) (hp : 0 < P) (n : ℕ) : T Q P n < P := by
  unfold T
  rw [Nat.div_lt_iff_lt_mul hQ]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hQ) hp

theorem sample_T (hQ : 0 < Q) (P n d j : ℕ) :
    T Q P (n + j * d) ≡ affineCarry Q P d n j + (T Q P n + j * T Q P d) [MOD P] := by
  have e : P * (n + j * d) = P * n % Q + j * (P * d % Q) +
      Q * (P * n / Q + j * (P * d / Q)) := by
    calc
      _ = (P * n % Q + Q * (P * n / Q)) + j * (P * d % Q + Q * (P * d / Q)) := by
        rw [Nat.mod_add_div, Nat.mod_add_div]
        ring
      _ = _ := by ring
  apply (T_read hQ P _).trans
  rw [e, Nat.add_mul_div_left _ _ hQ]
  exact ((T_read hQ P n).symm.add ((T_read hQ P d).symm.mul_left j)).add_left _

lemma congr_quotient {r s : ℕ} (hr : 0 < r) (h : n ≡ m [MOD r * s]) :
    n / r ≡ m / r [MOD s] := by
  have e : n % r = m % r := h.of_mul_right _
  apply Nat.ModEq.mul_left_cancel' hr.ne'
  apply Nat.ModEq.add_left_cancel' (n % r)
  rwa [Nat.mod_add_div, e, Nat.mod_add_div]

theorem A_period (hQ : 0 < Q) (h : n ≡ m [MOD Q ^ 3]) : A Q n = A Q m := by
  have e : num Q n ≡ num Q m [MOD Q ^ 3] :=
    (((h.pow 3).mul_right (Q ^ 2)).add ((h.pow 2).mul_right Q)).add h
  rw [show Q ^ 3 = Q ^ 2 * Q by ring] at e
  exact congr_quotient (pow_pos hQ 2) e

theorem T_period (P : ℕ) (h : n ≡ m [MOD Q ^ 3]) : T Q P n = T Q P m := by
  have e : n % Q = m % Q := h.of_dvd (dvd_pow_self _ (by decide))
  rw [T, T, e]

theorem same_row {d' : ℕ} (hQ : 0 < Q)
    (hs : A Q (n + j * d) = A Q (m + j * d')) (hc : carry Q d n j = carry Q d' m j) :
    row (A Q n) (B Q d n) (C Q d n) (D Q d) j ≡
    row (A Q m) (B Q d' m) (C Q d' m) (D Q d') j [MOD Q] := by
  have h := sample_A hQ n d j
  rw [hs, hc] at h
  exact Nat.ModEq.add_left_cancel' _ (h.symm.trans (sample_A hQ m d' j))

theorem same_affine {d' : ℕ} (hQ : 0 < Q)
    (hs : T Q P (n + j * d) = T Q P (m + j * d'))
    (hc : affineCarry Q P d n j = affineCarry Q P d' m j) :
    T Q P n + j * T Q P d ≡ T Q P m + j * T Q P d' [MOD P] := by
  have h := sample_T hQ P n d j
  rw [hs, hc] at h
  exact Nat.ModEq.add_left_cancel' _ (h.symm.trans (sample_T hQ P m d' j))

#print axioms sample_A
#print axioms sample_T
#print axioms A_period
#print axioms T_period

end Erdos1183.CubicLabel
