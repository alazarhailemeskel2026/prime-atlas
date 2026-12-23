import CubicLabelHorizon
import CubicLabelMass
import CubicLabelWords

/-!
# Three-site frequencies up to the signing horizon

This specializes the finite product bound to the constructed sequence
of moduli and its horizon. The hypothesis on the matrix class allows
an arbitrary weight on each event member, any residue, and any positive
modulus at most `2^(m/100)`. The cubic labels are prescribed at three
distinct positions. If the word length is at most m², the extra exponent
from all the sampled stages is at most `55 (log m)^2`.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel.Supply
open Finset Real

variable {α : Type*} {i j k d L t m : ℕ}

noncomputable def prefixModuli (t : ℕ) (x : ↥(Icc 1 t)) : ℕ := modulus x.val

lemma prefix_period (t : ℕ) : period (prefixModuli t) = keyPeriod t :=
  prod_attach _ (fun x => modulus x ^ 3)

lemma prefix_mass (t d : ℕ) :
    (∑ x, logMass (prefixModuli t x) (level (prefixModuli t x) d)) =
      ∑ x ∈ Icc 1 t, logMass (modulus x) (level (modulus x) d) :=
  sum_attach _ (fun x => logMass (modulus x) (level (modulus x) d))

lemma prefix_size (t : ℕ) : Fintype.card ↥(Icc 1 t) = t := by
  rw [Fintype.card_coe, Nat.card_Icc]
  omega

lemma prefix_fits (ht : t ≤ horizon m) :
    (period (prefixModuli t) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 100) := by
  have hs : Icc 1 t ⊆ Icc 1 (horizon m) := Icc_subset_Icc_right ht
  have hv : volume t ≤ volume (horizon m) :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => log_nonneg_nat _)
  rw [prefix_period, ← fits_iff]
  exact (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 300)).trans (horizon_fits m)

lemma prefix_overhead (hm : 2 ≤ m) (hL : L ≤ m ^ 2) (ht : t ≤ horizon m) :
    (t : ℝ) * (1 + 18 * logb 2 ((L : ℝ)+1)) ≤ 55 * (logb 2 m) ^ 2 := by
  have hm' : 0 < m := by omega
  have hh : L + 1 ≤ m ^ 3 := by
    have h : 1 ≤ m ^ 2 := pow_pos hm' _
    have hu := Nat.mul_le_mul_left (m^2) hm
    rw [show m ^ 3 = m ^ 2 * m by ring]
    omega
  have hl := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
    (show (L : ℝ) + 1 ≤ (m : ℝ) ^ 3 by exact_mod_cast hh)
  rw [logb_pow] at hl
  push_cast at hl
  have hg : 1 ≤ logb 2 m := by
    have he := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (show (2 : ℝ) ≤ m by exact_mod_cast hm)
    rwa [logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at he
  have hx : (t : ℝ) ≤ logb 2 m :=
    (Nat.cast_le.mpr ht).trans (horizon_size hm').2.2
  calc
    _ ≤ (t : ℝ) * (55 * logb 2 m) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ logb 2 m * (55 * logb 2 m) :=
      mul_le_mul_of_nonneg_right hx (mul_nonneg (by norm_num) (log_nonneg_nat _))
    _ = _ := by ring

theorem three_window (hm : 2 ≤ m) (ht : t ≤ horizon m) (hd : 0 < d)
    (hij : i < j) (hjk : j < k) (hk : k < L) (hL : L ≤ m ^ 2)
    (E : Finset α) (start : α → ℕ) (weight : α → ℝ)
    (hs : ∀ x ∈ Icc 1 t, ∀ u ∈ E, ∀ v ∈ E, ∀ z ∈ ({i,j,k} : Finset ℕ),
      pair (modulus x) (mesh (modulus x)) (start u + z * d) =
      pair (modulus x) (mesh (modulus x)) (start v + z * d))
    (B err : ℝ)
    (matrix : ∀ D : ℕ, 0 < D → (D : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 100) →
      ∀ r < D, (∑ u ∈ E with start u % D = r, weight u) ≤ (2 : ℝ) ^ (-B + err) / D) :
    (∑ u ∈ E, weight u) ≤ (2 : ℝ) ^
      (-B - (∑ x ∈ Icc 1 t, logMass (modulus x) (level (modulus x) d)) +
        err + 55 * (logb 2 m) ^ 2) := by
  have hq (x) : Valid (prefixModuli t x) := modulus_valid x.val
  have hc : Pairwise (fun x y => (prefixModuli t x).Coprime (prefixModuli t y)) :=
    fun _ _ hne => moduli_coprime fun he => hne (Subtype.ext he)
  have hsample : ∀ x, ∀ u ∈ E, ∀ v ∈ E,
      sample3 (prefixModuli t x) (mesh (prefixModuli t x)) i j k (start u) d =
      sample3 (prefixModuli t x) (mesh (prefixModuli t x)) i j k (start v) d := by
    intro x u hu v hv
    have hg := hs x.val x.property u hu v hv
    simp only [pair, Prod.mk.injEq] at hg
    simp only [prefixModuli, sample3, Prod.mk.injEq]
    exact ⟨(hg i (by simp)).1, (hg j (by simp)).1, (hg k (by simp)).1, (hg i (by simp)).2⟩
  have hp := period_pos (fun x => (hq x).sq)
  have he := three_mass_bits hq hc hd hij hjk hk E start weight hsample B err
    (matrix _ hp (prefix_fits ht))
  rw [prefix_mass, prefix_size] at he
  exact he.trans (rpow_le_rpow_of_exponent_le (by norm_num)
    (add_le_add le_rfl (prefix_overhead hm hL ht)))

#print axioms prefix_fits
#print axioms prefix_overhead
#print axioms three_window

end Erdos1183.CubicLabel.Supply
