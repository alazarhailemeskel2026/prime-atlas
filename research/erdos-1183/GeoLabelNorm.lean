import GeoLabelShell
import GeoLabelScale

/-!
# Multiplicity at one geometric index

This proves the first norm-label assertion of Section 13 under explicit
finite scale inequalities. It applies to all starts and all positions in
the given length. The hypotheses about the common letter are its equal
norm floor and equal geometric cells of diameter at most δ. There is no
restriction on its additional coordinates, the marking or the frequencies.

The proof uses the actual nearest-grid rounding and actual centering
integers. Integrality of a determinant first forces the unrounded lifts
to be affine on the selected positions. The energy perturbation is at
most 1/2 on each, so the squared thickness of their shell is at most two.
-/

set_option autoImplicit false

namespace GeoLabel

open Finset

noncomputable section

variable {H c q x d δ : ℝ} {D k : ℕ} {J : Finset ℕ}

/-- Finite estimates needed for the one-scale geometric argument.
Here `c = λ/g`, and `δ` bounds the mesh widths for centered coordinates. -/
structure Precision (H c q d δ : ℝ) (D k : ℕ) : Prop where
  grid : 0 < H
  coeff : 0 ≤ c
  radix : 1 ≤ q
  step : 1 ≤ c * d
  span : c * d * k ≤ q^D / 2
  error : c * H ≤ 1
  energy : q^2 * D * (c * H) ≤ 1/2
  width : 0 ≤ δ
  narrow : 2 * k * (δ + c * H) < 1

/-- At positions with the same recorded centered cells, the coordinates
are close on the real interval, also when the cells meet the cut. -/
def CommonCells (H c q x d δ : ℝ) (D : ℕ) (J : Finset ℕ) : Prop :=
  ∀ a ∈ J, ∀ b ∈ J, ∀ t : Fin D, |Y H c q x d a t - Y H c q x d b t| ≤ δ

/-- A sufficient condition in terms of arbitrary half-open mesh cells. -/
theorem common_of_cells {u v : Fin D → ℝ}
    (hw : ∀ t, v t - u t ≤ δ)
    (hm : ∀ j ∈ J, ∀ t, u t ≤ Y H c q x d j t ∧ Y H c q x d j t < v t) :
    CommonCells H c q x d δ D J := by
  intro a ha b hb t
  have h := hm a ha t
  have h' := hm b hb t
  exact abs_le.mpr ⟨by linarith [hw t], by linarith [hw t]⟩

/-- The extra geometric label. -/
def normLabel (H c q x d : ℝ) (D j : ℕ) : ℤ :=
  ⌊q^2 * energy (Y (D := D) H c q x d j)⌋

private theorem int_small {r : ℤ} (h : |(r : ℝ)| < 1) : r = 0 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  have hl' : -1 < r := by exact_mod_cast hl
  have hu' : r < 1 := by exact_mod_cast hu
  omega

private theorem cross_integral (H c q x d : ℝ) (a b e : ℕ) (t : Fin D) :
    ∃ r : ℤ, ((b : ℝ) - a) * (Z H c q x d e t - Z H c q x d a t) -
      ((e : ℝ) - a) * (Z H c q x d b t - Z H c q x d a t) = r := by
  let m := fun j => nearest (phase H c q x d j t)
  refine ⟨((e : ℤ) - a) * (m b - m a) - ((b : ℤ) - a) * (m e - m a), ?_⟩
  unfold Z m
  push_cast
  ring

private theorem lift_diameter (P : Precision H c q d δ D k)
    (A : CommonCells H c q x d δ D J) {a b : ℕ} (ha : a ∈ J) (hb : b ∈ J)
    (t : Fin D) : |Z H c q x d b t - Z H c q x d a t| ≤ δ + c * H := by
  have h₁ := abs_le.mp (lift_error P.grid P.coeff P.radix x d a t)
  have h₂ := abs_le.mp (lift_error P.grid P.coeff P.radix x d b t)
  have h₃ := abs_le.mp (A b hb a ha t)
  exact abs_le.mpr ⟨by linarith only [h₁, h₂, h₃], by linarith only [h₁, h₂, h₃]⟩

private theorem diff_le {a b : ℕ} (ha : a < k) (hb : b < k) :
    |(b : ℝ) - a| ≤ k := by
  have h₁ : (a : ℝ) ≤ k := by exact_mod_cast ha.le
  have h₂ : (b : ℝ) ≤ k := by exact_mod_cast hb.le
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) b],
    by linarith [Nat.cast_nonneg (α := ℝ) a]⟩

/-- All scaled unrounded vectors lie on one affine line. -/
theorem lifted_line (P : Precision H c q d δ D k) (hJ : ∀ j ∈ J, j < k)
    (A : CommonCells H c q x d δ D J) :
    OnLine J (fun j (t : Fin D) => q * Z H c q x d j t) := by
  intro a ha b hb e he t
  obtain ⟨r, hr⟩ := cross_integral H c q x d a b e t
  have hn : |(r : ℝ)| < 1 := by
    rw [← hr]
    refine (abs_sub_le _ 0 _).trans_lt ?_
    rw [sub_zero, zero_sub, abs_neg]
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_mul (diff_le (hJ a ha) (hJ b hb))
      (lift_diameter P A ha he t) (abs_nonneg _) (Nat.cast_nonneg k)
    have h₂ := mul_le_mul (diff_le (hJ a ha) (hJ e he))
      (lift_diameter P A ha hb t) (abs_nonneg _) (Nat.cast_nonneg k)
    linarith only [h₁, h₂, P.narrow]
  rw [int_small hn, Int.cast_zero] at hr
  linear_combination q * hr

/-- Separation uses only the step and span estimates at the chosen index. -/
theorem lifted_distinct (P : Precision H c q d δ D k) (hJ : ∀ j ∈ J, j < k)
    (x : ℝ) : Separated J (fun j (t : Fin D) => q * Z H c q x d j t) := by
  intro a ha b hb hab
  have hlo : 1 ≤ (b : ℝ) - a := by
    have h : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    linarith
  have hhi := (le_abs_self _).trans (diff_le (hJ a ha) (hJ b hb))
  exact lifted_separation H c q x d a b D P.radix
    (one_le_mul_of_one_le_of_one_le P.step hlo)
    ((mul_le_mul_of_nonneg_left hhi (zero_le_one.trans P.step)).trans P.span)

private theorem square_error {w y ε : ℝ} (h : |w-y| ≤ ε/2)
    (hy : |y| ≤ 1/2) (he : ε ≤ 1) : |w^2 - y^2| ≤ ε := by
  have hsum : |w + y| ≤ 2 := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp h
    obtain ⟨h₃, h₄⟩ := abs_le.mp hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [sq_sub_sq, abs_mul]
  linarith only [mul_le_mul hsum h (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]

theorem lifted_energy (P : Precision H c q d δ D k) (x : ℝ) (j : ℕ) :
    |energy (fun t : Fin D => q * Z H c q x d j t) -
      q^2 * energy (Y (D := D) H c q x d j)| ≤ 1/2 := by
  have h : |(∑ t : Fin D, (Z H c q x d j t)^2) -
      (∑ t : Fin D, (Y H c q x d j t)^2)| ≤ D * (c * H) := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _t : Fin D, c * H := by
        apply sum_le_sum
        intro t _
        exact square_error (lift_error P.grid P.coeff P.radix x d j t)
          (center_abs _) P.error
      _ = (D : ℝ) * (c * H) := by simp [nsmul_eq_mul]
  unfold energy
  simp only [mul_pow, ← mul_sum, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg q)]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg q)).trans
    (by simpa only [mul_assoc] using P.energy)

/-- A common norm floor keeps the unrounded squared norms within two. -/
theorem lifted_shell (P : Precision H c q d δ D k) {a b : ℕ}
    (heq : normLabel H c q x d D a = normLabel H c q x d D b) :
    energy (fun t : Fin D => q * Z H c q x d a t) -
    energy (fun t : Fin D => q * Z H c q x d b t) ≤ 2 := by
  unfold normLabel at heq
  have h₁ := (abs_le.mp (lifted_energy P x a)).2
  have h₂ := (abs_le.mp (lifted_energy P x b)).1
  obtain ⟨_, h₃⟩ := Int.floor_eq_iff.mp heq
  have h₄ := Int.floor_le (q^2 * energy (Y (D := D) H c q x d b))
  linarith only [h₁, h₂, h₃, h₄]

/-- Finite single-index multiplicity. This strengthens the required bound. -/
theorem norm_multiplicity (P : Precision H c q d δ D k) (hJ : ∀ j ∈ J, j < k)
    (A : CommonCells H c q x d δ D J)
    (N : ∀ a ∈ J, ∀ b ∈ J, normLabel H c q x d D a = normLabel H c q x d D b) :
    J.card ≤ 6 :=
  thin_shell (lifted_line P hJ A) (lifted_distinct P hJ x)
    (fun a ha b hb => lifted_shell P (N a ha b hb))

/-- A common upper letter may include any other entries. All that is
used is the projection to one geometric index in its retained range. -/
theorem enlarged_multiplicity {α : Type*} [DecidableEq α]
    (P : Precision H c q d δ D k) (x : ℝ) (K : ℕ → α) (v : α)
    (hC : ∀ a < k, ∀ b < k, K a = K b →
      ∀ t : Fin D, |Y H c q x d a t - Y H c q x d b t| ≤ δ)
    (hN : ∀ a < k, ∀ b < k, K a = K b →
      normLabel H c q x d D a = normLabel H c q x d D b) :
    ((range k).filter (fun j => K j = v)).card ≤ 8 := by
  have hf : ∀ j ∈ (range k).filter (fun i => K i = v), j < k ∧ K j = v := by
    simp
  refine (norm_multiplicity (J := (range k).filter (fun j => K j = v)) P
    (fun j hj => (hf j hj).1) (x := x) ?_ ?_).trans (by decide)
  · exact fun a ha b hb => hC a (hf a ha).1 b (hf b hb).1
      ((hf a ha).2.trans (hf b hb).2.symm)
  · exact fun a ha b hb => hN a (hf a ha).1 b (hf b hb).1
      ((hf a ha).2.trans (hf b hb).2.symm)

#print axioms lifted_line
#print axioms lifted_distinct
#print axioms lifted_energy
#print axioms norm_multiplicity
#print axioms enlarged_multiplicity

end
end GeoLabel
