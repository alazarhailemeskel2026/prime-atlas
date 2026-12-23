import MatrixLabelCarries

/-!
# Polynomial phases with bounded matrix errors

Each row of the hidden product is measured in bin units. Its fixed offset
may be arbitrarily large. The other terms consist of a quadratic and the
dot product of a linear row with a known small error. This file bounds the
actual floors around their predicted integer centers and counts the exact
row words with prescribed coefficient bins. The same formalism covers the
linear expression that results from a repeated pair.
-/

set_option autoImplicit false

namespace MatrixLabel
open Finset
noncomputable section

variable {α σ ι : Type*}

namespace IsAffine
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {f g : V → ℝ}

theorem plus (hf : IsAffine f) (hg : IsAffine g) : IsAffine (fun x => f x + g x) := by
  intro x y t
  dsimp only
  rw [hf, hg]
  ring

theorem times (hf : IsAffine f) (a : ℝ) : IsAffine (fun x => a * f x) := by
  intro x y t
  dsimp only
  rw [hf]
  ring

theorem sum [Fintype ι] {u : ι → V → ℝ} (h : ∀ i, IsAffine (u i)) :
    IsAffine (fun x => ∑ i, u i x) := by
  intro x y t
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => h i x y t

end IsAffine

/-- Three coefficients in bin units and two rows of normalized parameters. -/
abbrev Wave (σ : Type*) := (ℝ × ℝ × ℝ) × ((σ → ℝ) × (σ → ℝ))

/-- Coarse coefficient bins in increasing order of degree. -/
abbrev Bins := ℤ × ℤ × ℤ

def quad (b : Bins) (j : ℤ) : ℤ := b.1 + j * b.2.1 + j^2 * b.2.2

def bins (v : Wave σ) : Bins := (⌊v.1.1⌋,⌊v.1.2.1⌋,⌊v.1.2.2⌋)

/-- Only the coefficient bins and bounds on the row entries are needed. -/
structure BoundedWave (F : ℕ) (v : Wave σ) : Prop where
  constant : 0 ≤ (bins v).1 ∧ (bins v).1 < F
  linear : 0 ≤ (bins v).2.1 ∧ (bins v).2.1 < F
  quadratic : 0 ≤ (bins v).2.2 ∧ (bins v).2.2 < F
  row : ∀ l, |v.2.1 l| ≤ 1
  step : ∀ l, |v.2.2 l| ≤ 1

/-- Public data after the x-word and rounding errors have been fixed. -/
structure Form (ι σ : Type*) where
  j : ι → ℤ
  c : ι → ℝ
  e : ι → σ → ℤ

/-- Radius of a cell in integer bin units. -/
def radius (s T E : ℕ) : ℕ := 2 + T + T^2 + s * ((1+T) * E)

/-- Number of words from one row after fixing its three coefficient bins. -/
def wavePrice (s k T E : ℕ) : ℕ :=
  floorPrice k (radius s T E) (3 + (s + s))

namespace Form
variable [Fintype σ] (A : Form ι σ) (i : ι) (v : Wave σ)

/-- The affine parameter term coming from the rounding error. -/
def noise : ℝ := ∑ l, (A.e i l : ℝ) * (v.2.1 l + (A.j i : ℝ) * v.2.2 l)

def eval : ℝ := A.c i + v.1.1 + (A.j i : ℝ) * v.1.2.1 +
  (A.j i : ℝ)^2 * v.1.2.2 + A.noise i v

def center (b : Bins) : ℤ := ⌊A.c i⌋ + quad b (A.j i)

def residue : ℤ := ⌊A.eval i v⌋ - A.center i (bins v)

def out (F : ℕ) : ℤ := ⌊A.eval i v⌋ % (F : ℤ)

theorem eval_affine : IsAffine (A.eval i) := by
  have hn : IsAffine (A.noise i) := by
    apply IsAffine.sum (u := fun l (w : Wave σ) =>
      (A.e i l : ℝ) * (w.2.1 l + (A.j i : ℝ) * w.2.2 l))
    intro l x y t
    simp
    ring
  apply IsAffine.plus _ hn
  intro x y t
  simp
  ring

variable {T E F : ℕ}

theorem noise_bound (hj : |A.j i| ≤ (T : ℤ)) (he : ∀ l, |A.e i l| ≤ (E : ℤ))
    (hv : BoundedWave F v) :
    |A.noise i v| ≤ (Fintype.card σ : ℝ) * ((1 + T) * E) := by
  unfold noise
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _l : σ, (1 + (T : ℝ)) * E := by
      apply sum_le_sum
      intro l _
      have hm := mul_le_mul (abs_offset hj) (hv.step l) (abs_nonneg _) (Nat.cast_nonneg _)
      rw [abs_mul,mul_comm]
      apply mul_le_mul _ (abs_offset (he l)) (abs_nonneg _) (by positivity)
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      exact add_le_add (hv.row l) (by simpa only [mul_one] using hm)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- Exact, tie-safe integral error bound in the quadratic comparison. -/
theorem residue_bound (hj : |A.j i| ≤ (T : ℤ)) (he : ∀ l, |A.e i l| ≤ (E : ℤ))
    (hv : BoundedWave F v) :
    |A.residue i v| ≤ (radius (Fintype.card σ) T E : ℤ) := by
  unfold residue
  apply abs_floor_sub_le
  have hid : A.eval i v - A.center i (bins v) =
      Int.fract (A.c i) + Int.fract v.1.1 + (A.j i : ℝ) * Int.fract v.1.2.1 +
      (A.j i : ℝ)^2 * Int.fract v.1.2.2 + A.noise i v := by
    simp only [eval, center, quad, bins, Int.fract]
    push_cast
    ring
  rw [hid]
  have h₁ := mul_le_mul (abs_offset hj) (abs_fract_le v.1.2.1)
    (abs_nonneg _) (Nat.cast_nonneg _)
  have h₂ := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_offset hj) 2)
    (abs_fract_le v.1.2.2) (abs_nonneg _) (by positivity)
  unfold radius
  push_cast
  apply (abs_add_le _ _).trans
  apply add_le_add _ (A.noise_bound i v hj he hv)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_pow]
  apply add_le_add _ (by simpa only [mul_one] using h₂)
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  apply add_le_add _ (by simpa only [mul_one] using h₁)
  apply (abs_add_le _ _).trans
  linarith [abs_fract_le (A.c i), abs_fract_le v.1.1]

theorem out_eq (F : ℕ) :
    A.out i v F = (⌊A.c i⌋ + quad (bins v) (A.j i) + A.residue i v) % (F : ℤ) := by
  rw [out, residue, center, add_comm (_ + _) (_ - _), sub_add_cancel]

variable [Fintype ι] {P : α → Prop} (w : α → Wave σ)

/-- Once the bins are known, the exact row uses only polynomially many
comparisons, with no dependence on F, Q, P or the fixed offsets. -/
theorem fixed_cost (hJ : ∀ i, |A.j i| ≤ (T : ℤ))
    (hE : ∀ i l, |A.e i l| ≤ (E : ℤ)) (hv : ∀ a, P a → BoundedWave F (w a))
    (b : Bins) (hb : ∀ a, P a → bins (w a) = b) :
    Cost P (fun a i => A.out i (w a) F) (wavePrice (Fintype.card σ) (Fintype.card ι) T E) := by
  have hc := Cost.floor_formulas (P := P) (v := fun a i => ⌊A.eval i (w a)⌋)
    A.eval A.eval_affine w (fun i => A.center i b) (radius (Fintype.card σ) T E)
    (fun _ _ _ => rfl) (fun a ha i => by
      rw [← hb a ha]
      exact A.residue_bound i _ (hJ i) (hE i) (hv a ha))
  simp only [Wave,Module.finrank_prod,Module.finrank_self,Module.finrank_pi] at hc
  apply hc.determines
  intro x _ y _ h
  funext k
  exact congrArg (fun z : ℤ => z % (F : ℤ)) (congrFun h k)

/-- Each of two nonconstant coefficients costs one free bin per row. -/
theorem anchor_cost (hJ : ∀ i, |A.j i| ≤ (T : ℤ))
    (hE : ∀ i l, |A.e i l| ≤ (E : ℤ)) (hv : ∀ a, P a → BoundedWave F (w a))
    (c : ℤ) (hc : ∀ a, P a → (bins (w a)).1 = c) :
    Cost P (fun a i => A.out i (w a) F)
      (F^2 * wavePrice (Fintype.card σ) (Fintype.card ι) T E) := by
  have hl : Cost P (fun a => (bins (w a)).2.1) F :=
    Cost.bounded fun a ha => (hv a ha).linear
  have hq : Cost P (fun a => (bins (w a)).2.2) F :=
    Cost.bounded fun a ha => (hv a ha).quadratic
  rw [sq]
  exact (hl.pair hq).branch fun b => A.fixed_cost w hJ hE (fun a ha => hv a ha.1)
    (c,b) fun a ha => Prod.ext (hc a ha.1) ha.2

end Form
#print axioms Form.residue_bound
#print axioms Form.anchor_cost

end
end MatrixLabel
