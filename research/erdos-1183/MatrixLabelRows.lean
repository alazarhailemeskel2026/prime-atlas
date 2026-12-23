import MatrixLabelLifts
import MatrixLabelBins

/-!
# Row covers from the hidden product

The arithmetic model uses only positive resolutions and P F ≤ Q. Given an
x-word, its slope, and all rounding errors, the known correction D may be
arbitrary. This file converts the integer phase to an affine floor model and
proves its anchor and three-prescription counts, with explicit polynomial
factors and no independence hypotheses.
-/

set_option autoImplicit false

namespace MatrixLabel
open Finset
noncomputable section

variable {α β σ ι : Type*} {U : α → Prop} {n T E : ℕ}

theorem Cost.replace {f g : α → β} (h : Cost U f n) (k : ∀ a, U a → f a = g a) :
    Cost U g n :=
  h.determines fun a ha b hb he => (k a ha).symm.trans (he.trans (k b hb))

/-- A single set of resolutions. -/
structure Scale where
  Q : ℕ
  P : ℕ
  F : ℕ
  qpos : 0 < Q
  ppos : 0 < P
  fpos : 0 < F
  product : P * F ≤ Q

/-- Initial row and step in ordinary integral representatives. -/
structure Row (σ : Type*) where
  y : σ → ℤ
  v : σ → ℤ

structure Row.Valid (S : Scale) (R : Row σ) : Prop where
  y : ∀ l, 0 ≤ R.y l ∧ R.y l < S.P
  v : ∀ l, 0 ≤ R.v l ∧ R.v l < S.P

/-- Integer row coefficient triple, normalized modulo the phase denominator. -/
def Row.wave (S : Scale) (R : Row σ) (C : Bins) : Wave σ :=
  ((units S.F S.Q (C.1 % (S.Q : ℤ)), units S.F S.Q (C.2.1 % (S.Q : ℤ)),
      units S.F S.Q (C.2.2 % (S.Q : ℤ))),
    (fun l => units S.F S.Q (R.y l)), (fun l => units S.F S.Q (R.v l)))

theorem Row.wave_bounded (S : Scale) (R : Row σ) (C : Bins) (h : R.Valid S) :
    BoundedWave S.F (R.wave S C) := by
  have hq : 0 < (S.Q : ℤ) := by exact_mod_cast S.qpos
  have hr (a : ℤ) : 0 ≤ a % (S.Q : ℤ) ∧ a % (S.Q : ℤ) < S.Q :=
    ⟨Int.emod_nonneg _ hq.ne',Int.emod_lt_of_pos _ hq⟩
  exact ⟨unit_range S.fpos S.qpos (hr C.1), unit_range S.fpos S.qpos (hr C.2.1),
    unit_range S.fpos S.qpos (hr C.2.2), fun l => units_small S.qpos S.product (h.y l),
    fun l => units_small S.qpos S.product (h.v l)⟩

theorem Row.wave_anchor (S : Scale) (R : Row σ) (C : Bins) :
    (bins (R.wave S C)).1 = bin S.F S.Q C.1 :=
  (reduced_bin S.fpos S.qpos C.1).symm

/-- The fixed data in a row. D includes the known correction from the
matrix error, the reduction quotient and the prescribed x-word. -/
structure Track (ι σ : Type*) where
  J : ι → ℤ
  D : ι → ℤ
  e : ι → σ → ℤ
  x : σ → ℤ
  h : σ → ℤ

namespace Track
variable (A : Track ι σ) (S : Scale)

def form : Form ι σ := ⟨A.J,fun i => units S.F S.Q (A.D i),A.e⟩

variable [Fintype σ] (R : Row σ)

def coefficients : Bins := (dot R.y A.x, dot R.y A.h + dot R.v A.x, dot R.v A.h)

def word (i : ι) : ℤ := bin S.F S.Q (phase (A.J i) (A.D i) R.y R.v A.x A.h (A.e i))

private theorem noise_eq (C : Bins) (i : ι) :
    (A.form S).noise i (R.wave S C) =
      units S.F S.Q (dot (advance R.y R.v (A.J i)) (A.e i)) := by
  simp only [Form.noise,form,Row.wave,units,dot,advance,Int.cast_sum,Int.cast_add,Int.cast_mul,
    mul_sum]
  apply sum_congr rfl
  intro l _
  ring

/-- The sign-comparison model realizes the exact bins of the original
integer phase for arbitrary coefficients. -/
theorem out_eq (C : Bins) (i : ι) :
    (A.form S).out i (R.wave S C) S.F =
    bin S.F S.Q (A.D i + C.1 + A.J i * C.2.1 + (A.J i)^2 * C.2.2 +
      dot (advance R.y R.v (A.J i)) (A.e i)) := by
  let C' : Bins := (C.1 % (S.Q : ℤ), C.2.1 % (S.Q : ℤ), C.2.2 % (S.Q : ℤ))
  have he : (A.form S).eval i (R.wave S C) =
      units S.F S.Q (A.D i + C'.1 + A.J i * C'.2.1 + (A.J i)^2 * C'.2.2 +
        dot (advance R.y R.v (A.J i)) (A.e i)) := by
    rw [Form.eval,A.noise_eq]
    simp only [form,Row.wave,C',units,Int.cast_add,Int.cast_mul,Int.cast_pow]
    ring
  rw [Form.out,he]
  apply bin_congr S.F S.qpos
  exact ((((Int.mod_modEq C.1 (S.Q : ℤ)).add_left (A.D i)).add
    ((Int.mod_modEq _ _).mul_left (A.J i))).add
    ((Int.mod_modEq _ _).mul_left (A.J i ^ 2))).add_right _

theorem wave_eq (i : ι) :
    (A.form S).out i (R.wave S (A.coefficients R)) S.F = A.word S R i := by
  rw [A.out_eq,word,phase_quad]
  rfl

variable [Fintype ι] (rows : α → Row σ)

theorem anchor_cost (hJ : ∀ i, |A.J i| ≤ (T : ℤ))
    (hE : ∀ i l, |A.e i l| ≤ (E : ℤ)) (hv : ∀ a, U a → (rows a).Valid S)
    (c : ℤ) (hc : ∀ a, U a → bin S.F S.Q (dot (rows a).y A.x) = c) :
    Cost U (fun a => A.word S (rows a))
      (S.F^2 * wavePrice (Fintype.card σ) (Fintype.card ι) T E) := by
  let w (a : α) := (rows a).wave S (A.coefficients (rows a))
  have h := (A.form S).anchor_cost (P := U) w hJ hE
    (fun a ha => (rows a).wave_bounded S _ (hv a ha)) c
    (fun a ha => ((rows a).wave_anchor S _).trans (hc a ha))
  exact h.replace fun a _ => funext fun i => A.wave_eq S (rows a) i

theorem triple_cost (hJ : ∀ i, |A.J i| ≤ (T : ℤ))
    (hE : ∀ i l, |A.e i l| ≤ (E : ℤ)) (hv : ∀ a, U a → (rows a).Valid S)
    (i j k : ι) (hij : A.J i ≠ A.J j) (hik : A.J i ≠ A.J k) (hjk : A.J j ≠ A.J k)
    (x y z : ℤ) (hx : ∀ a, U a → A.word S (rows a) i = x)
    (hy : ∀ a, U a → A.word S (rows a) j = y)
    (hz : ∀ a, U a → A.word S (rows a) k = z) :
    Cost U (fun a => A.word S (rows a))
      (triplePrice (Fintype.card σ) (Fintype.card ι) T E) := by
  let w (a : α) := (rows a).wave S (A.coefficients (rows a))
  have h := (A.form S).triple_cost (P := U) w S.fpos hJ hE
    (fun a ha => (rows a).wave_bounded S _ (hv a ha)) i j k hij hik hjk x y z
    (fun a ha => (A.wave_eq S (rows a) i).trans (hx a ha))
    (fun a ha => (A.wave_eq S (rows a) j).trans (hy a ha))
    (fun a ha => (A.wave_eq S (rows a) k).trans (hz a ha))
  exact h.replace fun a _ => funext fun i => A.wave_eq S (rows a) i

end Track
#print axioms Track.anchor_cost
#print axioms Track.triple_cost

end
end MatrixLabel
