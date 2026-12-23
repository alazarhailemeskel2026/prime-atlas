import RealizedLabelsSlow
import RealizedLabelsCubic
import GeoLabelRecords
import GeoLabelProjectedLetter

/-!
# Coordinate records on the tested words

Equality tests at individual positions agree with every projected and
stage record read along a progression. The cubic coordinates use natural
slots from 1 to i and the finite record uses slots from 0 to i−1.
An arbitrary schedule of matching moduli and resolutions is allowed.
-/

set_option autoImplicit false
open GeoLabel Finset Erdos1183.CubicLabel

noncomputable section
namespace RealizedLabels

variable {α σ γ : Type} [Fintype σ] {m i N : ℕ}
  {S : Schedule} {M : Table σ γ} {c : ForcedWord.Config} {P : α → Prop}

omit [Fintype σ] in
theorem Retained.ordinary_family (r : Retained c S M) (x d L : α → ℕ)
    (h : ∀ a, P a → c.ordinary m (x a) (d a) (L a)) :
    S.OrdinaryFamily x d L m P := by
  intro a ha
  exact r.ordinary x d (fun b hb => by subst b; exact h a ha)

variable (S M)

theorem high_at (x d : α → ℕ) (u : ℝ) (a : α) (z : ℕ) :
    high S M u (x a + z*d a) = S.upperKey x d M u a z :=
  Prod.ext (funext fun j => funext fun _ => funext fun _ =>
      value_at M (x a) (d a) z j)
    (Prod.ext (funext fun j => funext fun _ => funext fun _ =>
        reading_at (index j) (x a) (d a) z)
      (funext fun j => funext fun _ => funext fun _ => bit_at (2^j) (x a) (d a) z))

theorem upper_at (x d : α → ℕ) (u : ℝ) (a b : α) (z w : ℕ)
    (ha : x a + z*d a < N) (hb : x b + w*d b < N) :
    upper S M u (site N (slow S M) (x a + z*d a)) =
      upper S M u (site N (slow S M) (x b + w*d b)) ↔
    S.upperKey x d M u a z = S.upperKey x d M u b w := by
  rw [upper_eq S M u ha hb, high_at S M x d u a z, high_at S M x d u b w]

variable (Q R : ℕ → ℕ) (C : Cubics i)
  (hQ : ∀ j, C.Q j = Q (j.val+1)) (hR : ∀ j, C.R j = R (j.val+1))

include hQ hR

theorem slots_letter (x d : α → ℕ) (a b : α) (z w : ℕ) :
    (∀ j ∈ Icc 1 i, pair (Q j) (R j) (x a + z*d a) =
      pair (Q j) (R j) (x b + w*d b)) ↔ C.letter x d a z = C.letter x d b w := by
  constructor
  · intro h
    funext s
    have hs : s.val+1 ∈ Icc 1 i := mem_Icc.mpr ⟨Nat.succ_pos _, s.isLt⟩
    simpa only [Cubics.letter, hQ, hR] using h (s.val+1) hs
  · intro h j hj
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    cases j with
    | zero => omega
    | succ j =>
      let s : Fin i := ⟨j, hj'⟩
      simpa only [Cubics.letter, hQ, hR, s] using congrFun h s

theorem stage_at (x d : α → ℕ) (a b : α) (z w : ℕ)
    (ha : x a + z*d a < N) (hb : x b + w*d b < N) :
    stage N (slow S M) Q R i (x a + z*d a) =
      stage N (slow S M) Q R i (x b + w*d b) ↔
    S.key x d C (M.letters x d) a z = S.key x d C (M.letters x d) b w := by
  rw [stage_eq_raw (slow S M) Q R i ha hb, slow_at S M x d a z,
    slow_at S M x d b w, slots_letter Q R C hQ hR x d a b z w]
  simp only [Schedule.key, Prod.mk.injEq, and_assoc]

#print axioms Retained.ordinary_family
#print axioms high_at
#print axioms upper_at
#print axioms slots_letter
#print axioms stage_at

end RealizedLabels
