import GeoLabelCover
import CubicLabelFour

/-!
# Passing four prescribed pairs through all cubic stages

Each stage has a squarefree modulus and a positive affine resolution.
The interpolation theorem applies to representatives with distinct
word-and-divisor outputs even if the original input domain is infinite.
The product over stages counts every record only once. No assumption
of independence, or of coprimality between different stages, is needed.
-/

set_option autoImplicit false

namespace GeoLabel

open MatrixLabel Finset Erdos1183.CubicLabel

noncomputable section

variable {α : Type*} {P : α → Prop} {I L m : ℕ}

structure Cubics (I : ℕ) where
  Q : Fin I → ℕ
  R : Fin I → ℕ
  squarefree : ∀ s, Squarefree (Q s)
  positive : ∀ s, 0 < R s

namespace Cubics

variable (C : Cubics I) (x d : α → ℕ)

def letter (a : α) (z : ℕ) (s : Fin I) :=
  pair (C.Q s) (C.R s) (x a + z * d a)

def divisor (a : α) (s : Fin I) := level (C.Q s) (d a)

def record (L : ℕ) (a : α) (s : Fin I) :=
  (C.divisor d a s, fun z : Fin L => C.letter x d a z.val s)

theorem stage (i j k l : Fin L) (h₁ : i < j) (h₂ : j < k) (h₃ : k < l)
    (hs : ∀ a, P a → ∀ b, P b → ∀ z ∈ ({i.val,j.val,k.val,l.val} : Finset ℕ),
      C.letter x d a z = C.letter x d b z) (s : Fin I) :
    Cost P (fun a => C.record x d L a s) (loss4 L) := by
  apply cover_of_finite
  intro S hS hinj
  apply four_sites (C.squarefree s) (C.positive s)
    (show i.val < j.val from h₁) (show j.val < k.val from h₂)
    (show k.val < l.val from h₃) l.isLt S x d
  · exact fun a ha b hb z hz => congrFun (hs a (hS a ha) b (hS b hb) z hz) s
  · intro a ha b hb hd hv
    exact hinj a ha b hb (Prod.ext hd (funext fun z => hv z.val z.isLt))

private theorem stage_bound (hm : 16 ≤ m) (hL : L ≤ m^2) :
    loss4 L ≤ m^176 := by
  have hh : L+1 ≤ m^3 := by
    have h : 1 ≤ m^2 := Nat.pow_pos (by omega)
    have hu := Nat.mul_le_mul_left (m^2) (show 2 ≤ m by omega)
    rw [show 3 = 2+1 by decide, pow_succ _ 2]
    omega
  apply (loss4_le L).trans
  calc
    _ ≤ m^20 * (m^3)^52 := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left hh _)
    _ = m^176 := by rw [← pow_mul, ← pow_add]

theorem all_stages (hm : 16 ≤ m) (hL : L ≤ m^2)
    (i j k l : Fin L) (h₁ : i < j) (h₂ : j < k) (h₃ : k < l)
    (hs : ∀ a, P a → ∀ b, P b → ∀ z ∈ ({i.val,j.val,k.val,l.val} : Finset ℕ),
      C.letter x d a z = C.letter x d b z) :
    Cost P (C.record x d L) (m^(176*I)) := by
  have h := Cost.power (v:=C.record x d L)
    (C.stage x d i j k l h₁ h₂ h₃ hs)
  rw [Fintype.card_fin] at h
  rw [pow_mul]
  exact h.bound (Nat.pow_le_pow_left (stage_bound hm hL) _)

#print axioms stage
#print axioms all_stages

end Cubics

end
end GeoLabel
