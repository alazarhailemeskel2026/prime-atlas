import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

/-!
# A uniform bound for an affine form on a Boolean cube

Sperner's theorem is applied only once. Append one new variable of
weight -1 and require the augmented affine form to have value zero.
Each assignment where the old form is Boolean has exactly one extension
to the new level set. Reversing every negative-weight bit makes the
level set an antichain.
-/
namespace GJ

noncomputable section

variable {α : Type*} [Fintype α]

def value (a : α → ℝ) (x : α → Bool) : ℝ :=
  ∑ i, if x i then a i else 0

def encode (a : α → ℝ) (x : α → Bool) : Finset α :=
  univ.filter fun i => (if 0 < a i then x i else !x i) = true

private theorem encode_injective (a : α → ℝ) : Function.Injective (encode a) := by
  intro x y h
  funext i
  have hi : i ∈ encode a x ↔ i ∈ encode a y := by rw [h]
  unfold encode at hi
  by_cases ha : 0 < a i <;> simp [ha] at hi <;> exact hi

private theorem step {r : ℝ} (hr : r ≠ 0) (u v : Bool)
    (h : (if 0 < r then u else !u) = true → (if 0 < r then v else !v) = true) :
    (if u then r else 0) ≤ (if v then r else 0) ∧
    (u ≠ v → (if u then r else 0) < (if v then r else 0)) := by
  rcases lt_or_gt_of_ne hr with hneg|hpos
  · cases u <;> cases v <;> simp [not_lt_of_ge hneg.le,hneg,hneg.le] at h ⊢
  · cases u <;> cases v <;> simp [hpos,hpos.le] at h ⊢

private theorem strict_value (a : α → ℝ) (ha : ∀ i, a i ≠ 0)
    {x y : α → Bool} (hne : x ≠ y) (hxy : encode a x ⊆ encode a y) :
    value a x < value a y := by
  have h (i : α) := step (ha i) (x i) (y i) (by
    intro hi
    exact (mem_filter.mp (hxy (mem_filter.mpr ⟨mem_univ i,hi⟩))).2)
  apply sum_lt_sum (fun i _ => (h i).1)
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hne
  exact ⟨i,mem_univ _,(h i).2 hi⟩

/-- Every single level of a real form with nonzero weights has
at most the size of the central layer. -/
theorem level_bound (a : α → ℝ) (ha : ∀ i, a i ≠ 0)
    (A : Finset (α → Bool)) (b : ℝ) (hb : ∀ x ∈ A, value a x = b) :
    A.card ≤ (Fintype.card α).choose (Fintype.card α / 2) := by
  classical
  let S := A.image (encode a)
  have antichain : IsAntichain (· ⊆ ·) (S : Set (Finset α)) := by
    intro X hX Y hY ne sub
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hY
    have lt := strict_value a ha (fun eq => ne (congrArg (encode a) eq)) sub
    rw [hb x hx,hb y hy] at lt
    exact lt_irrefl _ lt
  have h := antichain.sperner
  rw [show S.card = A.card from card_image_of_injOn (encode_injective a).injOn] at h
  exact h

def augmented (a : α → ℝ) : Option α → ℝ
  | none => -1
  | some i => a i

def extend (a : α → ℝ) (b : ℝ) (x : α → Bool) : Option α → Bool
  | none => decide (b + value a x = 1)
  | some i => x i

/-- Uniform two-point bound, including any real affine shift. -/
theorem boolean_bound (a : α → ℝ) (ha : ∀ i, a i ≠ 0)
    (b : ℝ) (A : Finset (α → Bool))
    (hA : ∀ x ∈ A, b + value a x = 0 ∨ b + value a x = 1) :
    A.card ≤ (Fintype.card α + 1).choose ((Fintype.card α + 1) / 2) := by
  classical
  have haug : ∀ i, augmented a i ≠ 0 := by
    rintro (_|i)
    · simp [augmented]
    · exact ha i
  have hinj : Function.Injective (extend a b) := by
    intro x y h
    exact funext fun i => congrFun h (some i)
  have h := level_bound (augmented a) haug (A.image (extend a b)) (-b) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    unfold value
    rw [Fintype.sum_option]
    change (if decide (b + value a x = 1) then (-1 : ℝ) else 0) + value a x = -b
    rcases hA x hx with h0|h1
    · have h1 : b + value a x ≠ 1 := by rw [h0]; exact zero_ne_one
      simp only [decide_eq_false h1,Bool.false_eq_true, if_false]
      linarith
    · simp only [decide_eq_true h1,if_true]
      linarith)
  rw [card_image_of_injOn hinj.injOn,Fintype.card_option] at h
  exact h

#print axioms boolean_bound
end
end GJ
