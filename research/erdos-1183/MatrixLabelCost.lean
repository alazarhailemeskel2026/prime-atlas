import MatrixLabelAffine
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite covers for words specified by affine floors

The domain of possible starts, steps and frequencies need not be finite.
A cost certifies an actual finite cover of the observed records. Conditional
covers can be multiplied, allowing later comparisons to depend on all
earlier data. The floor bound uses a different known center in each cell and
an inclusive integral error interval, so no genericity condition on phases
or ties is required.
-/

set_option autoImplicit false

namespace MatrixLabel
open Finset SignType
noncomputable section

variable {α β γ ι : Type*} {P Q : α → Prop} {f : α → β} {g : α → γ} {m n : ℕ}

/-- At most m distinct observations on the subfamily P. -/
def Cost (P : α → Prop) (f : α → β) (m : ℕ) : Prop :=
  ∃ A : Finset β, A.card ≤ m ∧ ∀ a, P a → f a ∈ A

namespace Cost

theorem bound (h : Cost P f m) (hm : m ≤ n) : Cost P f n := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨A,hA.trans hm,ha⟩

theorem restrict (h : Cost P f m) (hQ : ∀ a, Q a → P a) : Cost Q f m := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨A,hA,fun a hq => ha _ (hQ a hq)⟩

theorem precomp {δ : Type*} (h : Cost P f m) (x : δ → α) {R : δ → Prop}
    (hx : ∀ d, R d → P (x d)) : Cost R (fun d => f (x d)) m := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨A,hA,fun d hd => ha _ (hx d hd)⟩

theorem card_image [DecidableEq β] (h : Cost P f m)
    (S : Finset α) (hS : ∀ a ∈ S, P a) : (S.image f).card ≤ m := by
  obtain ⟨A,hA,ha⟩ := h
  exact le_trans (card_le_card (image_subset_iff.mpr fun a hm => ha _ (hS a hm))) hA

theorem single (h : ∀ x, P x → ∀ y, P y → f x = f y) : Cost P f 1 := by
  by_cases hp : ∃ x, P x
  · obtain ⟨x,hx⟩ := hp
    exact ⟨{f x}, by simp, fun y hy => mem_singleton.mpr (h y hy x hx)⟩
  · exact ⟨∅, by simp, fun x hx => (hp ⟨x,hx⟩).elim⟩

/-- The later description, and hence its cover, may depend on the earlier
observation. Only the final output need be retained. -/
theorem branch (h : Cost P f m)
    (k : ∀ b, Cost (fun a => P a ∧ f a = b) g n) : Cost P g (m * n) := by
  classical
  obtain ⟨A,hA,ha⟩ := h
  choose B hB hb using k
  refine ⟨A.biUnion B, ?_, ?_⟩
  · calc
      _ ≤ ∑ b ∈ A, (B b).card := card_biUnion_le
      _ ≤ ∑ _b ∈ A, n := sum_le_sum fun b _ => hB b
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right n hA
  · exact fun x hx => mem_biUnion.mpr ⟨f x,ha x hx,hb _ x ⟨hx,rfl⟩⟩

theorem determines (h : Cost P f m)
    (k : ∀ x, P x → ∀ y, P y → f x = f y → g x = g y) : Cost P g m := by
  rw [← Nat.mul_one m]
  exact h.branch fun _ => single fun x hx y hy => k x hx.1 y hy.1 (hx.2.trans hy.2.symm)

theorem pair (h : Cost P f m) (k : Cost P g n) :
    Cost P (fun x => (f x,g x)) (m * n) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := k
  exact ⟨A ×ˢ B, by rw [card_product]; exact Nat.mul_le_mul hA hB,
    fun x hx => mem_product.mpr ⟨ha _ hx,hb _ hx⟩⟩

theorem pi [Fintype ι] {u : ι → ℕ} {v : α → ι → β}
    (h : ∀ i, Cost P (fun x => v x i) (u i)) :
    Cost P v (∏ i, u i) := by
  classical
  choose A hA ha using h
  refine ⟨Fintype.piFinset A, ?_, fun x hx => Fintype.mem_piFinset.mpr fun i => ha i x hx⟩
  rw [Fintype.card_piFinset]
  exact prod_le_prod' fun i _ => hA i

theorem power [Fintype ι] {v : α → ι → β}
    (h : ∀ i, Cost P (fun x => v x i) m) :
    Cost P v (m ^ Fintype.card ι) := by
  simpa using pi (u := fun _ => m) (v := v) h

theorem bounded {v : α → ℤ} (h : ∀ x, P x → 0 ≤ v x ∧ v x < m) :
    Cost P v m := by
  refine ⟨Ico 0 (m : ℤ), ?_, fun x hx => mem_Ico.mpr (h _ hx)⟩
  rw [Int.card_Ico]
  omega

theorem interval {v : α → ℤ} (c : ℤ) (h : ∀ x, P x → |v x - c| ≤ (m : ℤ)) :
    Cost P v (2 * m + 1) := by
  refine ⟨Icc (c - m) (c + m), ?_, fun x hx => mem_Icc.mpr ?_⟩
  · rw [Int.card_Icc]; omega
  · have := abs_le.mp (h x hx)
    omega

theorem modulo (v : α → ℤ) (hm : 0 < m) :
    Cost P (fun x => v x % (m : ℤ)) m :=
  bounded fun x _ => ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Use affine comparisons on a possibly infinite family of inputs. -/
theorem affine (s : Finset ι) (u : ι → V → ℝ) (hu : ∀ i ∈ s, IsAffine (u i))
    (x : α → V)
    (hd : ∀ a, P a → ∀ b, P b →
      (∀ i ∈ s, sign (u i (x a)) = sign (u i (x b))) → f a = f b) :
    Cost P f (regions s.card (Module.finrank ℝ V)) := by
  have h : Cost P (fun a => signature s u (x a)) (regions s.card (Module.finrank ℝ V)) :=
    ⟨patterns s u, patterns_bound s u hu _ le_rfl,
      fun a _ => mem_patterns.mpr ⟨x a,rfl⟩⟩
  exact h.determines fun a ha b hb he => hd a ha b hb fun i hi => congrFun he ⟨i,hi⟩

/-- If the possible floors lie within R units of known centers, use only
2R+1 thresholds per coordinate, independent of the magnitudes of the centers. -/
theorem floors [Fintype ι] (u : ι → V → ℝ) (hu : ∀ i, IsAffine (u i))
    (x : α → V) (c : ι → ℤ) (R : ℕ)
    (hw : ∀ a, P a → ∀ i, |⌊u i (x a)⌋ - c i| ≤ (R : ℤ)) :
    Cost P (fun a i => ⌊u i (x a)⌋)
      (regions (Fintype.card ι * (2 * R + 1)) (Module.finrank ℝ V)) := by
  let S := (univ : Finset ι) ×ˢ Icc (-(R : ℤ)) R
  let v (p : ι × ℤ) (z : V) := u p.1 z - ((c p.1 + p.2 : ℤ) : ℝ)
  have hv : ∀ p ∈ S, IsAffine (v p) := by
    intro p _ z w t
    unfold v
    rw [hu]
    ring
  have hs : S.card = Fintype.card ι * (2 * R + 1) := by
    unfold S
    rw [card_product, card_univ, Int.card_Icc]
    congr 1
    omega
  rw [← hs]
  apply affine S v hv x
  intro a ha b hb he
  funext i
  have ht (z : ℤ) (hz : |z - c i| ≤ (R : ℤ)) :
      z ≤ ⌊u i (x a)⌋ ↔ z ≤ ⌊u i (x b)⌋ := by
    have hm : (i,z-c i) ∈ S := mem_product.mpr ⟨mem_univ _, mem_Icc.mpr (abs_le.mp hz)⟩
    have hh := MatrixLabel.sign_nonneg_iff (he _ hm)
    change 0 ≤ u i (x a) - ((c i + (z - c i) : ℤ) : ℝ) ↔
      0 ≤ u i (x b) - ((c i + (z - c i) : ℤ) : ℝ) at hh
    rwa [show c i + (z-c i) = z by omega, sub_nonneg, sub_nonneg, ← Int.le_floor,
      ← Int.le_floor] at hh
  exact le_antisymm ((ht _ (hw a ha i)).mp le_rfl) ((ht _ (hw b hb i)).mpr le_rfl)

end Cost

/-- Convert an error bound for a real quantity to one on its integer part. -/
theorem abs_floor_sub_le {x : ℝ} {c : ℤ} {R : ℕ} (h : |x - c| ≤ (R : ℝ)) :
    |⌊x⌋ - c| ≤ (R : ℤ) := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor
  · have ha : c - (R : ℤ) ≤ ⌊x⌋ := by
      rw [Int.le_floor]
      push_cast
      linarith
    omega
  · have hb : ⌊x⌋ ≤ c + (R : ℤ) := by
      rw [Int.floor_le_iff]
      push_cast
      linarith
    omega

theorem abs_floor_le {x : ℝ} {R : ℕ} (h : |x| ≤ (R : ℝ)) : |⌊x⌋| ≤ (R : ℤ) := by
  simpa only [sub_zero] using abs_floor_sub_le (c := 0) (by simpa using h)

#print axioms Cost.floors
#print axioms Cost.branch
#print axioms Cost.power

end
end MatrixLabel
