import MatrixLabelSample
import MatrixLabelDyadic
import GeoLabelRates
import Mathlib.Order.Interval.Finset.Nat

/-!
# Matrix observations at fourth powers

A table specifies normalized frequencies, the scale parameters of
Section 11, and a deterministic rule for each class. The rule may
depend on length and exponent. We translate the signed-offset version
of a matrix sample back to the original nonnegative positions and
bound the number of active exponents before and after the cutoff.
-/

set_option autoImplicit false

namespace GeoLabel

open MatrixLabel Finset Real

noncomputable section

/-- Fixed normalized frequencies in each row. The first retained exponent
is positive, as in the construction. -/
structure Table (σ γ : Type*) where
  first : ℕ
  positive : 1 ≤ first
  scale : ℕ → Scale
  xi : ℕ → σ → ℝ
  zeta : ℕ → σ → σ → ℝ
  xi_le : ∀ j l, |xi j l| ≤ 1
  zeta_le : ∀ j a l, |zeta j a l| ≤ 1
  mark : ℕ → ℕ → (σ → ℤ) → (σ → ℤ) → γ

namespace Table

variable {σ γ α : Type*} (M : Table σ γ) {L m U : ℕ}

/-- Samples are based at position z when using signed offsets. -/
def sample (x d z j : ℕ) : Sample σ :=
  ⟨Grid.actual ((x:ℝ) + z*(d:ℝ)) d (j^4), M.xi j, M.zeta j⟩

theorem valid (x d z j : ℕ) : (M.sample x d z j).Valid :=
  ⟨M.xi_le j, M.zeta_le j⟩

def early (U : ℕ) : Finset ℕ :=
  (Icc 1 U).filter (fun j => M.first ≤ j ∧ j^4 ≤ U)

def later (U m : ℕ) : Finset ℕ :=
  (Icc 1 (m^2)).filter (fun j => M.first ≤ j ∧ U < j^4 ∧ j^4 ≤ m^2)

private theorem self_le_fourth (j : ℕ) : j ≤ j^4 := by
  by_cases hj : 1 ≤ j
  · exact le_self_pow₀ hj (by decide)
  · omega

theorem early_iff {j : ℕ} : j ∈ M.early U ↔ M.first ≤ j ∧ j^4 ≤ U := by
  rw [early, mem_filter]
  exact and_iff_right_of_imp (fun h => mem_Icc.mpr
    ⟨M.positive.trans h.1, (self_le_fourth j).trans h.2⟩)

theorem later_iff {j : ℕ} :
    j ∈ M.later U m ↔ M.first ≤ j ∧ U < j^4 ∧ j^4 ≤ m^2 := by
  rw [later, mem_filter]
  exact and_iff_right_of_imp (fun h => mem_Icc.mpr
    ⟨M.positive.trans h.1, (self_le_fourth j).trans h.2.2⟩)

theorem later_card (U m : ℕ) : Fintype.card ↥(M.later U m) ≤ m^2 := by
  rw [Fintype.card_coe]
  exact (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)

theorem fourth_index {x : ℝ} (hx : 0 ≤ x) :
    (x^4)^(0.25:ℝ) = x := by
  rw [← rpow_natCast_mul hx, show ((4:ℕ):ℝ)*0.25 = 1 by norm_num, rpow_one]

/-- Any subset of fourth powers below u has at most u^(1/4) elements. -/
theorem fourth_count (S : Finset ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hs : ∀ j ∈ S, 1 ≤ j ∧ (j:ℝ)^4 ≤ u) :
    (S.card:ℝ) ≤ u^(0.25:ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · rw [card_empty, Nat.cast_zero]
    exact rpow_nonneg hu _
  let j := S.max' hn
  have hm : S ⊆ Icc 1 j :=
    fun r hr => mem_Icc.mpr ⟨(hs r hr).1, S.le_max' r hr⟩
  have hc : S.card ≤ j := (card_le_card hm).trans (by rw [Nat.card_Icc]; omega)
  apply (Nat.cast_le.mpr hc).trans
  have hl := rpow_le_rpow (by positivity) (hs j (S.max'_mem hn)).2
    (by norm_num : (0:ℝ) ≤ 0.25)
  rwa [fourth_index (Nat.cast_nonneg _)] at hl

theorem early_card (hu : U ≤ 2*m) :
    (Fintype.card ↥(M.early U):ℝ) ≤ 2 * (m:ℝ)^(0.25:ℝ) := by
  rw [Fintype.card_coe]
  have h (j) (hj : j ∈ M.early U) : 1 ≤ j ∧ (j:ℝ)^4 ≤ 2 * (m:ℝ) := by
    obtain ⟨h₁, h₂⟩ := M.early_iff.mp hj
    exact ⟨M.positive.trans h₁, by exact_mod_cast h₂.trans hu⟩
  apply (fourth_count _ (by positivity) h).trans
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num : (0.25:ℝ) ≤ 1)).trans_eq (rpow_one _)

variable [Fintype σ]

def value (x d z j : ℕ) : Letter σ :=
  (M.sample x d z j).letter (M.scale j) 0

def letters (x d : α → ℕ) (a : α) (z j : ℕ) (_ : M.first ≤ j) : Letter σ :=
  M.value (x a) (d a) z j

def classes (x d len : α → ℕ) (U : ℕ) (a : α) (j : ↥(M.early U)) :=
  let s := M.sample (x a) (d a) 0 j.val
  M.mark (len a) j.val (s.x (M.scale j.val) 0) (s.h (M.scale j.val))

private theorem same_ticks {x d j z w : ℕ} {p q : ℤ}
    (ht : (M.sample x d z j).grid.ticks p = (M.sample x d w j).grid.ticks q) :
    (M.sample x d z j).letter (M.scale j) p = (M.sample x d w j).letter (M.scale j) q := by
  have hx : (M.sample x d z j).x (M.scale j) p = (M.sample x d w j).x (M.scale j) q := by
    funext t
    exact congrArg (fun n : ℤ => ⌊M.xi j t * (n:ℝ)⌋ % ((M.scale j).Q:ℤ)) ht
  have hy (a : σ) : (M.sample x d z j).Y (M.scale j) p a =
      (M.sample x d w j).Y (M.scale j) q a := by
    funext t
    exact congrArg (fun n : ℤ => ⌊M.zeta j a t * (n:ℝ)⌋ % ((M.scale j).P:ℤ)) ht
  refine Prod.ext hx (Prod.ext ?_ (congrArg (fun n : ℤ => n % 2) ht))
  funext a
  change (M.sample x d z j).z (M.scale j) p a = (M.sample x d w j).z (M.scale j) q a
  rw [Sample.z, Sample.z, hy a, hx]

theorem shift (x d j : ℕ) (i z : Fin L) :
    (M.sample x d i.val j).letter (M.scale j) (MatrixLabel.offset i z) =
    M.value x d z.val j := by
  have ht : (M.sample x d i.val j).grid.ticks (MatrixLabel.offset i z) =
      (M.sample x d z.val j).grid.ticks 0 := by
    change (Grid.actual ((x:ℝ) + i.val * (d:ℝ)) d (j^4)).ticks (MatrixLabel.offset i z) =
      (Grid.actual ((x:ℝ) + z.val * (d:ℝ)) d (j^4)).ticks 0
    rw [Grid.ticks_shift, ← MatrixLabel.offset_self z, Grid.ticks_shift]
  exact M.same_ticks ht

/-- The matrix word is constant at every retained index above the
ordinary cutoff because its rounded argument is constant there. -/
def Ordinary (x d len : α → ℕ) (m : ℕ) (P : α → Prop) : Prop :=
  ∀ a, P a → ∀ j ≥ M.first, (m:ℝ)^(1.001:ℝ) < ((j^4:ℕ):ℝ) →
    ∀ z < len a, ∀ w < len a,
      Grid.nearest (j^4) ((x a:ℝ) + z * (d a:ℝ)) =
        Grid.nearest (j^4) ((x a:ℝ) + w * (d a:ℝ))

theorem value_of_rounding {x d j z w : ℕ}
    (h : Grid.nearest (j^4) ((x:ℝ) + z * (d:ℝ)) =
      Grid.nearest (j^4) ((x:ℝ) + w * (d:ℝ))) :
    M.value x d z j = M.value x d w j := by
  have ht : (M.sample x d z j).grid.ticks 0 = (M.sample x d w j).grid.ticks 0 := by
    simp only [sample, Grid.actual_ticks, Int.cast_zero, zero_mul, add_zero, h]
  exact M.same_ticks ht

#print axioms early_card
#print axioms later_card
#print axioms shift
#print axioms value_of_rounding

end Table

end
end GeoLabel
