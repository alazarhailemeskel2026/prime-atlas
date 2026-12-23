import SparsePenaltyDeletion
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The two maxima in the sparse sampling induction

A test fixes the carrier, integer mask, width cap, price for omitted
levels, and multiplier of the penalty. The zero multiplier gives the
unpenalized case. The score of any fitted model lies in a finite set
depending on the carrier size and the two coefficients, even when the
carrier has large gaps. The maximum includes the zero choice and is
bounded by the width cap times the number of allowed starts.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset WeightedPoset WeightedDeletion
open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]
variable {A : Finset ℤ} {s : ℤ} {a : P → ℕ}

theorem sites_lower (ha : ∀ p, 0 < a p) (hf : Fits A s a) :
    Fintype.card P + 1 ≤ A.card := by
  let f := fun n : ℕ => s + (n : ℤ)
  have hinj : Function.Injective f := by
    intro n m e
    unfold f at e
    omega
  have h : (support a).image f ⊆ A := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hz
    obtain ⟨I, hi, rfl⟩ := mem_image.mp hn
    exact hf _ hi
  have hc := card_le_card h
  rw [card_image_of_injective _ hinj] at hc
  exact (support_bounds a ha).1.trans hc

theorem fitted_card (ha : ∀ p, 0 < a p) (hf : Fits A s a) :
    (ideals P).card ≤ A.card * width (ideals P) := by
  have he : (ideals P).card = ∑ z ∈ A, ((ideals P).filter fun I => rank s a I = z).card :=
    card_eq_sum_card_fiberwise (f := rank s a) hf
  rw [he]
  exact (sum_le_sum (fun z _ => rank_multiplicity (ideals P) a ha s z)).trans
    (by simp [sum_const])

theorem cut_cap (hf : Fits A s a) {C : Finset (Finset P)} (hc : Nested C) :
    cuts (loc A s a) C ≤ A.card := by
  refine cuts_le.mpr ?_
  intro _ _ K hk
  exact (Nat.sub_le _ _).trans (index_lt (hf K (hc.1 hk))).le

/-- Parameters for either maximum. -/
structure Test where
  sites : Finset ℤ
  mask : Finset ℤ
  cap : ℝ
  price : ℝ
  multiplier : ℝ
  cap_nonneg : 0 ≤ cap
  price_nonneg : 0 ≤ price
  multiplier_nonneg : 0 ≤ multiplier

namespace Test

variable (G : Test) {X Y : Set ℤ}

structure Valid (Y : Set ℤ) (a : P → ℕ) (s : ℤ) : Prop where
  positive : ∀ p, 0 < a p
  bound : (width (ideals P) : ℝ) ≤ G.cap
  allowed : Fits G.sites s a
  tests : ∀ I ∈ ideals P, ∀ w ∈ G.mask, rank s a I + w ∈ Y

def score (a : P → ℕ) (s : ℤ) : ℝ :=
  ((ideals P).card : ℝ) - G.multiplier * penalty G.sites s a G.price

theorem score_le (a : P → ℕ) (s : ℤ) : G.score a s ≤ ((ideals P).card : ℝ) :=
  sub_le_self _ (mul_nonneg G.multiplier_nonneg (penalty_nonneg _ _ _ G.price_nonneg))

inductive Feasible (Y : Set ℤ) : ℝ → Prop where
  | empty : Feasible Y 0
  | model {B : Type} [PartialOrder B] [Fintype B] {b : B → ℕ} {u : ℤ}
      (h : G.Valid Y b u) : Feasible Y (G.score b u)

private def values : Finset ℝ :=
  let n := G.sites.card
  insert 0 (((range (2 ^ n + 1)) ×ˢ ((range (n+1)) ×ˢ (range (n+1)))).image
    fun p => (p.1 : ℝ) - G.multiplier * ((p.2.1 : ℝ) + G.price * (p.2.2 : ℝ)))

private theorem score_mem {v : ℝ} (h : G.Feasible Y v) : v ∈ G.values := by
  cases h with
  | empty => exact mem_insert_self _ _
  | @model B ord fin b u hv =>
    obtain ⟨C, hc, _, hmin⟩ := minimizer G.sites u b G.price
    have hn := sites_lower hv.positive hv.allowed
    have hm : (ideals B).card ≤ 2 ^ G.sites.card := (support_bounds b hv.positive).2.2.trans
      (pow_le_pow_right₀ (by decide) (by omega))
    have hw := cut_cap hv.allowed hc
    let t := Fintype.card B + 1 - C.card
    have ht : t ≤ G.sites.card := (Nat.sub_le _ _).trans hn
    refine mem_insert_of_mem (mem_image.mpr
      ⟨((ideals B).card, cuts (loc G.sites u b) C, t), mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hm), mem_product.mpr
          ⟨mem_range.mpr (Nat.lt_succ_of_le hw), mem_range.mpr (Nat.lt_succ_of_le ht)⟩⟩, ?_⟩)
    rw [score, hmin]
    rfl

/-- No enumeration of poset presentations or of integer translations is needed. -/
theorem maximum_exists (Y : Set ℤ) :
    ∃ v, G.Feasible Y v ∧ ∀ w, G.Feasible Y w → w ≤ v := by
  let E := G.values.filter (G.Feasible Y)
  have hz : (0 : ℝ) ∈ E := mem_filter.mpr ⟨G.score_mem (.empty (Y := Y)), .empty⟩
  obtain ⟨v, hv, hm⟩ := E.exists_max_image id ⟨0, hz⟩
  exact ⟨v, (mem_filter.mp hv).2, fun w hw => hm w (mem_filter.mpr ⟨G.score_mem hw, hw⟩)⟩

def optimum (Y : Set ℤ) : ℝ := (G.maximum_exists Y).choose

theorem attained (Y : Set ℤ) : G.Feasible Y (G.optimum Y) :=
  (G.maximum_exists Y).choose_spec.1

theorem le_optimum {v : ℝ} (h : G.Feasible Y v) : v ≤ G.optimum Y :=
  (G.maximum_exists Y).choose_spec.2 v h

theorem optimum_nonneg (Y : Set ℤ) : 0 ≤ G.optimum Y := G.le_optimum .empty

def starts (Y : Set ℤ) := G.sites.filter fun z => ∀ w ∈ G.mask, z + w ∈ Y

theorem fits_starts (h : G.Valid Y a s) : Fits (G.starts Y) s a :=
  fun I hi => mem_filter.mpr ⟨h.allowed I hi, h.tests I hi⟩

/-- This bound uses only a single rank fiber and the admissible starts. -/
theorem optimum_le_starts (Y : Set ℤ) :
    G.optimum Y ≤ ((G.starts Y).card : ℝ) * G.cap := by
  have h := G.attained Y
  generalize G.optimum Y = v at h ⊢
  cases h with
  | empty => exact mul_nonneg (Nat.cast_nonneg _) G.cap_nonneg
  | @model B ord fin b u hv =>
    have hc := Nat.cast_le (α := ℝ) |>.mpr (fitted_card hv.positive (G.fits_starts hv))
    rw [Nat.cast_mul] at hc
    exact (G.score_le _ _).trans (hc.trans (mul_le_mul_of_nonneg_left hv.bound (Nat.cast_nonneg _)))

theorem optimum_cap (Y : Set ℤ) : G.optimum Y ≤ (G.sites.card : ℝ) * G.cap :=
  (G.optimum_le_starts Y).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) G.cap_nonneg)

theorem optimum_mono (h : X ⊆ Y) : G.optimum X ≤ G.optimum Y := by
  have hx := G.attained X
  generalize G.optimum X = v at hx ⊢
  cases hx with
  | empty => exact G.optimum_nonneg Y
  | model hv =>
    exact G.le_optimum (.model { hv with tests := fun I hi w hw => h (hv.tests I hi w hw) })

end Test

#print axioms fitted_card
#print axioms Test.maximum_exists
#print axioms Test.optimum_le_starts
#print axioms Test.optimum_mono
end SparsePenalty
