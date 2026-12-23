import LevelProductPartition
import LevelProductExceptions
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Terminal charges, logarithmic costs and counts

For each path, the product cost is bounded by the eighth power of
the persistent ideal count. Its logarithm admits a finer bound in
terms of the free part relative to the original persistent set.
The resulting leaf count also applies locally, on any collection of
levels where the active ideal count has a smaller bound.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

variable {P : Type} [Fintype P] [PartialOrder P]
variable {c e : Cell P} {p : Leaf P} {S : Finset (Leaf P)} {R : List (Finset P)}

/-- The portion of the final persistent factor which is free relative
to the initial persistent factor. -/
def Leaf.extra (p : Leaf P) (c : Cell P) := Free p.cell.H c.H

theorem Route.log_bound (h : Route c e R) :
    Real.log (psi R : ℝ) ≤
      4 * Real.log (1 + (e.H.card : ℝ)) + 4 * ((Free e.H c.H).card : ℝ) := by
  have hp : 0 < (product R : ℝ) := Nat.cast_pos.mpr (product_pos R)
  have hh : (product R : ℝ) ≤ ((e.H.card : ℝ) + 1) * 2^(Free e.H c.H).card := by
    exact_mod_cast h.first_and_free
  have ht := Real.log_le_log hp hh
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    add_comm (e.H.card : ℝ)] at ht
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hm := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (Free e.H c.H).card)
  rw [psi,Nat.cast_pow,Real.log_pow]
  norm_num
  linarith

namespace Partition
variable (h : Partition c S)
include h

theorem psi_le (hp : p ∈ S) : p.Ψ ≤ p.h ^ 8 := (h.route _ hp).psi_bound

theorem log_psi (hp : p ∈ S) :
    Real.log (p.Ψ : ℝ) ≤
      4 * Real.log (1 + (p.cell.H.card : ℝ)) + 4 * ((p.extra c).card : ℝ) :=
  (h.route _ hp).log_bound

theorem h_cost (hp : p ∈ S) : 1 / (p.h : ℝ)^8 ≤ p.cost := by
  apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (psi_pos p.path))
  rw [← Nat.cast_pow,Nat.cast_le]
  exact h.psi_le hp

theorem leaves_separated : Separated S Leaf.cell :=
  fun _ hp _ hq hne => h.separated hp hq hne

theorem atom_overlap (x : P) : (S.filter (fun p => x ∈ p.cell.Q)).card ≤ 2 :=
  moving_overlap h.leaves_separated (fun _ _ => Subset.rfl) x

theorem mass_bound (a : P → ℕ) :
    (∑ p ∈ S, mass a p.cell.Q) ≤ 2 * mass a univ :=
  moving_mass h.leaves_separated (fun _ _ => Subset.rfl) a

theorem atom_count : (∑ p ∈ S, p.cell.Q.card) ≤ 2 * Fintype.card P := by
  simpa [mass] using h.mass_bound (fun _ => 1)

theorem exceptional (hp : p ∈ S) {I : Finset P} (hi : I ∈ ideals P)
    (ht : p.cell.At I.card) (ho : I ∉ c.central) :
    ∃ x ∈ p.cell.H \ c.H, x ∉ p.extra c ∧ c.Exceptional I x ∧
      ∀ y ∈ c.H, x ≤ y ∨ y ≤ x → (y ∈ I ↔ x ∈ I) :=
  Cell.terminal_exception (h.inside hp) (h.terminal p hp) hi ht ho

end Partition

namespace Charged
variable (h : Charged c S)
include h

theorem reciprocal_psi : (∑ p ∈ S, 1 / (p.Ψ : ℝ)) ≤ 4 := h.bound

theorem reciprocal_h : (∑ p ∈ S, 1 / (p.h : ℝ)^8) ≤ 4 :=
  (sum_le_sum (fun _ hp => h.toPartition.h_cost hp)).trans h.bound

/-- Any subcollection with a uniform bound on its own persistent counts. -/
theorem card_subset {T : Finset (Leaf P)} {b : ℕ} (ht : T ⊆ S) (hb : ∀ p ∈ T, p.h ≤ b) :
    T.card ≤ 4 * b^8 := by
  have hsum : (∑ p ∈ T, p.cost) ≤ 4 :=
    (sum_le_sum_of_subset_of_nonneg ht (fun p _ _ => charge_nonneg p.path)).trans h.bound
  have he (p : Leaf P) (hp : p ∈ T) : (1 : ℝ) ≤ (b : ℝ)^8 * p.cost := by
    have hpos : 0 < (p.Ψ : ℝ) := Nat.cast_pos.mpr (psi_pos _)
    change (1 : ℝ) ≤ (b : ℝ)^8 * (1 / (p.Ψ : ℝ))
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hpos,one_mul,← Nat.cast_pow,Nat.cast_le]
    exact (h.toPartition.psi_le (ht hp)).trans (Nat.pow_le_pow_left (hb p hp) _)
  have hcount : (T.card : ℝ) ≤ 4 * (b : ℝ)^8 := by
    calc
      _ = ∑ _p ∈ T, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ T, (b : ℝ)^8 * p.cost := sum_le_sum he
      _ ≤ 4 * (b : ℝ)^8 := by
        rw [← mul_sum,mul_comm (4 : ℝ)]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
  exact_mod_cast hcount

theorem card_all : S.card ≤ 4 * D P ^ 8 :=
  h.card_subset Subset.rfl (fun p _ => p.cell.H_count_le_D)

theorem card_meeting (T : Finset ℕ) {b : ℕ} (hb : ∀ t ∈ T, J (U P t) ≤ b) :
    (S.filter (fun p => ∃ t ∈ T, p.cell.At t)).card ≤ 4 * b^8 := by
  apply h.card_subset (filter_subset _ _)
  intro p hp
  obtain ⟨t,ht,ht'⟩ := (mem_filter.mp hp).2
  exact (Cell.H_count_le ht').trans (hb t ht)

end Charged

#print axioms Route.log_bound
#print axioms Partition.exceptional
#print axioms Partition.atom_overlap
#print axioms Partition.mass_bound
#print axioms Charged.reciprocal_psi
#print axioms Charged.reciprocal_h
#print axioms Charged.card_all
#print axioms Charged.card_meeting

end LevelProduct
