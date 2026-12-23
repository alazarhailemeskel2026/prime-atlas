import PilotTransferDefs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting signs in progressions

This is the finite counting part of the corollary on forced words. A sign
is a Boolean, with true denoting the positive sign. The count is a sum
over positions, so even repeated labels contribute with multiplicity.
The block argument keeps one of each pair of halves and discards the
remainder. The small-step argument partitions *all* positions into
residue classes and loses no density.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace ForcedWord

abbrev Sign := ℕ → Bool
abbrev Effect := ℕ → Option Bool

/-- Word at start x, step d and length k in [0,N). -/
def Inside (N x d k : ℕ) : Prop := ∀ j < k, x + j*d < N

theorem inside_of_span {N x d k : ℕ} (h : x + PilotTransfer.apSpan d k ≤ N) :
    Inside N x d k := by
  intro j hj
  have he := Nat.mul_le_mul_right d (show j ≤ k - 1 by omega)
  unfold PilotTransfer.apSpan at h
  omega

theorem Inside.sub {N x d k i u : ℕ} (h : Inside N x d k) (hi : i + u ≤ k) :
    Inside N (x + i*d) d u := by
  intro j hj
  simpa only [Nat.add_mul, Nat.add_assoc] using h (i+j) (by omega)

/-- Sum a real-valued observable along a finite progression. -/
def total (f : ℕ → ℝ) (x d k : ℕ) : ℝ :=
  ∑ j ∈ range k, f (x + j*d)

def mark (P : Prop) : ℝ := if P then 1 else 0

theorem mark_nonneg (P : Prop) : 0 ≤ mark P := by
  unfold mark
  split <;> norm_num

def count (s : Sign) (b : Bool) := total (fun n => mark (s n = b))

/-- Real density lower bound simultaneously for both signs. -/
def Balanced (s : Sign) (a : ℝ) (x d k : ℕ) : Prop :=
  ∀ b, a * k ≤ count s b x d k

def favored (s : Sign) (ξ : Effect) : Sign := fun n => (ξ n).getD (s n)

variable {N x d k i u r : ℕ} {s : Sign} {a : ℝ}

theorem total_add (f : ℕ → ℝ) (x d k l : ℕ) :
    total f x d (k+l) = total f x d k + total f (x + k*d) d l := by
  simp only [total, sum_range_add, Nat.add_mul, Nat.add_assoc]

theorem total_nonneg {f : ℕ → ℝ} (h : ∀ n, 0 ≤ f n) (x d k : ℕ) :
    0 ≤ total f x d k := sum_nonneg fun _ _ => h _

theorem total_sub {f : ℕ → ℝ} (h : ∀ n, 0 ≤ f n) (hi : i + u ≤ k) :
    total f (x + i*d) d u ≤ total f x d k := by
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hi
  rw [hv, total_add, total_add f x d i u]
  exact le_trans (le_add_of_nonneg_left (total_nonneg h _ _ _))
    (le_add_of_nonneg_right (total_nonneg h _ _ _))

theorem count_sub (s : Sign) (b : Bool) (hi : i + u ≤ k) :
    count s b (x + i*d) d u ≤ count s b x d k :=
  total_sub (fun _ => mark_nonneg _) hi

theorem Balanced.weaken {a' : ℝ} (h : Balanced s a x d k) (ha : a' ≤ a) :
    Balanced s a' x d k := fun b =>
  (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans (h b)

/-- If the start of a selected half lies anywhere in its block, the
count on the whole block majorizes the count on that half. -/
theorem blocks_count {n : ℕ} (b : Bool)
    (h : ∀ j < n, ∃ i ≤ u, Balanced s a (x + (j*(2*u) + i)*d) d u) :
    n * (a * u) ≤ count s b x d (n * (2*u)) := by
  induction n with
  | zero => simp [count, total]
  | succ n ih =>
    obtain ⟨v, hv, hh⟩ := h n (Nat.lt_succ_self n)
    have hb : a * u ≤ count s b (x + n*(2*u)*d) d (2*u) := by
      rw [Nat.add_mul, ← Nat.add_assoc] at hh
      exact (hh b).trans (count_sub s b (show v + u ≤ 2*u by omega))
    rw [Nat.succ_mul, count, total_add, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add (ih fun j hj => h j (by omega)) hb

/-- The selected halves cover at least one quarter of the word,
even when the remainder has almost the size of a full block. -/
theorem quarter (hu : 0 < u) (hk : 2*u ≤ k) :
    k ≤ 4 * ((k / (2*u)) * u) := by
  have hp : 0 < 2*u := by omega
  have he := Nat.mod_add_div k (2*u)
  have hm := Nat.mod_lt k hp
  have hq : 1 ≤ k / (2*u) := (Nat.le_div_iff_mul_le hp).mpr (by simpa)
  have hle := Nat.mul_le_mul_left (2*u) hq
  rw [Nat.mul_one] at hle
  rw [show 4 * (k / (2*u) * u) = 2 * ((2*u) * (k / (2*u))) by ring]
  omega

theorem blocks (ha : 0 ≤ a) (hu : 0 < u) (hk : 2*u ≤ k)
    (h : ∀ j < k / (2*u), ∃ i ≤ u, Balanced s a (x + (j*(2*u) + i)*d) d u) :
    Balanced s (a / 4) x d k := by
  intro b
  have he : (k:ℝ) ≤ 4 * ((↑(k / (2*u)):ℝ) * u) := by exact_mod_cast quarter hu hk
  calc
    _ ≤ a / 4 * (4 * ((↑(k / (2*u)):ℝ) * u)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = (↑(k / (2*u)):ℝ) * (a * u) := by ring
    _ ≤ _ := (blocks_count b h).trans (by
      simpa only [Nat.zero_mul, Nat.add_zero] using
        count_sub (x := x) (d := d) (i := 0) s b
          (show 0 + k / (2*u) * (2*u) ≤ k by
            simpa only [zero_add] using Nat.div_mul_le_self k (2*u)))

/-- Number of indices congruent to i modulo r. -/
def lengthAt (k r i : ℕ) : ℕ := (k + r - 1 - i) / r

theorem lt_lengthAt {j : ℕ} (hi : i < r) :
    j < lengthAt k r i ↔ i + j*r < k := by
  rw [lengthAt, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le (by omega : 0 < r),
    Nat.succ_mul]
  omega

theorem Inside.residue (h : Inside N x d k) (hi : i < r) :
    Inside N (x + i*d) (r*d) (lengthAt k r i) := by
  intro j hj
  simpa only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using
    h (i + j*r) ((lt_lengthAt hi).mp hj)

/-- Reindex by residue, retaining short final rows. -/
theorem total_residues (f : ℕ → ℝ) (hr : 0 < r) :
    total f x d k =
      ∑ i ∈ range r, total f (x + i*d) (r*d) (lengthAt k r i) := by
  have hm : Set.MapsTo (fun j => j % r) (range k) (range r) :=
    fun j _ => mem_range.mpr (Nat.mod_lt j hr)
  unfold total
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  symm
  refine sum_bij (fun j _ => i+j*r) ?_ ?_ ?_ ?_
  · intro j hj
    refine mem_filter.mpr ⟨mem_range.mpr ((lt_lengthAt hi').mp (mem_range.mp hj)), ?_⟩
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi']
  · intro j _ l _ h
    exact Nat.eq_of_mul_eq_mul_right hr (Nat.add_left_cancel h)
  · intro j hj
    obtain ⟨hjk, he⟩ := mem_filter.mp hj
    have ht : i + j/r*r = j := by rw [← he, Nat.mul_comm (j/r), Nat.mod_add_div]
    exact ⟨j/r, mem_range.mpr ((lt_lengthAt hi').mpr (by rw [ht]; exact mem_range.mp hjk)), ht⟩
  · intro j _
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem lengths_sum (k : ℕ) (hr : 0 < r) :
    (∑ i ∈ range r, (lengthAt k r i : ℝ)) = k := by
  simpa only [total, sum_const, card_range, nsmul_eq_mul, mul_one] using
    (total_residues (x := 0) (d := 1) (k := k) (fun _ => 1) hr).symm

theorem residues (hr : 0 < r)
    (h : ∀ i < r, Balanced s a (x + i*d) (r*d) (lengthAt k r i)) :
    Balanced s a x d k := by
  intro b
  unfold count
  rw [total_residues _ hr]
  exact le_trans (by rw [← mul_sum, lengths_sum _ hr])
    (sum_le_sum fun i hi => h i (mem_range.mp hi) b)

theorem lengthAt_lower (hi : i < r) (hk : u * r ≤ k) :
    u ≤ lengthAt k r i :=
  (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by omega)

#print axioms blocks
#print axioms residues

end ForcedWord
