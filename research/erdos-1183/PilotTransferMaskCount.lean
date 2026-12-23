import PilotTransferMasks

/-!
# Counting the simultaneous tests at a fixed center and scale

The test set includes all intervals with a site within distance B^50
of a chosen center. We count a slightly larger range of mask sizes
than needed, allowing B^0.0005 added shifts. The number of choices of
these shifts is bounded by the number of lists padded with a blank.
-/

set_option autoImplicit false
open Finset Real
open scoped Classical
noncomputable section

namespace PilotTransfer

/-- The added shifts and the interval of ranks. -/
structure ShiftTest where
  U : Finset ℤ
  l : ℤ
  N : ℕ

namespace ShiftTest

/-- An interval close to the center u and a nonempty small subset
of the allowed integer shifts. -/
structure Valid (B : ℝ) (u : ℤ) (e : ShiftTest) : Prop where
  nonempty : e.U.Nonempty
  shifts : ∀ z ∈ e.U, 0 ≤ z ∧ (z : ℝ) ≤ B ^ 50
  small : (e.U.card : ℝ) ≤ B ^ (0.0005 : ℝ)
  lower : B ^ (0.09 : ℝ) ≤ e.N
  upper : (e.N : ℝ) ≤ B ^ 50
  near : ∃ z ∈ sites e.l e.N, |((z - u : ℤ) : ℝ)| ≤ B ^ 50

variable {B : ℝ} {u : ℤ} {e : ShiftTest} {A U : Finset ℤ}

/-- Each step either keeps the current set or inserts one more element. -/
private def choices (A : Finset ℤ) (m : ℕ) : Finset (Finset ℤ) :=
  Nat.rec (motive := fun _ => Finset (Finset ℤ)) {∅}
    (fun _ C => C ∪ A.biUnion fun z => C.image (insert z)) m

private theorem choices_zero (A : Finset ℤ) : choices A 0 = {∅} := rfl

private theorem choices_succ (A : Finset ℤ) (m : ℕ) :
    choices A (m + 1) = choices A m ∪ A.biUnion fun z => (choices A m).image (insert z) := rfl

private theorem choices_card (A : Finset ℤ) (m : ℕ) :
    (choices A m).card ≤ (A.card + 1) ^ m := by
  induction m with
  | zero => simp [choices_zero]
  | succ m ih =>
    rw [choices_succ]
    refine (card_union_le _ _).trans ?_
    calc
      _ ≤ (A.card + 1) ^ m + A.card * (A.card + 1) ^ m :=
        Nat.add_le_add ih (card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le.trans ih)
      _ = _ := by ring

private theorem mem_choices (m : ℕ) (hU : U ⊆ A) (hc : U.card ≤ m) :
    U ∈ choices A m := by
  induction m generalizing U with
  | zero =>
    have he : U = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    simp [he, choices_zero]
  | succ m ih =>
    rw [choices_succ]
    rcases U.eq_empty_or_nonempty with he | hn
    · exact mem_union_left _ (ih hU (by simp [he]))
    · obtain ⟨z, hz⟩ := hn
      have hc' : (U.erase z).card ≤ m := by
        rw [card_erase_of_mem hz]
        omega
      have he := ih ((erase_subset z U).trans hU) hc'
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨z, hU hz, mem_image.mpr ⟨_, he, insert_erase hz⟩⟩)

private def slots (B : ℝ) := ⌊B ^ 50⌋₊ + 1

private def starts (B : ℝ) (u : ℤ) := sites (u - 2 * slots B) (4 * slots B + 1)

private def countBound (B : ℝ) := ⌊B ^ (0.0005 : ℝ)⌋₊

private def enumeration (B : ℝ) (u : ℤ) : Finset ShiftTest :=
  ((choices (sites 0 (slots B)) (countBound B)) ×ˢ
    (starts B u ×ˢ range (slots B))).image fun a => ⟨a.1, a.2.1, a.2.2⟩

/-- Exact finite set of all eligible simultaneous tests. -/
def family (B : ℝ) (u : ℤ) : Finset ShiftTest :=
  (enumeration B u).filter (Valid B u)

private theorem slots_lt (B : ℝ) : B ^ 50 < (slots B : ℝ) := by
  simpa only [slots, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (B ^ 50)

private theorem Valid.start_mem (h : Valid B u e) : e.l ∈ starts B u := by
  obtain ⟨z, hz, hd⟩ := h.near
  obtain ⟨hl, hu⟩ := mem_sites.mp hz
  have hd' : |((z - u : ℤ) : ℝ)| ≤ (slots B : ℝ) := hd.trans (slots_lt B).le
  have hd'' : -(slots B : ℤ) ≤ z - u ∧ z - u ≤ (slots B : ℤ) := by
    exact_mod_cast abs_le.mp hd'
  have hn : e.N < slots B := by exact_mod_cast h.upper.trans_lt (slots_lt B)
  apply mem_sites.mpr
  omega

@[simp] theorem mem_family : e ∈ family B u ↔ Valid B u e := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  have hu : e.U ⊆ sites 0 (slots B) := by
    intro z hz
    obtain ⟨hl, hmax⟩ := h.shifts z hz
    have h' : z < (slots B : ℤ) := by exact_mod_cast hmax.trans_lt (slots_lt B)
    exact mem_sites.mpr ⟨hl, by omega⟩
  have hn : e.N < slots B := by exact_mod_cast h.upper.trans_lt (slots_lt B)
  exact mem_image.mpr ⟨(e.U, e.l, e.N), mem_product.mpr
    ⟨mem_choices _ hu (Nat.le_floor h.small), mem_product.mpr ⟨h.start_mem, mem_range.mpr hn⟩⟩, rfl⟩

private theorem family_card_nat (B : ℝ) (u : ℤ) :
    (family B u).card ≤ (slots B + 1) ^ countBound B * ((4 * slots B + 1) * slots B) := by
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  rw [card_product, card_product, card_range, starts, sites_card]
  apply Nat.mul_le_mul_right
  simpa only [sites_card] using choices_card (sites 0 (slots B)) (countBound B)

private theorem slots_bound (hb : 2 ≤ B) : 4 * (slots B : ℝ) + 1 ≤ B ^ 64 := by
  have hp : 0 < B := by linarith
  have h₁ := one_le_pow₀ (show 1 ≤ B by linarith) (n := 50)
  have h₂ : (slots B : ℝ) ≤ B ^ 50 + 1 := by
    simp only [slots, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have h₃ : (9 : ℝ) ≤ B ^ 14 :=
    le_trans (show (9 : ℝ) ≤ 2 ^ 14 by norm_num) (pow_le_pow_left₀ (by norm_num) hb _)
  calc
    _ ≤ 9 * B ^ 50 := by linarith
    _ ≤ B ^ 14 * B ^ 50 := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = _ := by rw [← pow_add]

private theorem family_card_pow (hb : 2 ≤ B) (u : ℤ) :
    ((family B u).card : ℝ) ≤ (B ^ 64) ^ (countBound B + 2) := by
  have hp : 0 < B := by linarith
  have h : ((family B u).card : ℝ) ≤
      ((slots B : ℝ) + 1) ^ countBound B * ((4 * slots B + 1) * slots B) := by
    exact_mod_cast family_card_nat B u
  apply h.trans
  have h₁ := slots_bound hb
  have h₂ : (slots B : ℝ) + 1 ≤ B ^ 64 := by linarith [Nat.cast_nonneg (α := ℝ) (slots B)]
  have h₃ : (slots B : ℝ) ≤ B ^ 64 := by linarith
  rw [pow_add, sq]
  gcongr

/-- A numerical exponential bound sufficient for the union bound.
All constants are uniform in the choice of center. -/
theorem family_card (hb : 2 ≤ B) (u : ℤ) :
    ((family B u).card : ℝ) ≤ exp (19200 * B ^ (0.011 : ℝ)) := by
  have hp : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  have hm : (countBound B : ℝ) + 2 ≤ 3 * B ^ (0.001 : ℝ) := by
    have h₁ : (countBound B : ℝ) ≤ B ^ (0.0005 : ℝ) := Nat.floor_le (by positivity)
    have h₂ : B ^ (0.0005 : ℝ) ≤ B ^ (0.001 : ℝ) := rpow_le_rpow_of_exponent_le hb' (by norm_num)
    have h₃ : 1 ≤ B ^ (0.001 : ℝ) := one_le_rpow hb' (by norm_num)
    linarith
  have hlog : log B ≤ 100 * B ^ (0.01 : ℝ) := by
    have h := log_le_sub_one_of_pos (rpow_pos_of_pos hp (0.01 : ℝ))
    rw [log_rpow hp] at h
    linarith
  apply (family_card_pow hb u).trans
  rw [← Real.log_le_iff_le_exp (by positivity), log_pow, log_pow, Nat.cast_add]
  norm_num
  calc
    _ ≤ 3 * B ^ (0.001 : ℝ) * (64 * (100 * B ^ (0.01 : ℝ))) := by
      exact mul_le_mul hm (mul_le_mul_of_nonneg_left hlog (by norm_num))
        (mul_nonneg (by norm_num) (log_nonneg hb')) (by positivity)
    _ = 19200 * (B ^ (0.001 : ℝ) * B ^ (0.01 : ℝ)) := by ring
    _ = _ := by rw [← rpow_add hp]; norm_num

end ShiftTest
#print axioms ShiftTest.mem_family
#print axioms ShiftTest.family_card

end PilotTransfer
