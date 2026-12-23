import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-!
# Residues in a full window

Index an interval of d integer starts from zero. The given residue
is that of the offset, so translating the interval has no effect on
the cardinality estimates.
-/

set_option autoImplicit false

namespace MatrixFreq
open Finset

def residue (d D b : ℕ) : Finset ℕ := (range d).filter fun i => i % D = b % D
def terms (d D b : ℕ) := (d - 1 - b%D)/D + 1

variable {d D : ℕ}

theorem step_injective (b : ℕ) (hD : 0 < D) :
    Function.Injective (fun j : ℕ => b%D + j*D) := by
  intro i j h
  exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_left_cancel h)

theorem residue_eq (b : ℕ) (hD : 0 < D) (hd : D ≤ d) :
    residue d D b = (range (terms d D b)).image (fun j => b%D + j*D) := by
  ext i
  simp only [residue,mem_filter,mem_range,mem_image,terms,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hD]
  have hb := Nat.mod_lt b hD
  constructor
  · rintro ⟨hi,he⟩
    refine ⟨i/D,?_,?_⟩
    · have hi' := Nat.mod_add_div i D
      rw [mul_comm D] at hi'
      omega
    · rw [← he,mul_comm,Nat.mod_add_div]
  · rintro ⟨j,hj,rfl⟩
    exact ⟨by omega,by rw [Nat.add_mul_mod_self_right,Nat.mod_mod]⟩

theorem card_residue (b : ℕ) (hD : 0 < D) (hd : D ≤ d) :
    (residue d D b).card = terms d D b := by
  rw [residue_eq b hD hd,card_image_of_injective _ (step_injective b hD),card_range]

theorem residue_size (b : ℕ) (hD : 0 < D) (hd : D ≤ d) :
    d ≤ 2 * ((residue d D b).card * D) ∧ (residue d D b).card * D ≤ 2*d := by
  let q := (d - 1 - b%D) / D
  rw [card_residue b hD hd,terms,Nat.succ_mul q D]
  have hlo : q * D ≤ d - 1 - b%D := (Nat.le_div_iff_mul_le hD).mp le_rfl
  have hup : d - 1 - b%D < (q+1) * D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul q D] at hup
  have hb := Nat.mod_lt b hD
  change d ≤ 2*(q*D + D) ∧ q*D + D ≤ 2*d
  omega

theorem residue_one (d b : ℕ) : residue d 1 b = range d := by
  ext
  simp only [residue,mem_filter,mem_range]
  omega

#print axioms residue_eq
#print axioms residue_size
end MatrixFreq
