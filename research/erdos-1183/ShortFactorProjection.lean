import ShortFactorRows
import ShortFactorAverage
import Mathlib.Data.Nat.Choose.Basic

/-!
# Iterating the deletion bound

For a finite family A on w coordinates assume that all projections
have sum of truncated fiber sizes at most j+2T per row, where j is
the number of retained coordinates. Delete down to s coordinates,
then use the product bound. The result is an integer identity with
the denominator cleared.
-/

set_option autoImplicit false
namespace ShortFactor
namespace Rows
open Finset

private theorem restore {a b j T s N : ℕ}
    (h₁ : a * (j+1) ≤ (j+1+2*T) * b)
    (h₂ : b * (2*T+s).choose s ≤ N^s * (2*T+j).choose j) :
    a * (2*T+s).choose s ≤ N^s * (2*T+(j+1)).choose (j+1) := by
  apply le_of_mul_le_mul_right _ (Nat.succ_pos j)
  calc
    _ = a * (j+1) * (2*T+s).choose s := mul_right_comm a _ _
    _ ≤ (j+1+2*T) * b * (2*T+s).choose s := Nat.mul_le_mul_right _ h₁
    _ = (2*T+j+1) * (b * (2*T+s).choose s) := by ring
    _ ≤ (2*T+j+1) * (N^s * (2*T+j).choose j) := Nat.mul_le_mul_left _ h₂
    _ = N^s * ((2*T+j+1) * (2*T+j).choose j) := by ring
    _ = _ := by
      rw [Nat.succ_mul_choose_eq, ← mul_assoc, ← Nat.add_assoc (2*T) j 1]

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β] [Inhabited β]
variable {T N s L : ℕ} {A : Finset (ι → β)}

private theorem shrink (hT : Fintype.card ι ≤ T)
    (hcut : ∀ j ≤ Fintype.card ι, s < j → 8*T < j*L)
    (hN : ∀ i : ι, (A.image (fun x => x i)).card ≤ N)
    (hf : ∀ U : Finset ι, ∀ x ∈ rows A U,
      (∑ i ∈ U, min (fiber (rows A U) i x).card (L+1)) ≤ U.card + 2*T)
    (S : Finset ι) (hs : s ≤ S.card) :
    (rows A S).card * (2*T+s).choose s ≤ N^s * (2*T+S.card).choose S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases hs.eq_or_lt with he | h
    · rw [← he]
      have hb := base hN S
      rw [← he] at hb
      exact Nat.mul_le_mul_right _ hb
    have hj := card_le_univ S
    have hc : 2*(S.card+2*T) ≤ S.card * (L+1) := by
      have hh := hcut S.card hj h
      rw [Nat.mul_succ]
      omega
    obtain ⟨i,hi,ha⟩ := deletion (rows A S) S drop (by omega) (by omega) hc (hf S)
    rw [drop_rows] at ha
    have he : S.card = (S.erase i).card + 1 := by
      rw [card_erase_of_mem hi]
      omega
    have hb := ih _ (erase_ssubset hi) (show s ≤ (S.erase i).card by omega)
    rw [he] at ha ⊢
    exact restore ha hb

/-- The binomial ratio form for every family satisfying the local
fiber inequality. -/
theorem count (hT : Fintype.card ι ≤ T) (hL : 0 < L)
    (hN : ∀ i : ι, (A.image (fun x => x i)).card ≤ N)
    (hf : ∀ U : Finset ι, ∀ x ∈ rows A U,
      (∑ i ∈ U, min (fiber (rows A U) i x).card (L+1)) ≤ U.card + 2*T) :
    let w := Fintype.card ι
    let s := min w ((8*T+L-1)/L)
    A.card * (2*T+s).choose s ≤ N^s * (2*T+w).choose w := by
  let w := Fintype.card ι
  let s := min w ((8*T+L-1)/L)
  have hcut (j) (hj : j ≤ w) (h : s < j) : 8*T < j*L := by
    have h₁ : (8*T+L-1)/L < j := (min_lt_iff.mp h).resolve_left (not_lt_of_ge hj)
    have h₂ := (Nat.div_lt_iff_lt_mul hL).mp h₁
    omega
  have hs : s ≤ (univ : Finset ι).card := by
    rw [card_univ]
    exact min_le_left _ _
  simpa only [all_rows,card_univ] using shrink hT hcut hN hf univ hs

/-- Monotonicity gives a uniform count independent of the actual width. -/
theorem simplify {w a : ℕ} (hw : w ≤ T) (hn : 0 < N) (hs : s ≤ (8*T+L-1)/L)
    (h : a * (2*T+s).choose s ≤ N^s * (2*T+w).choose w) :
    a ≤ N^((8*T+L-1)/L) * (3*T).choose T := by
  have h₁ : 1 ≤ (2*T+s).choose s := Nat.choose_pos (by omega)
  have h₂ : (2*T+w).choose w ≤ (3*T).choose T := by
    rw [← Nat.choose_symm_add,show 3*T = 2*T+T by omega,
      ← Nat.choose_symm_add (a := 2*T) (b := T)]
    exact Nat.choose_le_choose _ (by omega)
  have h₃ : a ≤ a * (2*T+s).choose s := by simpa using Nat.mul_le_mul_left a h₁
  exact (h₃.trans h).trans (Nat.mul_le_mul (Nat.pow_le_pow_right hn hs) h₂)

#print axioms count
#print axioms simplify
end Rows
end ShortFactor
