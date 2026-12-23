import SparsePenaltySampling
import SparsePenaltyRates

/-!
# Penalized and unpenalized trials

A single Bernoulli profile is used at all scales. The Boolean parameter
of a trial chooses the penalized maximum or the size maximum. Weak
shift weight gives the desired expectation bound directly. For the
other masks, the number of shifts is at most the integer part of X.
A mask of exactly that size suffices for the direct small-mean bound
on every shorter carrier.
-/

set_option autoImplicit false
noncomputable section
namespace SparsePenalty
open Finset PilotTransfer
open scoped Classical

def multiplier (C X : ℝ) (s : ℕ) := leading C X * rho ^ (s-1)

def trial (A S : Finset ℤ) (C : ℝ) (b : Bool) : Test where
  sites := A
  mask := S
  cap := scale A.card
  price := price A.card
  multiplier := if b then max 0 (multiplier C (scale A.card) S.card) else 0
  cap_nonneg := scale_nonneg _
  price_nonneg := price_nonneg _
  multiplier_nonneg := by split <;> simp

/-- The target expectation at the given length. -/
def target (C : ℝ) (n : ℕ) := C * scale n ^ 900

def Sparse (p : Profile) : Prop :=
  ∀ z, 0 ≤ p z ∧ p z ≤ rho ^ 200

variable {A S : Finset ℤ} {p : Profile} {C X : ℝ} {b : Bool}

theorem Sparse.unit (hp : Sparse p) : ∀ z, 0 ≤ p z ∧ p z ≤ 1 :=
  fun z => ⟨(hp z).1, (hp z).2.trans (pow_le_one₀ rho_pos.le rho_le)⟩

theorem trial_mult (S : Finset ℤ) (hA : 0 < A.card) (hc : 0 ≤ C) :
    (trial A S C true).multiplier = multiplier C (scale A.card) S.card := by
  have h := mul_nonneg (leading_nonneg hc (scale_one hA)) (pow_nonneg rho_pos.le (S.card-1))
  exact max_eq_right h

theorem trial_zero (A S : Finset ℤ) (C : ℝ) : (trial A S C false).multiplier = 0 := rfl

theorem trial_mult_le (A S : Finset ℤ) (hc : 0 ≤ C) (b : Bool) :
    (trial A S C b).multiplier ≤ C := by
  cases b
  · exact hc
  · apply max_le hc
    exact (mul_le_mul_of_nonneg_right (leading_le hc (scale_nonneg A.card))
      (pow_nonneg rho_pos.le _)).trans (mul_le_of_le_one_right hc (pow_le_one₀ rho_pos.le rho_le))

/-- The inductive target follows from the mean bound if retention of the
    entire mask is sufficiently rare. -/
theorem rare_mean (b : Bool) (hA : 0 < A.card) (hs : scale A.card * rho ^ S.card ≤ 1)
    (hp : Sparse p) (hc : 1 ≤ C) :
    (trial A S C b).mean p ≤ target C A.card := by
  let X := scale A.card
  have hx : 1 ≤ X := scale_one hA
  have hx' := zero_lt_one.trans_le hx
  have h := (trial A S C b).mean_bound hp.unit (fun z _ => (hp z).2)
  change _ ≤ X * ((A.card : ℝ) * (rho ^ 200) ^ S.card) at h
  have he : (rho ^ 200) ^ S.card = (rho ^ S.card) ^ 200 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hr : (A.card : ℝ) = X ^ 1000 := (scale_pow _).symm
  refine h.trans ?_
  calc
    _ = X ^ 801 * (X * rho ^ S.card) ^ 200 := by rw [hr, he, mul_pow]; ring
    _ ≤ X ^ 801 := mul_le_of_le_one_right (pow_nonneg hx'.le _)
      (pow_le_one₀ (mul_nonneg hx'.le (pow_nonneg rho_pos.le _)) hs)
    _ ≤ X ^ 900 := pow_le_pow_right₀ hx (by decide)
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg hx'.le _) hc

theorem rare_parent (hA : 0 < A.card) (hp : Sparse p) (hc : 1 ≤ C)
    (hs : rho ^ (S.card-1) < 1 / scale A.card) :
    (trial A S C true).mean p ≤ target C A.card := by
  have he := pow_le_pow_of_le_one rho_pos.le rho_le (Nat.sub_le S.card 1)
  refine rare_mean true hA ?_ hp hc
  rw [mul_comm]
  exact (le_div_iff₀ (scale_pos hA)).mp (he.trans hs.le)

theorem shifts_le {s : ℕ} (hx : 0 < X) (hs : 1 / X ≤ rho ^ (s-1)) :
    s ≤ ⌊X⌋₊ := by
  have h : (s : ℝ) ≤ 2 ^ (s-1) := by
    have hb : s-1+1 ≤ 2 ^ (s-1) := Nat.lt_two_pow_self
    exact_mod_cast (show s ≤ 2 ^ (s-1) by omega)
  have h' : (s : ℝ) * (1 / X) ≤ 1 := by
    refine (mul_le_mul h hs (by positivity) (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg zero_le_two rho_pos.le) rho_discount
  rw [mul_one_div, div_le_iff₀ hx, one_mul] at h'
  exact Nat.le_floor h'

theorem truncated_mean (hA : Near X A.card) (hp : Sparse p) (hc : 1 ≤ C)
    (hs : S.card = ⌊X⌋₊) : (trial A S C false).mean p ≤ target C A.card := by
  have hx : X ≤ 2 ^ S.card := by
    rw [hs]
    refine (Nat.lt_floor_add_one X).le.trans ?_
    exact_mod_cast (show ⌊X⌋₊ + 1 ≤ 2 ^ ⌊X⌋₊ from Nat.lt_two_pow_self)
  refine rare_mean false hA.nonempty ?_ hp hc
  refine (mul_le_mul_of_nonneg_right (hA.child_le.trans hx)
    (pow_nonneg rho_pos.le _)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg zero_le_two rho_pos.le) rho_discount

#print axioms trial_mult
#print axioms rare_mean
#print axioms rare_parent
#print axioms shifts_le
#print axioms truncated_mean
end SparsePenalty
