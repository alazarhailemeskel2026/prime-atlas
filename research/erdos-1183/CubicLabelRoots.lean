import CubicLabelDigits
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-!
# The roots of the supply polynomial

A prime other than 3 dividing n²+n+1 is 1 modulo 3. For every prime
power, after fixing one root modulo that power each other root is
either the same residue or the complementary residue. This follows by
factoring the difference of two polynomial values. The only possible
common prime of both factors is 3, and 9 never divides a value.
The proof gives a finite root count in a full interval without lifting
roots individually.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel.Supply
open Finset

def poly (n : ℕ) : ℕ := n ^ 2 + n + 1

variable {n m p e N : ℕ}

lemma poly_pos (n : ℕ) : 0 < poly n := Nat.succ_pos _

lemma poly_le (h : n < N) : poly n ≤ N ^ 2 := by
  calc
    _ ≤ poly n + n := Nat.le_add_right _ _
    _ = (n + 1) ^ 2 := by unfold poly; ring
    _ ≤ _ := Nat.pow_le_pow_left h _

lemma prime_residue (hp : p.Prime) (hp' : p ≠ 3) (h : p ∣ poly n) : p % 3 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hx : (n : ZMod p) ^ 2 + n + 1 = 0 := by
    have h' := (ZMod.natCast_eq_zero_iff _ _).mpr h
    unfold poly at h'
    push_cast at h'
    exact h'
  have h₃ : (n : ZMod p) ^ 3 = 1 := by
    calc
      _ = ((n : ZMod p) ^ 2 + n + 1) * (n - 1) + 1 := by ring
      _ = 1 := by rw [hx, zero_mul, zero_add]
  have h₀ : (n : ZMod p) ≠ 0 := by
    intro hz
    simp [hz] at h₃
  have h₁ : (n : ZMod p) ≠ 1 := by
    intro ho
    have hzero : ((3 : ℕ) : ZMod p) = 0 := by
      rw [ho] at hx
      convert hx using 1
      norm_num
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    exact hp' (((Nat.dvd_prime Nat.prime_three).mp hdiv).resolve_left hp.ne_one)
  have ho := (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h₃)
  have hor : orderOf (n : ZMod p) = 3 :=
    ho.resolve_left (fun h => h₁ (orderOf_eq_one_iff.mp h))
  have hd := ZMod.orderOf_dvd_card_sub_one h₀
  rw [hor] at hd
  have := hp.two_le
  omega

lemma no_nine (n : ℕ) : ¬9 ∣ poly n := by
  have small : ∀ j : Fin 9, ¬9 ∣ poly j.val := by decide
  have h := Nat.mod_modEq n 9
  have he : poly (n % 9) ≡ poly n [MOD 9] := ((h.pow 2).add h).add_right 1
  intro hd
  exact small ⟨n % 9, Nat.mod_lt n (by decide)⟩ ((he.dvd_iff dvd_rfl).mpr hd)

/-- A common prime divisor of the two factors of a difference must divide 3. -/
lemma common_root_prime (hp : p.Prime) (h : p ∣ poly n)
    (hd : p ∣ 2 * n + 1) : p = 3 := by
  have hm : p ∣ (2 * n + 1) ^ 2 + 3 := by
    rw [show (2 * n + 1) ^ 2 + 3 = 4 * poly n by unfold poly; ring]
    exact dvd_mul_of_dvd_right h _
  have h3 := (Nat.dvd_add_iff_right (dvd_pow hd (by decide : (2 : ℕ) ≠ 0))).mpr hm
  exact ((Nat.dvd_prime Nat.prime_three).mp h3).resolve_left hp.ne_one

lemma roots_ordered (hp : p.Prime) (he : 0 < e) (hle : n ≤ m)
    (hn : p ^ e ∣ poly n) (hm : p ^ e ∣ poly m) :
    n ≡ m [MOD p ^ e] ∨ p ^ e ∣ n + m + 1 := by
  have hex : poly m = poly n + (m - n) * (n + m + 1) := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_sub_cancel_left]
    unfold poly
    ring
  have hprod : p ^ e ∣ (m - n) * (n + m + 1) :=
    (Nat.dvd_add_iff_right hn).mpr (hex ▸ hm)
  rw [Nat.modEq_iff_dvd' hle]
  by_cases hdiff : p ∣ m - n
  · by_cases hsum : p ∣ n + m + 1
    · have hder : p ∣ 2 * n + 1 := by
        apply (Nat.dvd_add_iff_right hdiff).mpr
        rwa [show m - n + (2 * n + 1) = n + m + 1 by omega]
      have hp3 := common_root_prime hp ((dvd_pow_self p he.ne').trans hn) hder
      subst p
      rcases eq_or_ne e 1 with h | h
      · left
        simpa [h] using hdiff
      · exact (no_nine n ((pow_dvd_pow 3 (show 2 ≤ e by omega)).trans hn)).elim
    · exact Or.inl (((hp.coprime_iff_not_dvd.mpr hsum).pow_left e).dvd_of_dvd_mul_right hprod)
  · exact Or.inr (((hp.coprime_iff_not_dvd.mpr hdiff).pow_left e).dvd_of_dvd_mul_left hprod)

lemma two_roots (hp : p.Prime) (he : 0 < e)
    (hn : p ^ e ∣ poly n) (hm : p ^ e ∣ poly m) :
    n ≡ m [MOD p ^ e] ∨ p ^ e ∣ n + m + 1 := by
  rcases le_total n m with h | h
  · exact roots_ordered hp he h hn hm
  · rw [Nat.ModEq.comm, add_comm n m]
    exact roots_ordered hp he h hm hn

def roots (N p e : ℕ) := (range N).filter fun n => p ^ e ∣ poly n

theorem root_count (hp : p.Prime) (he : 0 < e) (N : ℕ) :
    (roots N p e).card ≤ 2 * (N / p ^ e + 1) := by
  by_cases h : (roots N p e).Nonempty
  · obtain ⟨r,hr⟩ := h
    have hr' := (mem_filter.mp hr).2
    let cls := fun n => decide (n ≡ r [MOD p ^ e])
    let box := (univ : Finset Bool) ×ˢ range (N / p ^ e + 1)
    have hb : box.card = 2 * (N / p ^ e + 1) := by simp [box]
    rw [← hb]
    apply card_le_card_of_injOn (fun n => (cls n, n / p ^ e))
    · intro n hn
      exact mk_mem_product (mem_univ _) (mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hn).1).le)))
    · intro n hn m hm hnm
      have hs : cls n = cls m := congrArg Prod.fst hnm
      have hc : n ≡ r [MOD p ^ e] ↔ m ≡ r [MOD p ^ e] := by
        simpa only [cls, decide_eq_decide] using hs
      apply joinEq (r := p ^ e) _ (congrArg Prod.snd hnm)
      by_cases hnr : n ≡ r [MOD p ^ e]
      · exact hnr.trans (hc.mp hnr).symm
      · have h₁ := (two_roots hp he (mem_filter.mp hn).2 hr').resolve_left hnr
        have h₂ := (two_roots hp he (mem_filter.mp hm).2 hr').resolve_left (mt hc.mpr hnr)
        exact Nat.ModEq.add_right_cancel' r (Nat.ModEq.add_right_cancel' 1
          (h₁.modEq_zero_nat.trans h₂.zero_modEq_nat))
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

#print axioms prime_residue
#print axioms two_roots
#print axioms root_count

end Erdos1183.CubicLabel.Supply
