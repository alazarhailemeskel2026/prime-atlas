import CubicLabelCarries
import CubicLabelWeights
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.FieldTheory.Finite.Basic

/-!
# The cube image at a fixed complementary divisor

For each prime p congruent to 1 modulo 3, the nonzero cubes are among
the roots of `X^((p-1)/3) - 1` by Fermat's theorem. A polynomial root
bound and Chinese remainder injectivity give the upper bound
`φ(a)/3^ω(a)` needed for the anchor count. The argument allows zero
steps and arbitrary finite parameter sets.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel
open Finset

variable {α : Type*} {Q a b p : ℕ}

def cubeSet (Q : ℕ) (S : Finset α) (step : α → ℕ) : Finset ℕ :=
  S.image fun u => D Q (step u)

lemma prime_cube_bound (hp : p.Prime) (h3 : p % 3 = 1)
    (S : Finset α) (step : α → ℕ) (hu : ∀ u ∈ S, p.Coprime (step u)) :
    (cubeSet p S step).card * 3 ≤ p - 1 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hp' := hp.two_le
  have hh : 3 * ((p - 1) / 3) = p - 1 := by omega
  have hh' : 0 < (p - 1) / 3 := by omega
  let R := Polynomial.nthRoots ((p - 1) / 3) (1 : ZMod p)
  have hR : R.toFinset.card ≤ (p - 1) / 3 :=
    R.toFinset_card_le.trans (Polynomial.card_nthRoots _ _)
  have bound : (cubeSet p S step).card ≤ R.toFinset.card := by
    apply card_le_card_of_injOn (fun n : ℕ => (n : ZMod p))
    · intro n hn
      obtain ⟨u, hu', rfl⟩ := mem_image.mp hn
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_nthRoots hh').mpr
      have hnz : (step u : ZMod p) ≠ 0 :=
        fun he => hp.coprime_iff_not_dvd.mp (hu u hu') ((ZMod.natCast_eq_zero_iff _ _).mp he)
      have he : (D p (step u) : ZMod p) = ((step u : ℕ) ^ 3 : ℕ) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _)
      change (D p (step u) : ZMod p) ^ ((p - 1) / 3) = 1
      rw [he, Nat.cast_pow, ← pow_mul, hh]
      exact ZMod.pow_card_sub_one_eq_one hnz
    · intro x hx y hy he
      have small (z : ℕ) (hz : z ∈ cubeSet p S step) : z < p := by
        obtain ⟨u, _, rfl⟩ := mem_image.mp hz
        exact Nat.mod_lt _ hp.pos
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt (small _ hx) (small _ hy)
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp (bound.trans hR)

lemma cube_product (hc : a.Coprime b) (ha : 0 < a) (hb : 0 < b)
    (S : Finset α) (step : α → ℕ) :
    (cubeSet (a * b) S step).card ≤ (cubeSet a S step).card * (cubeSet b S step).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (x % a, x % b))
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have he := Nat.mod_modEq (step u ^ 3) (a * b)
    exact mk_mem_product (mem_image.mpr ⟨u, hu, (he.of_mul_right _).symm⟩)
      (mem_image.mpr ⟨u, hu, (he.of_mul_left _).symm⟩)
  · intro x hx y hy he
    have small (z : ℕ) (hz : z ∈ cubeSet (a * b) S step) : z < a * b := by
      obtain ⟨u, _, rfl⟩ := mem_image.mp hz
      exact Nat.mod_lt _ (Nat.mul_pos ha hb)
    have hx' : x ≡ y [MOD a] := congrArg Prod.fst he
    have hy' : x ≡ y [MOD b] := congrArg Prod.snd he
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hx', hy'⟩).eq_of_lt_of_lt
      (small _ hx) (small _ hy)

lemma cube_zeros (S : Finset α) (step : α → ℕ) (h : ∀ u ∈ S, a ∣ step u) :
    (cubeSet a S step).card ≤ 1 := by
  have zero (x : ℕ) (hx : x ∈ cubeSet a S step) : x = 0 := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    exact Nat.mod_eq_zero_of_dvd (dvd_pow (h u hu) (by decide : (3 : ℕ) ≠ 0))
  exact card_le_one.mpr fun _ hx _ hy => (zero _ hx).trans (zero _ hy).symm

lemma cube_prime_product (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (h3 : ∀ p ∈ s, p % 3 = 1) (S : Finset α) (step : α → ℕ)
    (hu : ∀ p ∈ s, ∀ u ∈ S, p.Coprime (step u)) :
    (cubeSet (∏ p ∈ s, p) S step).card * 3 ^ s.card ≤ ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, card_empty, pow_zero, mul_one, prod_empty]
    exact cube_zeros S step (fun _ _ => one_dvd _)
  | @insert p s hp ih =>
    have hs' (q) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hp' := hs p (mem_insert_self _ _)
    have hc : p.Coprime (∏ q ∈ s, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hp' (hs' q hq)).mpr fun e => hp (e ▸ hq)
    have he := cube_product hc hp'.pos (prod_pos fun q hq => (hs' q hq).pos) S step
    have h₁ := prime_cube_bound hp' (h3 p (mem_insert_self _ _)) S step
      (hu p (mem_insert_self _ _))
    have h₂ := ih hs' (fun q hq => h3 q (mem_insert_of_mem hq))
      (fun q hq => hu q (mem_insert_of_mem hq))
    rw [prod_insert hp, prod_insert hp, card_insert_of_notMem hp, pow_succ']
    apply (Nat.mul_le_mul_right _ he).trans
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul h₁ h₂

lemma unit_cube_bound (ha : Squarefree a) (h3 : ∀ p ∈ a.primeFactors, p % 3 = 1)
    (S : Finset α) (step : α → ℕ) (hu : ∀ u ∈ S, a.Coprime (step u)) :
    (cubeSet a S step).card * 3 ^ width a ≤ a.totient := by
  have he := cube_prime_product a.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    h3 S step (fun _ hp u hu' => (hu u hu').of_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  rw [Nat.prod_primeFactors_of_squarefree ha] at he
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree ha,
    Nat.div_self (Nat.pos_of_ne_zero ha.ne_zero), one_mul]
  exact he

lemma level_coprime (hq : Squarefree Q) (d : ℕ) : (level Q d).Coprime d := by
  by_cases h : d = 0
  · simp [h, level, common, Nat.div_self (Nat.pos_of_ne_zero hq.ne_zero)]
  exact Nat.coprime_div_gcd_of_squarefree hq h

/-- Cube residues for a specified level. -/
theorem cube_bound (hq : Squarefree Q) (h3 : ∀ p ∈ Q.primeFactors, p % 3 = 1)
    (ha : a ∈ Q.divisors) (S : Finset α) (step : α → ℕ)
    (hL : ∀ u ∈ S, level Q (step u) = a) :
    (cubeSet Q S step).card * 3 ^ width a ≤ a.totient := by
  have hQ := Nat.pos_of_ne_zero hq.ne_zero
  have hd := Nat.dvd_of_mem_divisors ha
  have hu : ∀ u ∈ S, a.Coprime (step u) := by
    intro u h
    rw [← hL u h]
    exact level_coprime hq _
  have hg : ∀ u ∈ S, Q / a ∣ step u := by
    intro u h
    rw [← hL u h, div_level hQ]
    exact Nat.gcd_dvd_right _ _
  have hc : (Q / a).Coprime a :=
    Nat.coprime_of_squarefree_mul (by rwa [Nat.div_mul_cancel hd])
  have he := cube_product hc (cofactor_pos ha) (Nat.pos_of_mem_divisors ha) S step
  rw [Nat.div_mul_cancel hd] at he
  have ht := he.trans (Nat.mul_le_mul_right _ (cube_zeros S step hg))
  rw [one_mul] at ht
  exact (Nat.mul_le_mul_right _ ht).trans (unit_cube_bound (hq.squarefree_of_dvd hd)
    (fun p hp => h3 p (Nat.primeFactors_mono hd hq.ne_zero hp)) S step hu)

#print axioms prime_cube_bound
#print axioms cube_bound

end Erdos1183.CubicLabel
