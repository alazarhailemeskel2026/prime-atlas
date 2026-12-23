import CubicLabelThree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-!
# Simultaneous frequencies and the matrix interface

The Chinese remainder estimate is proved for any finite family of pairwise
coprime stage moduli. The last theorem combines it with a uniform bound
for the weight of the event in each residue class. The weights need not
come from a product measure. The separate matrix estimate is an explicit
hypothesis only of this last theorem.
-/

set_option autoImplicit false

namespace Erdos1183.CubicLabel
open Finset

variable {ι α : Type*} {Q P : ι → ℕ} {d i j k L n m : ℕ}

lemma crt_injective (q : ι → ℕ) (h : Pairwise (fun x y => (q x).Coprime (q y)))
    (s : Finset ι) (he : ∀ x, n ≡ m [MOD q x]) : n ≡ m [MOD ∏ x ∈ s, q x] := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using (Nat.modEq_one (a := n) (b := m))
  | @insert a s ha ih =>
    have hc : (q a).Coprime (∏ x ∈ s, q x) :=
      Nat.coprime_prod_right_iff.mpr fun x hx => h (fun e => ha (e ▸ hx))
    rw [prod_insert ha]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨he a, ih⟩

lemma sample3_period {q : ℕ} (hq : 0 < q) (he : n ≡ m [MOD q ^ 3])
    (p i j k d : ℕ) : sample3 q p i j k n d = sample3 q p i j k m d := by
  unfold sample3
  rw [A_period hq (he.add_right (i * d)), A_period hq (he.add_right (j * d)),
    A_period hq (he.add_right (k * d)), T_period p (he.add_right (i * d))]

variable [Fintype ι]

def period (Q : ι → ℕ) : ℕ := ∏ x, Q x ^ 3

def totalCost (Q P : ι → ℕ) (d : ℕ) : ℕ :=
  ∏ x, massCost (Q x) (P x) (level (Q x) d)

theorem three_residues (hq : ∀ x, Squarefree (Q x)) (h6 : ∀ x, (Q x).Coprime 6)
    (hc : Pairwise (fun x y => (Q x).Coprime (Q y)))
    (hd : 0 < d) (hp : ∀ x, 0 < P x) (h : i < j) (h' : j < k) (hL : k < L)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n < period Q)
    (hs : ∀ x, ∀ n ∈ S, ∀ m ∈ S,
      sample3 (Q x) (P x) i j k n d = sample3 (Q x) (P x) i j k m d) :
    S.card * totalCost Q P d ≤ loss3 L ^ Fintype.card ι * period Q := by
  classical
  let q := fun x => Q x ^ 3
  have hq' (x) : 0 < Q x := Nat.pos_of_ne_zero (hq x).ne_zero
  have hq3 (x) : 0 < q x := pow_pos (hq' x) 3
  have hc3 : Pairwise (fun x y => (q x).Coprime (q y)) :=
    fun _ _ he => ((hc he).pow_left 3).pow_right 3
  let R := fun x => S.image (fun n => n % q x)
  have bound : S.card ≤ ∏ x, (R x).card := by
    rw [← Fintype.card_piFinset]
    apply card_le_card_of_injOn (fun n x => n % q x)
    · intro n hn
      exact Fintype.mem_piFinset.mpr fun x => mem_image_of_mem _ hn
    · intro n hn m hm e
      exact (crt_injective q hc3 univ (congrFun e)).eq_of_lt_of_lt (hS n hn) (hS m hm)
  have each (x) : (R x).card * massCost (Q x) (P x) (level (Q x) d) ≤ loss3 L * q x := by
    apply three_frequency (hq x) (h6 x) hd (hp x) h h' hL
    · intro n hn
      obtain ⟨n, _, rfl⟩ := mem_image.mp hn
      exact Nat.mod_lt _ (hq3 x)
    · intro n hn m hm
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hn
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hm
      rw [sample3_period (hq' x) (Nat.mod_modEq _ _), sample3_period (hq' x) (Nat.mod_modEq _ _)]
      exact hs x u hu v hv
  apply (Nat.mul_le_mul_right _ bound).trans
  unfold totalCost
  rw [← prod_mul_distrib]
  apply (prod_le_prod' (fun x _ => each x)).trans
  rw [prod_mul_distrib, prod_const, card_univ]
  exact le_rfl

lemma period_pos (hq : ∀ x, Squarefree (Q x)) : 0 < period Q :=
  prod_pos fun x _ => pow_pos (Nat.pos_of_ne_zero (hq x).ne_zero) _

lemma stage_dvd_period (Q : ι → ℕ) (x : ι) : Q x ^ 3 ∣ period Q :=
  dvd_prod_of_mem (fun y => Q y ^ 3) (mem_univ x)

/-- A bound of `β / period` on each residue of the matrix event suffices,
even after additional restrictions and without independence. -/
theorem three_mass (hq : ∀ x, Squarefree (Q x)) (h6 : ∀ x, (Q x).Coprime 6)
    (hc : Pairwise (fun x y => (Q x).Coprime (Q y)))
    (hd : 0 < d) (hp : ∀ x, 0 < P x) (h : i < j) (h' : j < k) (hL : k < L)
    (E : Finset α) (start : α → ℕ) (weight : α → ℝ)
    (hs : ∀ x, ∀ u ∈ E, ∀ v ∈ E,
      sample3 (Q x) (P x) i j k (start u) d = sample3 (Q x) (P x) i j k (start v) d)
    (β : ℝ) (hβ : 0 ≤ β)
    (matrix : ∀ r < period Q,
      ∑ u ∈ E with start u % period Q = r, weight u ≤ β / (period Q : ℝ)) :
    (∑ u ∈ E, weight u) * (totalCost Q P d : ℝ) ≤ (loss3 L : ℝ) ^ Fintype.card ι * β := by
  let f := fun u => start u % period Q
  let R := E.image f
  have hR (r) (hr : r ∈ R) : r < period Q := by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hr
    exact Nat.mod_lt _ (period_pos hq)
  have hobs (x) (n) (hn : n ∈ R) (m) (hm : m ∈ R) :
      sample3 (Q x) (P x) i j k n d = sample3 (Q x) (P x) i j k m d := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hn
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hm
    have ht (a) := sample3_period (Nat.pos_of_ne_zero (hq x).ne_zero)
      ((Nat.mod_modEq (start a) (period Q)).of_dvd (stage_dvd_period Q x)) (P x) i j k d
    exact (ht u).trans ((hs x u hu v hv).trans (ht v).symm)
  have count : (R.card : ℝ) * totalCost Q P d ≤ (loss3 L : ℝ) ^ Fintype.card ι * period Q := by
    exact_mod_cast three_residues hq h6 hc hd hp h h' hL R hR hobs
  have weight_bound : (∑ u ∈ E, weight u) ≤ R.card * (β / (period Q : ℝ)) := by
    calc
      _ = ∑ r ∈ R, ∑ u ∈ E with f u = r, weight u :=
        (sum_fiberwise_of_maps_to (fun _ hu => mem_image_of_mem f hu) weight).symm
      _ ≤ ∑ _r ∈ R, β / (period Q : ℝ) := sum_le_sum fun r hr => matrix r (hR r hr)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hp' : (0 : ℝ) < period Q := by exact_mod_cast period_pos hq
  calc
    _ ≤ R.card * (β / (period Q : ℝ)) * totalCost Q P d :=
      mul_le_mul_of_nonneg_right weight_bound (Nat.cast_nonneg _)
    _ = (R.card * (totalCost Q P d : ℝ)) * β / period Q := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ hp').mpr
      exact (mul_le_mul_of_nonneg_right count hβ).trans (le_of_eq (by ring))

#print axioms three_residues
#print axioms three_mass

end Erdos1183.CubicLabel
