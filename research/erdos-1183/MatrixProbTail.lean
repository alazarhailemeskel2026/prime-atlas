import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Weighted bad indices in an independent finite product

The weight of an index is the logarithm of a positive factor q i.
All comparisons below use products directly, including for the empty
set of indices. No restriction on coordinates outside the band is
imposed. In particular the same finite sample space can be used with
many steps, gaps and bands.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace MatrixProb
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]
  (D : ι → Finset Ω) (q : ι → ℝ)
  {k : ℕ} {A : ℝ}

def forceSet (T : Finset ι) : Finset (ι → Ω) :=
  Fintype.piFinset fun i => if i ∈ T then D i else univ

theorem force_bound (T : Finset ι) (hq : ∀ i ∈ T, 0 ≤ q i)
    (hd : ∀ i ∈ T, ((D i).card : ℝ) * q i ^ (2*k) ≤ A * Fintype.card Ω) :
    ((forceSet D T).card : ℝ) * (∏ i ∈ T, q i) ^ (2*k) ≤
      A^T.card * Fintype.card (ι → Ω) := by
  let v (i : ι) := if i ∈ T then D i else univ
  let w (i : ι) := if i ∈ T then q i else 1
  let c (i : ι) := if i ∈ T then A else 1
  have hw : ∏ i, w i = ∏ i ∈ T, q i := Fintype.prod_ite_mem T _
  have hc : ∏ i, c i = A^T.card := (Fintype.prod_ite_mem T (fun _ => A)).trans (by rw [prod_const])
  have ht : (Fintype.card (ι → Ω) : ℝ) = ∏ _i : ι, (Fintype.card Ω : ℝ) := by
    rw [prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]
  have hv : (((forceSet D T).card : ℕ) : ℝ) = ∏ i, ((v i).card : ℝ) := by
    rw [forceSet,Fintype.card_piFinset,Nat.cast_prod]
  rw [hv,← hw,← prod_pow,← prod_mul_distrib,← hc,ht,← prod_mul_distrib]
  apply prod_le_prod
  · intro i _
    have hn : 0 ≤ w i := by
      by_cases hi : i ∈ T
      · simpa [w,hi] using hq i hi
      simp [w,hi]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hn _)
  intro i _
  by_cases hi : i ∈ T
  · simpa only [v,w,c,if_pos hi] using hd i hi
  simp only [v,w,c,if_neg hi,card_univ,one_pow,mul_one,one_mul,le_refl]

/-- On a given sample, drop the bad scales. -/
def goodSet (B : Finset ι) (ω : ι → Ω) : Finset ι :=
  B.filter fun i => ω i ∉ D i

def fails (B : Finset ι) : Finset (ι → Ω) :=
  univ.filter fun ω => (∏ i ∈ goodSet D B ω, q i)^2 < ∏ i ∈ B, q i

theorem passes {B : Finset ι} {ω : ι → Ω} (h : ω ∉ fails D q B) :
    ∏ i ∈ B, q i ≤ (∏ i ∈ goodSet D B ω, q i)^2 := by
  exact le_of_not_gt fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)

theorem fail_event (B : Finset ι) (hq : ∀ i ∈ B, 0 ≤ q i) :
    fails D q B ⊆
      (B.powerset.filter (fun T => ∏ i ∈ B, q i ≤ (∏ i ∈ T, q i)^2)).biUnion
        (forceSet D) := by
  intro ω hω
  let T := B.filter fun i => ω i ∈ D i
  let G := goodSet D B ω
  have h : (∏ i ∈ G, q i)^2 < ∏ i ∈ B, q i := (mem_filter.mp hω).2
  have hs : (∏ i ∈ T, q i) * (∏ i ∈ G, q i) = ∏ i ∈ B, q i :=
    prod_filter_mul_prod_filter_not B (fun i => ω i ∈ D i) q
  have hgn : 0 ≤ ∏ i ∈ G, q i := prod_nonneg fun i hi => hq i (mem_filter.mp hi).1
  have htn : 0 ≤ ∏ i ∈ T, q i := prod_nonneg fun i hi => hq i (mem_filter.mp hi).1
  rw [← hs,sq] at h
  have hb : ∏ i ∈ B, q i ≤ (∏ i ∈ T, q i)^2 := by
    rw [← hs,sq]
    exact mul_le_mul_of_nonneg_left (lt_of_mul_lt_mul_right h hgn).le htn
  refine mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),hb⟩,?_⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases ht : i ∈ T
  · rw [if_pos ht]
    exact (mem_filter.mp ht).2
  rw [if_neg ht]
  exact mem_univ _

/-- If each index beats q^(-2k), losing half the logarithmic
weight costs all but the k-th power of the total product. -/
theorem band_failure (B : Finset ι) (hq : ∀ i ∈ B, 0 ≤ q i)
    (hA : 1 ≤ A) (hd : ∀ i ∈ B, ((D i).card : ℝ) * q i ^ (2*k) ≤ A * Fintype.card Ω) :
    ((fails D q B).card : ℝ) * (∏ i ∈ B, q i) ^ k ≤
      (2*A)^B.card * Fintype.card (ι → Ω) := by
  let W := ∏ i ∈ B, q i
  let Z := B.powerset.filter (fun T => W ≤ (∏ i ∈ T, q i)^2)
  have hw : 0 ≤ W := prod_nonneg hq
  have he : (fails D q B).card ≤ ∑ T ∈ Z, (forceSet D T).card :=
    (card_le_card (fail_event D q B hq)).trans card_biUnion_le
  have hc : ∀ T ∈ Z, ((forceSet D T).card : ℝ) * W^k ≤
      A^B.card * Fintype.card (ι → Ω) := by
    intro T hT
    obtain ⟨hsub,hw'⟩ := mem_filter.mp hT
    have hs := mem_powerset.mp hsub
    have hp := pow_le_pow_left₀ hw hw' k
    rw [← pow_mul] at hp
    refine (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans ?_
    exact (force_bound D q T (fun i hi => hq i (hs hi))
      (fun i hi => hd i (hs hi))).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hA (card_le_card hs)) (Nat.cast_nonneg _))
  have hz : (Z.card : ℝ) ≤ (2 : ℝ)^B.card := by
    have he' : Z.card ≤ 2^B.card := (card_filter_le _ _).trans (le_of_eq (card_powerset B))
    exact_mod_cast he'
  have ha := zero_le_one.trans hA
  calc
    _ ≤ ((∑ T ∈ Z, (forceSet D T).card : ℕ) : ℝ) * W^k :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (pow_nonneg hw _)
    _ = ∑ T ∈ Z, ((forceSet D T).card : ℝ) * W^k := by rw [Nat.cast_sum,sum_mul]
    _ ≤ ∑ _T ∈ Z, A^B.card * Fintype.card (ι → Ω) := sum_le_sum hc
    _ = Z.card * (A^B.card * Fintype.card (ι → Ω)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2:ℝ)^B.card * (A^B.card * Fintype.card (ι → Ω)) :=
      mul_le_mul_of_nonneg_right hz (by positivity)
    _ = _ := by rw [← mul_assoc,← mul_pow]

#print axioms band_failure
end MatrixProb
