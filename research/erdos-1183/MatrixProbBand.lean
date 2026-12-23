import MatrixProbMass
import MatrixProbTail
import MatrixFreqBins

/-!
# Simultaneous rank tests on a band of matrix scales

Uniform finite draws use the same denominator N across the experiment.
The band and the collection of displacements are arbitrary finite sets.
The integer k in this file is a power of the repetition estimate, unrelated
to the length of a word. Taking k = floor ((s / 2)^2 / 8) recovers the
required exponential saving with one harmless integer rounding.
-/

set_option autoImplicit false
open Finset MatrixLabel
open scoped Classical
noncomputable section
namespace MatrixProb

variable {σ ι ν : Type*} [Fintype σ] {N k : ℕ}

def gridBin (P : ℕ) (a : ℝ) (j : Fin N) : ℤ :=
  ⌊((j.val:ℝ) / N) * a⌋ % (P:ℤ)

theorem grid_single {P : ℕ} {a : ℝ} (hp : 0 < P) (ha : (P:ℝ) ≤ a) (hn : a ≤ N) :
    Single (gridBin (N := N) P a) 4 P := by
  refine ⟨fun j => ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩,
    by norm_num,fun b => ?_⟩
  rw [Fintype.card_fin]
  exact MatrixFreq.bin_count hp ha hn b

/-- A constant per index, depending only on the side length. -/
def base (s k : ℕ) : ℝ := 1 + choices s * (4:ℝ) ^ (s^2) * 16^(2*k)

theorem base_one (s k : ℕ) : 1 ≤ base s k := le_add_of_nonneg_right (by positivity)

theorem cap (S : Scale) (h : S.Q < (S.P+1)^4) :
    (S.Q : ℝ) ≤ 16*(S.P:ℝ)^4 := by
  have h' := Nat.pow_le_pow_left (show S.P+1 ≤ 2*S.P by have := S.ppos; omega) 4
  rw [mul_pow] at h'
  exact_mod_cast (show S.Q ≤ 16*S.P^4 from h.le.trans h')

theorem pay_cap (s : ℕ) (S : Scale) (h : S.Q < (S.P+1)^4) (hk : 8*k ≤ loss s) :
    pay 4 s S.P * (S.Q:ℝ)^(2*k) ≤ base s k := by
  have hn : 1 ≤ (S.P:ℝ) := by exact_mod_cast S.ppos
  have hp : (0:ℝ) < S.P := zero_lt_one.trans_le hn
  have hh : (S.Q:ℝ)^(2*k) ≤ 16^(2*k) * (S.P:ℝ)^(loss s) := by
    have hc := pow_le_pow_left₀ (Nat.cast_nonneg _) (cap S h) (2*k)
    rw [mul_pow,← pow_mul,← mul_assoc] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn hk) (by positivity))
  calc
    _ ≤ pay 4 s S.P * (16^(2*k) * (S.P:ℝ)^(loss s)) :=
      mul_le_mul_of_nonneg_left hh (by unfold pay; positivity)
    _ = choices s * (4:ℝ) ^ (s^2) * 16^(2*k) := by
      rw [pay,mul_comm ((16:ℝ)^(2*k)),← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

theorem rank_failure (S : Scale) [Fact S.Q.Prime] {a : ℝ}
    (hk : 8*k ≤ loss (Fintype.card σ)) (hp : S.Q < (S.P+1)^4)
    (ha : (S.P:ℝ) ≤ a) (hn : a ≤ N) :
    ((bad (σ := σ) S (gridBin (N := N) S.P a)).card : ℝ) * (S.Q:ℝ)^(2*k) ≤
      base (Fintype.card σ) k * Fintype.card (Draw σ (Fin N)) := by
  refine (mul_le_mul_of_nonneg_right (matrix_bad (σ := σ) S (grid_single S.ppos ha hn))
    (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (pay_cap _ S hp hk) (Nat.cast_nonneg _)

variable (S : ι → Scale) [∀ i, Fact (S i).Q.Prime]

def rejects (a : ι → ℝ) (i : ι) : Finset (Draw σ (Fin N)) :=
  bad (S i) (gridBin (S i).P (a i))

def wt (i : ι) := (S i).Q

variable [Fintype ι]

def failures (B : Finset ι) (a : ι → ℝ) : Finset (ι → Draw σ (Fin N)) :=
  fails (rejects S a) (fun i => (wt S i : ℝ)) B

theorem one_gap (B : Finset ι) {a : ι → ℝ}
    (hk : 8*k ≤ loss (Fintype.card σ)) (hp : ∀ i ∈ B, (S i).Q < ((S i).P+1)^4)
    (ha : ∀ i ∈ B, ((S i).P:ℝ) ≤ a i ∧ a i ≤ N) :
    ((failures (σ := σ) (N := N) S B a).card : ℝ) * (∏ i ∈ B, (wt S i : ℝ)) ^ k ≤
      (2*base (Fintype.card σ) k)^B.card * Fintype.card (ι → Draw σ (Fin N)) :=
  band_failure _ _ B (fun _ _ => Nat.cast_nonneg _) (base_one _ _)
    (fun i hi => rank_failure (S i) hk (hp i hi) (ha i hi).1 (ha i hi).2)

def anyFail (B : Finset ι) (L : Finset ν) (a : ν → ι → ℝ) :
    Finset (ι → Draw σ (Fin N)) := L.biUnion fun v => failures S B (a v)

/-- One simultaneous estimate for any finite set of displacement tests. -/
theorem all_gaps (B : Finset ι) (L : Finset ν) {a : ν → ι → ℝ}
    (hk : 8*k ≤ loss (Fintype.card σ)) (hp : ∀ i ∈ B, (S i).Q < ((S i).P+1)^4)
    (ha : ∀ v ∈ L, ∀ i ∈ B, ((S i).P:ℝ) ≤ a v i ∧ a v i ≤ N) :
    ((anyFail (σ := σ) (N := N) S B L a).card : ℝ) * (∏ i ∈ B, (wt S i : ℝ)) ^ k ≤
      L.card * (2*base (Fintype.card σ) k)^B.card * Fintype.card (ι → Draw σ (Fin N)) := by
  let H := fun v => failures (σ := σ) (N := N) S B (a v)
  let W := (∏ i ∈ B, (wt S i : ℝ)) ^ k
  have hw : 0 ≤ W := pow_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) _
  have hle : (anyFail (σ := σ) (N := N) S B L a).card ≤ ∑ v ∈ L, (H v).card :=
    card_biUnion_le
  calc
    _ ≤ ((∑ v ∈ L, (H v).card : ℕ) : ℝ) * W :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hw
    _ = ∑ v ∈ L, ((H v).card : ℝ) * W := by rw [Nat.cast_sum,sum_mul]
    _ ≤ ∑ _v ∈ L, (2*base (Fintype.card σ) k)^B.card * Fintype.card (ι → Draw σ (Fin N)) :=
      sum_le_sum fun v hv => one_gap S B hk hp (ha v hv)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

/-- A convenient deterministic size condition for the joint finite
selection argument. The index set L may, for example, contain every step
in the dyadic range and every gap from 1 through m². -/
theorem simultaneous (B : Finset ι) (L : Finset ν) {a : ν → ι → ℝ} {m : ℕ}
    (hm : 0 < m) (hk : 8*k ≤ loss (Fintype.card σ))
    (hp : ∀ i ∈ B, (S i).Q < ((S i).P+1)^4)
    (ha : ∀ v ∈ L, ∀ i ∈ B, ((S i).P:ℝ) ≤ a v i ∧ a v i ≤ N)
    (hw : ((m:ℝ)*(m+1)) * (L.card * (2*base (Fintype.card σ) k)^B.card)
      ≤ (∏ i ∈ B, (wt S i : ℝ)) ^ k) :
    ((anyFail (σ := σ) (N := N) S B L a).card : ℝ) ≤
      1 / ((m:ℝ)*(m+1)) * Fintype.card (ι → Draw σ (Fin N)) := by
  have h1 := all_gaps S B L hk hp ha
  let t := (m:ℝ)*(m+1)
  have ht : 0 < t := by unfold t; positivity
  let W := (∏ i ∈ B, (wt S i : ℝ)) ^ k
  have hw' : 0 < W := pow_pos (prod_pos fun i _ => by
    unfold wt
    exact_mod_cast (S i).qpos) _
  apply le_of_mul_le_mul_right _ hw'
  refine h1.trans ?_
  rw [mul_right_comm (1 / ((m:ℝ)*(m+1))),one_div,inv_mul_eq_div]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [le_div_iff₀ ht,mul_comm]
  exact hw

private theorem keep {α β : Type*} (D : α → Finset β) (B : Finset α)
    (w : α → β) {i : α} (h : i ∈ goodSet D B w) : i ∈ B ∧ w i ∉ D i :=
  mem_filter.mp h

/-- On the complement all displacements pass, and the kept indices are
certified good in the literal finite-matrix sense. -/
theorem success (B : Finset ι) (L : Finset ν) {a : ν → ι → ℝ}
    {ω : ι → Draw σ (Fin N)} (hw : ω ∉ anyFail S B L a)
    {v : ν} (hv : v ∈ L) :
    ∃ G ⊆ B, (∏ i ∈ B, (wt S i : ℝ)) ≤ (∏ i ∈ G, (wt S i : ℝ))^2 ∧
      ∀ i ∈ G, Good (S i) (fromDraw (gridBin (S i).P (a v i)) (ω i)) := by
  have hv' : ω ∉ failures S B (a v) := fun h => hw (mem_biUnion.mpr ⟨v,hv,h⟩)
  refine ⟨goodSet (rejects S (a v)) B ω,fun _ hi => (keep _ _ _ hi).1,passes _ _ hv',?_⟩
  intro i hi
  have hnot := (keep _ _ _ hi).2
  by_contra hbad
  exact hnot (mem_filter.mpr ⟨mem_univ _,hbad⟩)

#print axioms rank_failure
#print axioms simultaneous
#print axioms success
end MatrixProb
