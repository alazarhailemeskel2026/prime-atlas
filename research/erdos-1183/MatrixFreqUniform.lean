import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniform sampling without measure theory

Resampling one coordinate can be expressed as a permutation. A separate
finite union bound lets one avoid two families of events with the indicated
probability bounds for all window sizes under consideration.
-/

set_option autoImplicit false

namespace MatrixFreq
noncomputable section
open Finset

abbrev Space (ι κ : Type*) (N : ℕ) := ι → κ → Fin N

section
variable {ι κ : Type*} {N : ℕ} [DecidableEq ι] [DecidableEq κ]

def renew (p : ι) (q : κ) (w : Space ι κ N) (i : Fin N) : Space ι κ N :=
  fun j k => if j = p ∧ k = q then i else w j k

@[simp] theorem renew_self (p : ι) (q : κ) (w : Space ι κ N) (i : Fin N) :
    renew p q w i p q = i := by simp [renew]

def switch (p : ι) (q : κ) (z : Space ι κ N × Fin N) : Space ι κ N × Fin N :=
  (renew p q z.1 z.2, z.1 p q)

theorem switch_involutive (p : ι) (q : κ) : Function.Involutive (switch (N:=N) p q) := by
  rintro ⟨w,i⟩
  apply Prod.ext
  · change renew p q (renew p q w i) (w p q) = w
    funext j k
    by_cases h : j = p ∧ k = q
    · rcases h with ⟨rfl,rfl⟩
      exact renew_self _ _ _ _
    · simp [renew,h]
  · exact renew_self _ _ _ _

variable [Fintype ι] [Fintype κ]

theorem renew_sum (p : ι) (q : κ) (f : Space ι κ N → ℝ) :
    (∑ w, ∑ i : Fin N, f (renew p q w i)) = N * ∑ w, f w := by
  let e : Equiv.Perm (Space ι κ N × Fin N) :=
    ⟨switch p q,switch p q,switch_involutive p q,switch_involutive p q⟩
  have h := Fintype.sum_equiv e
    (fun z => f (renew p q z.1 z.2)) (fun z => f z.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  rw [h]
  simp [sum_const,nsmul_eq_mul,mul_sum]

theorem conditional_sum (p : ι) (q : κ) (f : Space ι κ N → ℝ) (hN : 0 < N)
    {B : ℝ} (h : ∀ w, (∑ i : Fin N, f (renew p q w i)) ≤ B*N) :
    (∑ w, f w) ≤ B * Fintype.card (Space ι κ N) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by exact_mod_cast hN)
  rw [← renew_sum p q]
  calc
    _ ≤ ∑ _w : Space ι κ N, B*N := sum_le_sum fun w _ => h w
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ]; ring

end

/-- A summable budget, with all finite tails controlled by 1/a. -/
def allowance (m : ℕ) := 1 / ((m:ℝ)*(m+1))

theorem allowance_split (m : ℕ) (hm : 0 < m) :
    allowance m = 1/(m:ℝ) - 1/((m:ℝ)+1) := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold allowance
  field_simp
  ring

theorem allowance_sum (S : Finset ℕ) {a : ℕ} (ha : 0 < a) (hs : ∀ m ∈ S, a ≤ m) :
    ∑ m ∈ S, allowance m ≤ 1 / (a:ℝ) := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · let m := S.min' hn
      have hm : m ∈ S := S.min'_mem hn
      have hp := ha.trans_le (hs m hm)
      have htail : ∀ j ∈ S.erase m, m+1 ≤ j := by
        intro j hj
        obtain ⟨hne,hj'⟩ := mem_erase.mp hj
        exact lt_of_le_of_ne (S.min'_le _ hj') (Ne.symm hne)
      have ht := ih (S.erase m) (erase_ssubset hm) (Nat.succ_pos m) htail
      rw [Nat.cast_succ] at ht
      rw [← add_sum_erase _ _ hm,allowance_split _ hp]
      have hle : 1/(m:ℝ) ≤ 1/(a:ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hs m hm)
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
      positivity

/-- No independence between the two families is needed. -/
theorem joint_good {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (S : Finset ℕ) (F G : ℕ → Finset Ω) (ha : ∀ m ∈ S, 3 ≤ m)
    (hf : ∀ m ∈ S, ((F m).card : ℝ) ≤ allowance m * Fintype.card Ω)
    (hg : ∀ m ∈ S, ((G m).card : ℝ) ≤ allowance m * Fintype.card Ω) :
    ∃ w : Ω, ∀ m ∈ S, w ∉ F m ∧ w ∉ G m := by
  let B : Finset Ω := S.biUnion fun m => F m ∪ G m
  have hb : (B.card : ℝ) < Fintype.card Ω := by
    calc
      _ ≤ ∑ m ∈ S, ((F m ∪ G m).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ m ∈ S, allowance m * (2 * Fintype.card Ω) := by
        refine sum_le_sum fun m hm => ?_
        have hu : ((F m ∪ G m).card : ℝ) ≤ (F m).card + ((G m).card : ℝ) :=
          by exact_mod_cast card_union_le (F m) (G m)
        linarith [hf m hm,hg m hm]
      _ = (∑ m ∈ S, allowance m) * (2 * Fintype.card Ω) := (sum_mul _ _ _).symm
      _ ≤ 1/((3:ℕ):ℝ) * (2 * Fintype.card Ω) :=
        mul_le_mul_of_nonneg_right (allowance_sum S (by decide) ha) (by positivity)
      _ < _ := by
        have hpos : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
        norm_num
        linarith
  by_contra! h
  apply not_le.mpr hb
  have sub : (univ : Finset Ω) ⊆ B := by
    intro w _
    obtain ⟨m,hm,hf'⟩ := h w
    exact mem_biUnion.mpr ⟨m,hm,mem_union.mpr (or_iff_not_imp_left.mpr hf')⟩
  rw [← card_univ]
  exact Nat.cast_le.mpr (card_le_card sub)

#print axioms conditional_sum
#print axioms joint_good
end
end MatrixFreq
