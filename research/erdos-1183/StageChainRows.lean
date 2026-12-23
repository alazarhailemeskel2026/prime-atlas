import StageChainChoice
import StageRawRates

/-!
# Row hypotheses for the one-stage probability bounds

The row cap enters the sums by its reciprocal, so there is no need to
choose logarithms. An unseparated row has a loss of a factor
2^(gamma times support size). A list row has the stronger summable
saving. Both list rows and separated individual rows use the same
definition of separation with the original nested partitions.
-/

set_option autoImplicit false
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace StageChain
open StageBudgets PredictableSigns StageRaw

variable {V I β : Type} [LinearOrder V] [Fintype V] [DecidableEq I]
  {P : Stage V I ℝ} {t : Plan V} {D : I → Plan V} {F : Finset I}
  {p : ℝ → V → β} {C K : ℝ} {v : V} {m : I → ℕ} {j d M s : ℕ}
  {sheet sep : I → Prop}

def slice (P : Stage V I ℝ) (F : Finset I) (m : I → ℕ) (v : V) (s : ℕ) :=
  (F.filter fun i => v ∈ supp P i).filter fun i => m i = s

omit [DecidableEq I] in
theorem slice_mem {i : I} :
    i ∈ slice P F m v s ↔ i ∈ F ∧ v ∈ supp P i ∧ m i = s := by
  simp only [slice,mem_filter,and_assoc]

def loss (j : ℕ) (P : Stage V I ℝ) (i : I) : ℝ :=
  (2:ℝ) ^ (gamma j * (supp P i).card)

/-- L is precisely the individual rows at scales at most n². -/
def locals (P : Stage V I ℝ) (m : I → ℕ) (sheet : I → Prop) (n : ℕ) :=
  P.priority.toFinset.filter fun i => ¬sheet i ∧ m i ≤ n^2

def Lengths (P : Stage V I ℝ) (D : I → Plan V) (m : I → ℕ) (K : ℝ) (d : ℕ) : Prop :=
  ∀ i ∈ P.priority, (((P.row i).table (D i) []).length : ℝ) ≤ K * (m i : ℝ) ^ d

structure RowData (P : Stage V I ℝ) (p : ℝ → V → β) (j M : ℕ) (m : I → ℕ)
    (sheet sep : I → Prop) (C : ℝ) : Prop where
  lower : ∀ i ∈ P.priority, max (2 ^ j) M ≤ m i
  small : ∀ i ∈ P.priority, ¬sheet i → (supp P i).card ≤ m i
  big : ∀ i ∈ P.priority, sheet i → ((supp P i).card:ℝ) ≤ C * (m i:ℝ)^3
  sheets : ∀ i ∈ P.priority, sheet i → sep i
  separated : ∀ i ∈ P.priority, sep i → SeparatedAt p (2 ^ j) (m i) (supp P i)
  four : ∀ Q : Finset V, Q.card = 4 → ∀ s ≥ max (2^j) M,
    ((P.priority.toFinset.filter
      (fun i => ¬sheet i ∧ m i = s ∧ Q ⊆ supp P i)).card : ℝ) ≤ exp (C * (s:ℝ)^(0.3:ℝ))
  ordinary : ∀ v s, max (2^j) M ≤ s →
    (∑ i ∈ slice P P.priority.toFinset m v s with ¬sheet i ∧ sep i,
      1 / (P.row i).cap) ≤ allowance s
  unrestricted : ∀ v s, max (2^j) M ≤ s →
    (∑ i ∈ slice P P.priority.toFinset m v s with ¬sep i,
      loss j P i / (P.row i).cap) ≤ allowance s
  lists : ∀ v s, max (2^j) M ≤ s →
    (∑ i ∈ slice P P.priority.toFinset m v s with sheet i,
      1 / (P.row i).cap) ≤ (2:ℝ)^(-((s:ℝ) ^ (2.9:ℝ)))

omit [LinearOrder V] [Fintype V] in
theorem locals_mem {i : I} {n : ℕ} :
    i ∈ locals P m sheet n ↔ i ∈ P.priority ∧ ¬sheet i ∧ m i ≤ n^2 := by
  simp only [locals,mem_filter,List.mem_toFinset]

theorem RowData.all_four (H : RowData P p j M m sheet sep C)
    (Q : Finset V) (hQ : Q.card = 4) (s : ℕ) :
    (((locals P m sheet (2^j)).filter
      (fun i => m i = s ∧ Q ⊆ supp P i)).card : ℝ) ≤ exp (C * (s:ℝ)^(0.3:ℝ)) := by
  by_cases hs : max (2^j) M ≤ s
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (H.four Q hQ s hs)
    intro i hi
    obtain ⟨hi,him⟩ := mem_filter.mp hi
    obtain ⟨hip,his,_⟩ := locals_mem.mp hi
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr hip,his,him⟩
  · have he : (locals P m sheet (2^j)).filter
        (fun i => m i = s ∧ Q ⊆ supp P i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi,him,_⟩ := mem_filter.mp hi
      exact hs ((H.lower i (locals_mem.mp hi).1).trans_eq him)
    rw [he,card_empty,Nat.cast_zero]
    exact (exp_pos _).le

omit [LinearOrder V] [DecidableEq I] in
theorem loss_ge (j : ℕ) (P : Stage V I ℝ) (i : I) : 1 ≤ loss j P i :=
  one_le_rpow (by norm_num) (mul_nonneg (gamma_pos _).le (Nat.cast_nonneg _))

def adjusted (P : Stage V I ℝ) (j : ℕ) (sep : I → Prop) (i : I) : ℝ :=
  (if sep i then 1 else loss j P i) / (P.row i).cap

omit [LinearOrder V] [Fintype V] [DecidableEq I] in
theorem cap_pos (P : Stage V I ℝ) (i : I) : 0 < (P.row i).cap :=
  zero_lt_one.trans_le (P.row i).initial

omit [LinearOrder V] [DecidableEq I] in
theorem inv_le_adjusted (P : Stage V I ℝ) (j : ℕ) (sep : I → Prop) (i : I) :
    1 / (P.row i).cap ≤ adjusted P j sep i := by
  unfold adjusted
  apply div_le_div_of_nonneg_right _ (cap_pos _ _).le
  split
  · exact le_rfl
  · exact loss_ge _ _ _

theorem RowData.nonsheet_cost (H : RowData P p j M m sheet sep C)
    (hs : max (2^j) M ≤ s) (F : Finset I)
    (hF : F ⊆ slice P P.priority.toFinset m v s) (hn : ∀ i ∈ F, ¬sheet i) :
    (∑ i ∈ F, adjusted P j sep i) ≤ 2 * allowance s := by
  rw [← sum_filter_add_sum_filter_not F sep,two_mul]
  apply add_le_add
  · have hsub : (F.filter sep) ⊆
        (slice P P.priority.toFinset m v s).filter (fun i => ¬sheet i ∧ sep i) := by
      intro i hi
      obtain ⟨hif,his⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hF hif,hn i hif,his⟩
    refine le_trans ?_ (H.ordinary v s hs)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      fun i _ _ => one_div_nonneg.mpr (cap_pos P i).le)
    refine sum_le_sum fun i hi => ?_
    rw [adjusted,if_pos (mem_filter.mp hi).2]
  · have hsub : (F.filter fun i => ¬sep i) ⊆
        (slice P P.priority.toFinset m v s).filter (fun i => ¬sep i) :=
      fun _ hi => mem_filter.mpr ⟨hF (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    refine le_trans ?_ (H.unrestricted v s hs)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      fun i _ _ => div_nonneg (zero_le_one.trans (loss_ge j P i)) (cap_pos P i).le)
    refine sum_le_sum fun i hi => ?_
    rw [adjusted,if_neg (mem_filter.mp hi).2]

theorem RowData.sheet_cost (H : RowData P p j M m sheet sep C)
    (hs : max (2^j) M ≤ s) (F : Finset I)
    (hF : F ⊆ slice P P.priority.toFinset m v s) (hn : ∀ i ∈ F, sheet i) :
    (∑ i ∈ F, adjusted P j sep i) ≤ (2:ℝ)^(-((s:ℝ) ^ (2.9:ℝ))) := by
  have hsub : F ⊆ (slice P P.priority.toFinset m v s).filter sheet :=
    fun i hi => mem_filter.mpr ⟨hF hi,hn i hi⟩
  refine le_trans ?_ (H.lists v s hs)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    fun i _ _ => one_div_nonneg.mpr (cap_pos P i).le)
  refine sum_le_sum fun i hi => ?_
  have hip := List.mem_toFinset.mp (slice_mem.mp (hF hi)).1
  rw [adjusted,if_pos (H.sheets i hip (hn i hi))]

theorem RowData.local_mass (H : RowData P p j M m sheet sep C) (v : V)
    (s : ℕ) (hs : max (2^j) M ≤ s) :
    (∑ i ∈ slice P (locals P m sheet (2^j)) m v s, 1 / (P.row i).cap) ≤
      2 * allowance s := by
  refine (sum_le_sum fun i _ => inv_le_adjusted P j sep i).trans ?_
  apply H.nonsheet_cost (v := v) hs
  · intro i hi
    obtain ⟨h,l⟩ := slice_mem.mp hi
    exact slice_mem.mpr ⟨(mem_filter.mp h).1,l⟩
  · exact fun _ hi => (locals_mem.mp (slice_mem.mp hi).1).2.1

#print axioms RowData.all_four
#print axioms RowData.local_mass

end StageChain