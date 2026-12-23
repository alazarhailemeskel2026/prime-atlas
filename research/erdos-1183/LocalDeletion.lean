import PredictableSignsLocal

/-!
# Asymmetric local lemma and the cost of deletion

Finite, non-uniform probability laws for the initial markers in Section 14.
The events, their supports and the avoidance operation are shared with
the deferred-sign argument. We first work with arbitrary dependency
neighborhoods and an upper bound after conditioning on nonneighbors.
Independence for product laws and the marker activities are treated next.

The induction proves conditional bounds with denominators cleared.
Positive survival then gives the ordinary conditional inequalities,
including the deletion estimate for every nonnegative observable.
-/

set_option autoImplicit false
open Finset
open PredictableSigns (avoid avoid_empty avoid_anti avoid_insert exp_survival)
open scoped Classical
noncomputable section

namespace LocalDeletion

/-- A finite law may assign zero weight to some outcomes. -/
structure Law (Ω : Type) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

namespace Law

variable {Ω ι : Type} [Fintype Ω] (μ : Law Ω)

/-- Probability of an event, viewed as a finite set of outcomes. -/
def prob (A : Finset Ω) : ℝ := ∑ x ∈ A, μ.weight x

/-- Conditional expectation given A. We prove positivity of its
denominator each time we use conditioning. -/
def mean (A : Finset Ω) (f : Ω → ℝ) : ℝ :=
  (∑ x ∈ A, μ.weight x * f x) / μ.prob A

theorem prob_nonneg (A : Finset Ω) : 0 ≤ μ.prob A :=
  sum_nonneg fun x _ => μ.nonneg x

@[simp] theorem prob_univ : μ.prob univ = 1 := μ.total

theorem prob_mono {A B : Finset Ω} (h : A ⊆ B) : μ.prob A ≤ μ.prob B :=
  sum_le_sum_of_subset_of_nonneg h fun x _ _ => μ.nonneg x

theorem prob_le_one (A : Finset Ω) : μ.prob A ≤ 1 :=
  (μ.prob_mono (subset_univ A)).trans_eq μ.prob_univ

theorem nonempty_of_prob_pos {A : Finset Ω} (h : 0 < μ.prob A) : A.Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn] at h
  simp [prob] at h

variable [DecidableEq Ω]

theorem prob_split (A B : Finset Ω) :
    μ.prob (A \ B) + μ.prob (A ∩ B) = μ.prob A := by
  have he : A \ B = A \ (A ∩ B) := by
    ext x
    simp only [mem_sdiff, mem_inter]
    constructor
    · exact fun h => ⟨h.1, fun g => h.2 g.2⟩
    · exact fun h => ⟨h.1, fun g => h.2 ⟨h.1,g⟩⟩
  rw [he]
  exact sum_sdiff inter_subset_left

/-- Conditional charges in the form needed before positivity is known. -/
def Charges (bad : ι → Finset Ω) (F : Finset ι) (c : ι → ℝ) : Prop :=
  ∀ R ⊆ F, ∀ i ∈ F, i ∉ R →
    μ.prob (avoid bad R ∩ bad i) ≤ c i * μ.prob (avoid bad R)

variable {μ} {bad : ι → Finset Ω} {F R : Finset ι} {c : ι → ℝ}

theorem Charges.restrict (h : μ.Charges bad F c) (hR : R ⊆ F) : μ.Charges bad R c :=
  fun D hD i hi => h D (hD.trans hR) i (hR hi)

variable [DecidableEq ι]

/-- Restoring events one at a time. -/
theorem Charges.survive (h : μ.Charges bad F c) (hR : R ⊆ F)
    (hc : ∀ i ∈ F, c i ≤ 1) :
    (∏ i ∈ F \ R, (1 - c i)) * μ.prob (avoid bad R) ≤ μ.prob (avoid bad F) := by
  suffices hs : ∀ D ⊆ F \ R,
      (∏ i ∈ D, (1 - c i)) * μ.prob (avoid bad R) ≤ μ.prob (avoid bad (D ∪ R)) by
    simpa only [sdiff_union_of_subset hR] using hs (F \ R) Subset.rfl
  intro D
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    intro hD
    obtain ⟨hiF, hiR⟩ := mem_sdiff.mp (hD (mem_insert_self i D))
    have hd : D ⊆ F \ R := (subset_insert i D).trans hD
    have sub : D ∪ R ⊆ F := union_subset (hd.trans sdiff_subset) hR
    have hn : i ∉ D ∪ R := fun hm => hiR ((mem_union.mp hm).resolve_left hi)
    have hh := h (D ∪ R) sub i hiF hn
    have he := μ.prob_split (avoid bad (D ∪ R)) (bad i)
    rw [prod_insert hi, mul_assoc, insert_union, avoid_insert]
    refine (mul_le_mul_of_nonneg_left (ih hd) (sub_nonneg.mpr (hc i hiF))).trans ?_
    linarith

theorem Charges.positive (h : μ.Charges bad F c) (hc : ∀ i ∈ F, c i < 1) :
    0 < μ.prob (avoid bad F) := by
  have hs := h.survive (empty_subset F) (fun i hi => (hc i hi).le)
  rw [sdiff_empty, avoid_empty, prob_univ, mul_one] at hs
  exact lt_of_lt_of_le (prod_pos fun i hi => sub_pos.mpr (hc i hi)) hs

/-- A larger set of neighbors gives a smaller survival product. -/
private theorem survival_antitone {D E : Finset ι} (h : D ⊆ E)
    (hc : ∀ j ∈ E, 0 ≤ c j ∧ c j ≤ 1) :
    (∏ j ∈ E, (1 - c j)) ≤ ∏ j ∈ D, (1 - c j) := by
  have he : (∏ j ∈ E \ D, (1 - c j)) ≤ 1 := by
    apply prod_le_one
    · exact fun j hj => sub_nonneg.mpr (hc j (mem_sdiff.mp hj).1).2
    · exact fun j hj => sub_le_self _ (hc j (mem_sdiff.mp hj).1).1
  have hd : 0 ≤ ∏ j ∈ D, (1 - c j) :=
    prod_nonneg fun j hj => sub_nonneg.mpr (hc j (h hj)).2
  rw [← prod_sdiff h]
  exact (mul_le_mul_of_nonneg_right he hd).trans_eq (one_mul _)

/-- The probability estimate on joint avoidance of any subfamily of
nonneighbors suffices. All conditional bounds at a given cardinality
use only bounds at smaller cardinalities. -/
theorem charges_of_nonneighbors (N : ι → Finset ι) (hN : ∀ i ∈ F, N i ⊆ F)
    (hc : ∀ i ∈ F, 0 ≤ c i ∧ c i ≤ 1)
    (hbase : ∀ i ∈ F, ∀ Q ⊆ F, i ∉ Q → Disjoint (N i) Q →
      μ.prob (avoid bad Q ∩ bad i) ≤
        c i * (∏ j ∈ N i, (1 - c j)) * μ.prob (avoid bad Q)) :
    μ.Charges bad F c := by
  intro R
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro hR i hi hn
    have hold : μ.Charges bad R c := by
      intro D hD j hj hjD
      have hlt : D ⊂ R := (ssubset_iff_of_subset hD).mpr ⟨j, hj, hjD⟩
      exact ih D hlt (hD.trans hR) j (hR hj) hjD
    let Q := R \ N i
    have hQ : Q ⊆ R := sdiff_subset
    have hnew : R \ Q ⊆ N i := by
      intro j hj
      obtain ⟨hjR, hjQ⟩ := mem_sdiff.mp hj
      by_contra h
      exact hjQ (mem_sdiff.mpr ⟨hjR, h⟩)
    have hsur := hold.survive hQ (fun j hj => (hc j (hR hj)).2)
    have hprod := survival_antitone hnew (fun j hj => hc j (hN i hi hj))
    have hsize : (∏ j ∈ N i, (1 - c j)) * μ.prob (avoid bad Q) ≤
        μ.prob (avoid bad R) :=
      (mul_le_mul_of_nonneg_right hprod (μ.prob_nonneg _)).trans hsur
    have hsub : avoid bad R ∩ bad i ⊆ avoid bad Q ∩ bad i := by
      intro x hx
      exact mem_inter.mpr ⟨avoid_anti hQ (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
    calc
      _ ≤ μ.prob (avoid bad Q ∩ bad i) := μ.prob_mono hsub
      _ ≤ _ := hbase i hi Q (hQ.trans hR) (fun h => hn (hQ h)) disjoint_sdiff
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsize (hc i hi).1

/-- The price of restoring the constraints in F outside R. -/
def price (c : ι → ℝ) (F R : Finset ι) : ℝ := ∏ i ∈ F \ R, (1 - c i)⁻¹

theorem price_le_exp (h : ∀ i ∈ F, 0 ≤ c i ∧ c i ≤ 1 / 2) :
    price c F R ≤ Real.exp (2 * ∑ i ∈ F \ R, c i) := by
  have he := exp_survival (D := F \ R) (fun i hi => h i (mem_sdiff.mp hi).1)
  rw [Real.exp_neg] at he
  rw [price, prod_inv_distrib]
  exact (inv_le_inv₀ (lt_of_lt_of_le (inv_pos.mpr (Real.exp_pos _)) he)
    (inv_pos.mpr (Real.exp_pos _))).mpr he |>.trans_eq (inv_inv _)

/-- Conditional expectations can only increase by the indicated factor
when the removed constraints are restored. -/
theorem Charges.reinsert (h : μ.Charges bad F c) (hR : R ⊆ F)
    (hc : ∀ i ∈ F, c i < 1) {f : Ω → ℝ} (hf : ∀ x ∈ avoid bad R, 0 ≤ f x) :
    μ.mean (avoid bad F) f ≤ μ.mean (avoid bad R) f * price c F R := by
  have hp : 0 < ∏ i ∈ F \ R, (1 - c i) :=
    prod_pos fun i hi => sub_pos.mpr (hc i (mem_sdiff.mp hi).1)
  have hr := (h.restrict hR).positive (fun i hi => hc i (hR hi))
  have h0 : 0 ≤ μ.mean (avoid bad R) f :=
    div_nonneg (sum_nonneg fun x hx => mul_nonneg (μ.nonneg x) (hf x hx)) hr.le
  have hcard : μ.prob (avoid bad R) ≤ price c F R * μ.prob (avoid bad F) := by
    rw [price, prod_inv_distrib]
    exact (le_inv_mul_iff₀ hp).mpr (h.survive hR fun i hi => (hc i hi).le)
  apply (div_le_iff₀ (h.positive hc)).mpr
  calc
    _ ≤ ∑ x ∈ avoid bad R, μ.weight x * f x :=
      sum_le_sum_of_subset_of_nonneg (avoid_anti hR)
        (fun x hx _ => mul_nonneg (μ.nonneg x) (hf x hx))
    _ = μ.mean (avoid bad R) f * μ.prob (avoid bad R) := (div_mul_cancel₀ _ hr.ne').symm
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcard h0

/-- The four conclusions of the local lemma and deletion estimate. -/
structure Bounds (μ : Law Ω) (bad : ι → Finset Ω) (F : Finset ι) (c : ι → ℝ) : Prop where
  positive : ∀ R ⊆ F, 0 < μ.prob (avoid bad R)
  conditional : ∀ R ⊆ F, ∀ i ∈ F, i ∉ R →
    μ.prob (avoid bad R ∩ bad i) / μ.prob (avoid bad R) ≤ c i
  reinsert : ∀ R ⊆ F, ∀ f : Ω → ℝ, (∀ x ∈ avoid bad R, 0 ≤ f x) →
    μ.mean (avoid bad F) f ≤ μ.mean (avoid bad R) f * price c F R
  exponential : (∀ i ∈ F, c i ≤ 1/2) → ∀ R ⊆ F,
    price c F R ≤ Real.exp (2 * ∑ i ∈ F \ R, c i)

theorem Charges.bounds (h : μ.Charges bad F c) (hc : ∀ i ∈ F, 0 ≤ c i ∧ c i < 1) :
    μ.Bounds bad F c := by
  have hpos : ∀ D ⊆ F, 0 < μ.prob (avoid bad D) :=
    fun D hD => (h.restrict hD).positive (fun i hi => (hc i (hD hi)).2)
  refine ⟨hpos, ?_, ?_, ?_⟩
  · intro D hD i hi hn
    exact (div_le_iff₀ (hpos D hD)).mpr (h D hD i hi hn)
  · exact fun _ hD _ hf => h.reinsert hD (fun i hi => (hc i hi).2) hf
  · exact fun hh _ _ => price_le_exp (fun i hi => ⟨(hc i hi).1, hh i hi⟩)

#print axioms charges_of_nonneighbors
#print axioms Charges.bounds

end Law
end LocalDeletion
