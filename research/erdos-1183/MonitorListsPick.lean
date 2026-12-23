import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A finite family of tests for all large bins

Section 18 needs a list family fixed before any current sign is read.
The proof here is a deterministic alternative to independent sampling.
At each step one next record retains a fraction c of all bins still
under consideration. After t steps this gives one admissible list in a
fraction c^t of those bins. Repeat on the missed bins. The size bound
uses only the number of records and holds simultaneously for all bins.
Lists store the most recent record at the head.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace MonitorLists

variable {α : Type}

def inside (A : Finset α) (l : List α) : Prop := ∀ x ∈ l, x ∈ A

def valid (step : List α → Finset α) : List α → Prop
  | [] => True
  | x :: xs => valid step xs ∧ x ∈ step xs

/-- The weights of allowed choices can sum to less than 1.
The missing mass plays the role of the null record. -/
structure Data (α : Type) where
  U : Finset α
  p : α → ℝ
  nonneg : ∀ x ∈ U, 0 ≤ p x
  subprob : ∑ x ∈ U, p x ≤ 1
  t : ℕ
  c : ℝ
  cpos : 0 < c
  cle : c ≤ 1
  step : List α → Finset α
  step_sub : ∀ l, step l ⊆ U
  bins : Finset (Finset α)
  sub : ∀ A ∈ bins, A ⊆ U
  extend : ∀ A ∈ bins, ∀ l, valid step l → l.length < t →
    c ≤ ∑ x ∈ (step l ∩ A), p x

namespace Data
variable (D : Data α)

private theorem pick (F : Finset (Finset α)) (hF : F ⊆ D.bins)
    (hne : F.Nonempty) (l : List α) (hl : valid D.step l) (ht : l.length < D.t) :
    ∃ x ∈ D.step l, D.c * F.card ≤ ((F.filter fun A => x ∈ A).card : ℝ) := by
  have lo : D.c * F.card ≤
      ∑ x ∈ D.step l, D.p x * ((F.filter fun A => x ∈ A).card : ℝ) := by
    calc
      _ = ∑ _A ∈ F, D.c := by simp [mul_comm]
      _ ≤ ∑ A ∈ F, ∑ x ∈ D.step l ∩ A, D.p x :=
        sum_le_sum (fun A h => D.extend A (hF h) l hl ht)
      _ = ∑ A ∈ F, ∑ x ∈ D.step l, if x ∈ A then D.p x else 0 := by
        refine sum_congr rfl (fun A _ => ?_)
        rw [← sum_filter, filter_mem_eq_inter]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl (fun x _ => ?_)
        rw [← sum_filter]
        simp [mul_comm]
  have hp : 0 < D.c * F.card :=
    mul_pos D.cpos (by exact_mod_cast card_pos.mpr hne)
  have hs : (D.step l).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at lo
    exact hp.not_ge lo
  obtain ⟨x,hx,hmax⟩ := exists_max_image (D.step l)
    (fun x => ((F.filter fun A => x ∈ A).card : ℝ)) hs
  refine ⟨x,hx,lo.trans ?_⟩
  have sub : ∑ y ∈ D.step l, D.p y ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (D.step_sub l)
      (fun y hy _ => D.nonneg y hy)).trans D.subprob
  calc
    _ ≤ ∑ y ∈ D.step l, D.p y * ((F.filter fun A => x ∈ A).card : ℝ) :=
      sum_le_sum (fun y hy =>
        mul_le_mul_of_nonneg_left (hmax y hy) (D.nonneg y (D.step_sub l hy)))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) sub

private theorem retain (F : Finset (Finset α)) (hF : F ⊆ D.bins)
    (hne : F.Nonempty) (k : ℕ) (hk : k ≤ D.t) :
    ∃ l : List α, valid D.step l ∧ l.length = k ∧
      D.c ^ k * F.card ≤ ((F.filter fun A => inside A l).card : ℝ) := by
  induction k with
  | zero => exact ⟨[],trivial,rfl,by simp [inside]⟩
  | succ k ih =>
    obtain ⟨l,hl,hk',hkeep⟩ := ih (by omega)
    let G := F.filter (fun A => inside A l)
    have hg : G.Nonempty := by
      apply card_pos.mp
      have pos := mul_pos (pow_pos D.cpos k) (show 0 < (F.card : ℝ) by
        exact_mod_cast card_pos.mpr hne)
      have z : (0 : ℝ) < G.card := pos.trans_le hkeep
      exact_mod_cast z
    obtain ⟨x,hx,hs⟩ := D.pick G ((filter_subset _ _).trans hF) hg l hl (by omega)
    refine ⟨x::l,⟨hl,hx⟩,by simp [hk'],?_⟩
    have eq : F.filter (fun A => inside A (x :: l)) =
        G.filter (fun A => x ∈ A) := by
      ext A
      simp [G, inside, and_left_comm, and_comm]
    rw [eq, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hkeep D.cpos.le).trans hs

/-- Repeatedly cover a fixed positive fraction of the bins still uncovered. -/
theorem many (F : Finset (Finset α)) (hF : F ⊆ D.bins) (n : ℕ) :
    ∃ S : Finset (List α), S.card ≤ n ∧
      (∀ l ∈ S, valid D.step l ∧ l.length = D.t) ∧
      ((F.filter fun A => ∀ l ∈ S, ¬inside A l).card : ℝ) ≤
        (1 - D.c ^ D.t) ^ n * F.card := by
  induction n with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨S,hS,hgood,hrem⟩ := ih
    let G := F.filter (fun A => ∀ l ∈ S, ¬inside A l)
    have hcn : 0 ≤ 1 - D.c ^ D.t :=
      sub_nonneg.mpr (pow_le_one₀ D.cpos.le D.cle)
    have hc : (G.card : ℝ) ≤ (1 - D.c ^ D.t) ^ n * F.card := hrem
    by_cases hg : G.Nonempty
    · obtain ⟨l,hl,ht,hh⟩ := D.retain G ((filter_subset _ _).trans hF) hg D.t le_rfl
      refine ⟨insert l S, (card_insert_le _ _).trans (by omega), ?_, ?_⟩
      · intro w hw
        rcases mem_insert.mp hw with rfl|h
        · exact ⟨hl,ht⟩
        · exact hgood w h
      have eq : F.filter (fun A => ∀ w ∈ insert l S, ¬inside A w) =
                 G.filter (fun A => ¬inside A l) := by
        ext A
        simp [G, and_comm, and_left_comm]
      rw [eq, pow_succ', mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left hc hcn)
      have cnt : ((G.filter fun A => inside A l).card : ℝ) +
          ((G.filter fun A => ¬inside A l).card : ℝ) = G.card := by
        exact_mod_cast G.filter_card_add_filter_neg_card_eq_card (fun A => inside A l)
      rw [sub_mul, one_mul]
      linarith only [cnt, hh]
    · refine ⟨S, by omega, hgood, ?_⟩
      change (G.card : ℝ) ≤ _
      rw [not_nonempty_iff_eq_empty.mp hg, card_empty, Nat.cast_zero]
      positivity

private theorem discount (n : ℕ) (hn : (D.U.card : ℝ) < D.c ^ D.t * n) :
    (1 - D.c ^ D.t) ^ n * D.bins.card < 1 := by
  have hsub : D.bins ⊆ D.U.powerset := fun _ h => mem_powerset.mpr (D.sub _ h)
  have hb : (D.bins.card : ℝ) ≤ 2 ^ D.U.card := by
    have e := card_le_card hsub
    rw [card_powerset] at e
    exact_mod_cast e
  have hcn : 0 ≤ 1 - D.c ^ D.t :=
    sub_nonneg.mpr (pow_le_one₀ D.cpos.le D.cle)
  have a : 1 - D.c ^ D.t ≤ Real.exp (-(D.c ^ D.t)) := by
    linarith only [Real.add_one_le_exp (-(D.c ^ D.t))]
  have b : (2 : ℝ) ≤ Real.exp 1 := by
    linarith only [Real.add_one_le_exp 1]
  calc
    _ ≤ (Real.exp (-(D.c ^ D.t))) ^ n * (Real.exp 1) ^ D.U.card :=
      mul_le_mul (pow_le_pow_left₀ hcn a _) (hb.trans (pow_le_pow_left₀ (by norm_num) b _))
        (by positivity) (by positivity)
    _ < 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_one_iff]
      linarith only [hn]

/-- All eligible bins, including ones selected after observing the row values,
contain an admissible list from the same family. -/
theorem cover (n : ℕ) (hn : (D.U.card : ℝ) < D.c ^ D.t * n) :
    ∃ S : Finset (List α), S.card ≤ n ∧
      (∀ l ∈ S, valid D.step l ∧ l.length = D.t) ∧
      ∀ A ∈ D.bins, ∃ l ∈ S, inside A l := by
  obtain ⟨S,hcard,hgood,hrem⟩ := D.many D.bins (Subset.refl _) n
  refine ⟨S,hcard,hgood,?_⟩
  intro A hA
  by_contra! hfail
  let W := D.bins.filter (fun A => ∀ l ∈ S, ¬inside A l)
  have ne : W.Nonempty := ⟨A,mem_filter.mpr ⟨hA,hfail⟩⟩
  have one : 1 ≤ W.card := card_pos.mpr ne
  have hr : (1 : ℝ) ≤ W.card := by exact_mod_cast one
  exact hr.not_gt (hrem.trans_lt (D.discount n hn))

end Data

#print axioms Data.cover
end MonitorLists
