import MonitorListsPick
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Admissible lists with a four-class incidence bound

The input classes are those of eligible, allowed positions in one
record. The number of positions in the record carrying each of these
classes is one. The preassigned lists detect any bin of large total
mass and small individual masses. A later word value can determine
membership in the bin.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace MonitorLists
variable {α β : Type}

structure System (α β : Type) where
  U : Finset α
  labels : α → Finset β
  m : ℕ
  lim : ℕ
  length : ∀ w ∈ U, (labels w).card ≤ m
  four : ∀ A : Finset β, A.card = 4 → (U.filter fun w => A ⊆ labels w).card ≤ lim
  p : α → ℝ
  nonneg : ∀ x ∈ U, 0 ≤ p x
  subprob : ∑ x ∈ U, p x ≤ 1

namespace System
variable (D : System α β)

def used (l : List α) : Finset β := l.toFinset.biUnion D.labels

def step (l : List α) : Finset α := D.U.filter fun w =>
  w ∉ l ∧ (D.labels w ∩ D.used l).card ≤ 3

theorem mem_step {l : List α} {w : α} : w ∈ D.step l ↔
    w ∈ D.U ∧ w ∉ l ∧ (D.labels w ∩ D.used l).card ≤ 3 := mem_filter

theorem valid_sub {l : List α} (hv : valid D.step l) : l.toFinset ⊆ D.U := by
  induction l with
  | nil => simp
  | cons w l ih =>
    rw [valid] at hv
    simp only [List.toFinset_cons]
    exact insert_subset (D.mem_step.mp hv.2).1 (ih hv.1)

theorem no_repeat {l : List α} (hv : valid D.step l) : l.Nodup := by
  induction l with
  | nil => simp
  | cons w l ih =>
    rw [valid] at hv
    exact List.nodup_cons.mpr ⟨(D.mem_step.mp hv.2).2.1,ih hv.1⟩

theorem labels_count {l : List α} (hv : valid D.step l) :
    (D.used l).card ≤ l.length * D.m := by
  have h := card_biUnion_le_card_mul l.toFinset D.labels D.m
    (fun w hw => D.length w (D.valid_sub hv hw))
  rwa [List.toFinset_card_of_nodup (D.no_repeat hv)] at h

def blocked (t : ℕ) : ℕ := t + (t * D.m) ^ 4 * D.lim

theorem few_blocked {l : List α} (hv : valid D.step l) {t : ℕ} (ht : l.length ≤ t) :
    (D.U \ D.step l).card ≤ D.blocked t := by
  let fourSets := (D.used l).powersetCard 4
  let C := fun (A : Finset β) => D.U.filter fun w => A ⊆ D.labels w
  have sub : D.U \ D.step l ⊆ l.toFinset ∪ fourSets.biUnion C := by
    intro w hw
    obtain ⟨hu,h⟩ := mem_sdiff.mp hw
    by_cases hm : w ∈ l
    · exact mem_union_left _ (List.mem_toFinset.mpr hm)
    have many : 4 ≤ (D.labels w ∩ D.used l).card := by
      by_contra! ht'
      exact h (D.mem_step.mpr ⟨hu,hm,by omega⟩)
    obtain ⟨A,hsub,heq⟩ := exists_subset_card_eq many
    exact mem_union_right _ (mem_biUnion.mpr ⟨A,
      mem_powersetCard.mpr ⟨hsub.trans inter_subset_right,heq⟩,
      mem_filter.mpr ⟨hu,hsub.trans inter_subset_left⟩⟩)
  have fs : fourSets.card ≤ (t * D.m) ^ 4 := by
    dsimp [fourSets]
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans
      (Nat.pow_le_pow_left ((D.labels_count hv).trans (Nat.mul_le_mul_right _ ht)) _)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [List.toFinset_card_of_nodup (D.no_repeat hv)]
  exact Nat.add_le_add ht
    ((card_biUnion_le_card_mul fourSets C D.lim (fun A h =>
      D.four A (mem_powersetCard.mp h).2)).trans (Nat.mul_le_mul_right _ fs))

/-- A fixed collection of lists serving every eligible subset of records. -/
theorem list_family (t n : ℕ) (h a : ℝ)
    (hh : 0 < h) (hu : h ≤ 1) (ha : 0 ≤ a)
    (loss : D.blocked t * a ≤ h / 2)
    (hn : (D.U.card : ℝ) < (h / 2) ^ t * n) :
    ∃ S : Finset (List α), S.card ≤ n ∧
      (∀ l ∈ S, valid D.step l ∧ l.length = t) ∧
      ∀ A ⊆ D.U, h ≤ ∑ w ∈ A, D.p w →
        (∀ w ∈ A, D.p w ≤ a) → ∃ l ∈ S, inside A l := by
  let bins := D.U.powerset.filter (fun A =>
    h ≤ (∑ w ∈ A, D.p w) ∧ ∀ w ∈ A, D.p w ≤ a)
  have ex : ∀ A ∈ bins, ∀ l, valid D.step l → l.length < t →
      h / 2 ≤ ∑ w ∈ (D.step l ∩ A), D.p w := by
    intro A hA l hv ht
    obtain ⟨hsub,hbig,hsmall⟩ := mem_filter.mp hA
    have hAU := mem_powerset.mp hsub
    let B := D.step l ∩ A
    have hB : A \ B ⊆ D.U \ D.step l := by
      intro w hw
      obtain ⟨hw,hb⟩ := mem_sdiff.mp hw
      exact mem_sdiff.mpr ⟨hAU hw,fun e => hb (mem_inter.mpr ⟨e,hw⟩)⟩
    have low : (∑ w ∈ A \ B, D.p w) ≤ h / 2 := by
      calc
        _ ≤ ∑ _w ∈ A \ B, a := sum_le_sum fun w hw => hsmall w (mem_sdiff.mp hw).1
        _ = ((A \ B).card : ℝ) * a := by simp
        _ ≤ (D.blocked t : ℝ) * a := mul_le_mul_of_nonneg_right (by
          exact_mod_cast (card_le_card hB).trans (D.few_blocked hv ht.le)) ha
        _ ≤ _ := loss
    have split : (∑ w ∈ A \ B, D.p w) + (∑ w ∈ B, D.p w) = ∑ w ∈ A, D.p w :=
      sum_sdiff inter_subset_right
    change h / 2 ≤ ∑ w ∈ B, D.p w
    linarith only [low,split,hbig]
  let Y : Data α := {
    U := D.U
    p := D.p
    nonneg := D.nonneg
    subprob := D.subprob
    t := t
    c := h / 2
    cpos := by positivity
    cle := by linarith
    step := D.step
    step_sub := fun _ => filter_subset _ _
    bins := bins
    sub := fun _ hA => mem_powerset.mp (mem_filter.mp hA).1
    extend := ex }
  obtain ⟨S,hS,hgood,hall⟩ := Y.cover n hn
  refine ⟨S,hS,hgood,?_⟩
  intro A hsub hbig hsmall
  exact hall A (mem_filter.mpr ⟨mem_powerset.mpr hsub,hbig,hsmall⟩)

end System

#print axioms System.few_blocked
#print axioms System.list_family
end MonitorLists
