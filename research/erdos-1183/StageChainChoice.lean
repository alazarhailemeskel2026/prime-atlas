import StageChainVisit
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset

/-!
# Selecting a witness at a deterministic enlargement

The four-site hypothesis bounds the size of the enlargement independently
of the signs. To find the next row, take the first deferred site of the
enlargement. If its responsible row is local, an earlier deferred member
of that support lies outside the enlargement. Thus only three sites of
the whole row can be old. This directly proves the selection required in
Section 17 without constructing a list of all intermediate deferrals.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace StageChain
open StageBudgets PredictableSigns

variable {V I : Type}

section Sets
variable [DecidableEq V] (S : I → Finset V) (L : Finset I)

def enlarge (R : Finset V) : Finset V :=
  R ∪ (L.filter fun i => 4 ≤ (S i ∩ R).card).biUnion S

def touch (R : Finset V) : Finset I := L.filter fun i => (S i ∩ R).Nonempty

def steps (R : Finset V) : Finset I :=
  (touch S L (enlarge S L R)).filter fun i => ¬ S i ⊆ enlarge S L R

theorem self_subset (R : Finset V) : R ⊆ enlarge S L R := subset_union_left

theorem touch_spec {R : Finset V} {i : I} :
    i ∈ touch S L R ↔ i ∈ L ∧ ∃ v ∈ R, v ∈ S i := by
  rw [touch, mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,(mem_inter.mp hv).2,(mem_inter.mp hv).1⟩
  · rintro ⟨v,hr,hv⟩
    exact ⟨v,mem_inter.mpr ⟨hv,hr⟩⟩

theorem step_mem {R : Finset V} {i : I} (hi : i ∈ steps S L R) :
    i ∈ L ∧ (S i ∩ R).card ≤ 3 ∧ R.card < (R ∪ S i).card := by
  obtain ⟨ht,hn⟩ := mem_filter.mp hi
  have hm := (mem_filter.mp ht).1
  refine ⟨hm, ?_, card_lt_card ⟨subset_union_left, ?_⟩⟩
  · by_contra! h
    apply hn
    intro v hv
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hm,h⟩,hv⟩)
  · exact fun h => hn (subset_union_right.trans (h.trans (self_subset S L R)))

def Four (d : ℕ) : Prop :=
  ∀ Q : Finset V, Q.card = 4 → (L.filter fun i => Q ⊆ S i).card ≤ d

/-- The four-site count applies to each set of size four. It counts
underlying row labels, including distinct rows on identical supports. -/
theorem size_enlarge {d B : ℕ} (hd : Four S L d) (hB : ∀ i ∈ L, (S i).card ≤ B)
    (R : Finset V) :
    (enlarge S L R).card ≤ R.card + R.card^4 * d * B := by
  let Q := R.powersetCard 4
  let C := fun F : Finset V => L.filter fun i => F ⊆ S i
  let E := L.filter fun i => 4 ≤ (S i ∩ R).card
  have hsub : E ⊆ Q.biUnion C := by
    intro i hi
    obtain ⟨hL,hi⟩ := mem_filter.mp hi
    obtain ⟨F,hF,hc⟩ := exists_subset_card_eq hi
    exact mem_biUnion.mpr ⟨F,mem_powersetCard.mpr ⟨hF.trans inter_subset_right,hc⟩,
      mem_filter.mpr ⟨hL,hF.trans inter_subset_left⟩⟩
  have hq : Q.card ≤ R.card^4 := by
    rw [show Q = R.powersetCard 4 from rfl,card_powersetCard]
    exact Nat.choose_le_pow _ _
  have he : E.card ≤ R.card^4 * d :=
    (card_le_card hsub).trans ((card_biUnion_le_card_mul Q C d
      (fun F h => hd F (mem_powersetCard.mp h).2)).trans (Nat.mul_le_mul_right _ hq))
  apply (card_union_le _ _).trans
  exact Nat.add_le_add_left
    ((card_biUnion_le_card_mul E S B (fun i hi => hB i (mem_filter.mp hi).1)).trans
     (Nat.mul_le_mul_right _ he)) _

end Sets

variable [Fintype V] [LinearOrder V] {P : Stage V I ℝ} {t : Plan V}
  {D : I → Plan V} {x : Config V} {v : V}

/-- The introduction subplan and total leaf order can be fixed before
the signs are sampled. -/
structure Intro (P : Stage V I ℝ) (t : Plan V) (D : I → Plan V) : Prop where
  sorted : t.sites.Pairwise (· < ·)
  inside : ∀ i ∈ P.priority, (D i).Inside t
  cover : ∀ i ∈ P.priority, rowSupport (P.row i) ⊆ (D i).sites.toFinset

def supp (P : Stage V I ℝ) (i : I) := rowSupport (P.row i)

theorem Intro.site (H : Intro P t D) {i : I} (hi : i ∈ P.priority)
    (hv : v ∈ supp P i) : v ∈ t.sites :=
  (H.inside i hi).mem (List.mem_toFinset.mp (H.cover i hi hv))

variable [DecidableEq I]

def external (P : Stage V I ℝ) (L : Finset I) : Finset I := P.priority.toFinset \ L

def Safe (P : Stage V I ℝ) (D : I → Plan V) (L : Finset I) (x : Config V) : Prop :=
  ∀ i ∈ L, (P.row i).rawSafe (D i) x

/-- Every deterministic set containing a given deferred site exposes
either an external witness touching its enlargement or a local witness
adding a new site and overlapping the old set in at most three sites. -/
theorem Intro.choose (H : Intro P t D) {L : Finset I} (hx : Safe P D L x)
    (hv : v ∈ t.sites) (hdef : P.keep t v x = false)
    {R : Finset V} (hr : v ∈ R) :
    (∃ i ∈ steps (supp P) L R, Active (P.row i) (D i) (P.keep t) x) ∨
    (∃ i ∈ touch (supp P) (external P L) (enlarge (supp P) L R),
        Active (P.row i) (D i) (P.keep t) x) := by
  let U := enlarge (supp P) L R
  let E := U.filter fun u => u ∈ t.sites ∧ P.keep t u x = false
  have he : E.Nonempty :=
    ⟨v, mem_filter.mpr ⟨self_subset _ _ _ hr,hv,hdef⟩⟩
  let w := E.min' he
  have hw : w ∈ E := E.min'_mem he
  obtain ⟨hu,ht,hk⟩ := mem_filter.mp hw
  obtain ⟨i,hi⟩ := get_responsible ht hk
  obtain ⟨hip,his⟩ := hi.row
  obtain ⟨ha,hpred⟩ := hi.witness H.sorted (H.inside i hip) (H.cover i hip)
  by_cases hL : i ∈ L
  · left
    refine ⟨i, mem_filter.mpr ⟨(touch_spec _ _).mpr ⟨hL,w,hu,his⟩,?_⟩,ha⟩
    intro hsubset
    obtain ⟨u,hs,hlt,hdef'⟩ := hpred (hx i hL)
    have hm : u ∈ E := mem_filter.mpr ⟨hsubset hs,H.site hip hs,hdef'⟩
    exact (not_lt_of_ge (E.min'_le u hm)) hlt
  · right
    exact ⟨i,(touch_spec _ _).mpr
      ⟨mem_sdiff.mpr ⟨List.mem_toFinset.mpr hip,hL⟩,w,hu,his⟩,ha⟩

#print axioms step_mem
#print axioms size_enlarge
#print axioms Intro.choose

end StageChain
