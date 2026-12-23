import StageChainChoice
import Mathlib.Logic.Relation

/-!
# Reaching an external witness by earlier deferrals

Start at any deferred site and follow earlier deferred predecessors in
the same active local support. The earliest reachable deferred site
must have an external responsible row. This verifies the deterministic
link directly. The probabilistic induction can instead apply Intro.choose
inside each enlarged support, avoiding the enumeration of entire links.
-/

set_option autoImplicit false
open Finset Relation
open scoped Classical
noncomputable section
namespace StageChain
open StageBudgets PredictableSigns

variable {V I : Type} [LinearOrder V] [Fintype V] [DecidableEq I]
  {P : Stage V I ℝ} {t : Plan V} {D : I → Plan V} {L : Finset I}
  {x : Config V} {v : V}

def earlier (P : Stage V I ℝ) (t : Plan V) (D : I → Plan V) (L : Finset I)
    (x : Config V) (v u : V) : Prop :=
  u < v ∧ P.keep t v x = false ∧ P.keep t u x = false ∧
    ∃ i ∈ L, Responsible P t x v i ∧ Active (P.row i) (D i) (P.keep t) x ∧
      v ∈ supp P i ∧ u ∈ supp P i

theorem Intro.link (H : Intro P t D) (safe : Safe P D L x)
    (hv : v ∈ t.sites) (hd : P.keep t v x = false) :
    ∃ z ∈ t.sites, P.keep t z x = false ∧ ReflTransGen (earlier P t D L x) v z ∧
      ∃ i ∈ external P L, Responsible P t x z i ∧ z ∈ supp P i ∧
        Active (P.row i) (D i) (P.keep t) x := by
  let E := univ.filter fun z => z ∈ t.sites ∧ P.keep t z x = false ∧
    ReflTransGen (earlier P t D L x) v z
  have he : E.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,hv,hd,.refl⟩⟩
  let z := E.min' he
  have hz : z ∈ E := E.min'_mem he
  obtain ⟨_,ht,hk,hp⟩ := mem_filter.mp hz
  obtain ⟨i,hi⟩ := get_responsible ht hk
  obtain ⟨hip,his⟩ := hi.row
  obtain ⟨ha,hpred⟩ := hi.witness H.sorted (H.inside i hip) (H.cover i hip)
  refine ⟨z,ht,hk,hp,i,mem_sdiff.mpr ⟨List.mem_toFinset.mpr hip,?_⟩,hi,his,ha⟩
  intro hL
  obtain ⟨u,hu,hlt,hdu⟩ := hpred (safe i hL)
  have hall : earlier P t D L x z u := ⟨hlt,hk,hdu,i,hL,hi,ha,his,hu⟩
  have hm : u ∈ E := mem_filter.mpr ⟨mem_univ _,H.site hip hu,hdu,hp.tail hall⟩
  exact (not_lt_of_ge (E.min'_le u hm)) hlt

theorem Intro.no_external (H : Intro P t D) (safe : Safe P D L x)
    (hl : ∀ i ∈ P.priority, i ∈ L) (hv : v ∈ t.sites) : P.keep t v x = true := by
  cases hd : P.keep t v x with
  | true => rfl
  | false =>
    obtain ⟨_,_,_,_,i,hi,_⟩ := H.link safe hv hd
    obtain ⟨hip,hn⟩ := mem_sdiff.mp hi
    exact (hn (hl i (List.mem_toFinset.mp hip))).elim

#print axioms Intro.link
#print axioms Intro.no_external

end StageChain