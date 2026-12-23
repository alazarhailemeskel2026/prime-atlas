import LinearConclusions
import Mathlib.Order.SupClosed
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Checking the definition of the extremal function

Reference: the Formal Conjectures project, ErdosProblems/1183.lean,
part I. Here we implement the specification in our own namespace.
A score may have an empty witness at threshold zero. This distinction
disappears when taking the supremum. We also translate the integer
bounds into the asymptotic predicate in the question.
-/

set_option autoImplicit false
open Filter Asymptotics
noncomputable section
namespace Erdos1183.Spec

def sizes (n : ℕ) : Set ℕ :=
  {t | ∀ χ : Finset (Fin n) → Bool, ∃ family : Finset (Finset (Fin n)),
      t ≤ family.card ∧ (∃ color : Bool, ∀ S ∈ family, χ S = color) ∧
        IsSublattice (family : Set (Finset (Fin n)))}

theorem operations {n : ℕ} (F : Finset (Finset (Fin n))) :
    IsSublattice (F : Set (Finset (Fin n))) ↔ Erdos1183.Closed F := by
  constructor
  · intro h A hA B hB
    exact ⟨h.supClosed hA hB,h.infClosed hA hB⟩
  · intro h
    exact ⟨fun {A} hA {B} hB => (h A hA B hB).1,
      fun {A} hA {B} hB => (h A hA B hB).2⟩

theorem agreement {n t : ℕ} : t ∈ sizes n ↔ t ≤ f n := by
  constructor
  · intro ht
    by_cases hz : t = 0
    · omega
    apply guaranteed_iff.mp
    intro χ
    obtain ⟨F,h,⟨b,hb⟩,hc⟩ := ht χ
    exact ⟨b,F,Finset.card_pos.mp (by omega),(operations _).mp hc,hb,h⟩
  · intro ht χ
    obtain ⟨b,F,_,hc,hb,h⟩ := guaranteed_iff.mpr ht χ
    exact ⟨F,h,⟨b,hb⟩,(operations _).mpr hc⟩

theorem equality (n : ℕ) : sSup (sizes n) = f n := by
  have h : IsGreatest (sizes n) (f n) :=
    ⟨agreement.mpr le_rfl,fun _ ht => agreement.mp ht⟩
  exact h.csSup_eq

theorem convert (h : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → n ≤ 2 * f n ∧ f n ≤ C * n) :
    (fun n : ℕ => ((sSup (sizes n) : ℕ) : ℝ)) =Θ[atTop] (fun n => (n : ℝ)) := by
  obtain ⟨C,hC⟩ := h
  simp only [equality]
  refine IsBigO.antisymm (IsBigO.of_bound (C:ℝ) ?_) (IsBigO.of_bound 2 ?_)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast (hC n hn).2
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast (hC n hn).1

#print axioms operations
#print axioms equality
#print axioms convert
end Erdos1183.Spec
