import WindowMomentStarts
import WindowMomentClasses
import Mathlib.Data.Finset.Sort

/-!
# Counting prescribed matches in a draw prefix

For each marked fresh start choose an increasing tuple of its marked
positions and an earlier occurrence matching each position. Within a
fixed choice the fresh observations at the selected positions are
constant. A bound on each such fiber gives a bound on all fresh starts,
uniform over every ordered prefix, including repeats and discarded words.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace Incidence
open WindowMoment

variable {k t r d : ℕ} {V Q : Type}

/-- On a fiber the same selected coordinates have the same labels on
every start. Equality between different selected coordinates is allowed. -/
def EqualAt (c : Fin d → Fin k → V) (E : Finset (Fin d)) (u : Fin r → Fin k) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ j, c x (u j) = c y (u j)

/-- A one-fiber bound uniform in the prescribed labels and positions. -/
def Fibers (r : ℕ) (c : Fin d → Fin k → V) (U : Finset (Fin d)) (C : ℝ) : Prop :=
  ∀ (E : Finset (Fin d)), E ⊆ U → ∀ u : Fin r → Fin k,
    StrictMono u → EqualAt c E u → (E.card : ℝ) ≤ C

/-- The number of marks after the i-th draw is replaced by x. -/
def count (c : Fin d → Fin k → V) (p : Draw t (Fin d)) (i : Fin t)
    (x : Fin d) : ℕ := (marks (fun a => c (Function.update p i x a)) i).card

/-- There are at most (ktk)ʳ choices of a prescription. A mark need
only have one earlier match, with no uniqueness requirement. -/
theorem matches_bound {c : Fin d → Fin k → V} {U : Finset (Fin d)}
    {C : ℝ} (hc : 0 ≤ C) (h : Fibers r c U C) (p : Draw t (Fin d)) (i : Fin t) :
    ((U.filter (fun x => r ≤ count c p i x)).card : ℝ) ≤
      ((k : ℝ) * (t*k)) ^ r * C := by
  let F := Fin r → Fin k × Fin t × Fin k
  let A : Finset F := univ.filter fun f => StrictMono (fun j => (f j).1)
  let B (f : F) := U.filter fun x => ∀ j, c x (f j).1 = c (p (f j).2.1) (f j).2.2
  have sub : U.filter (fun x => r ≤ count c p i x) ⊆ A.biUnion B := by
    intro x hx
    obtain ⟨hU, hr⟩ := mem_filter.mp hx
    let L := marks (fun a => c (Function.update p i x a)) i
    have hL : r ≤ L.card := hr
    let u := L.orderEmbOfCardLe hL
    have hs (j : Fin r) : ∃ b : Fin t × Fin k, c x (u j) = c (p b.1) b.2 := by
      obtain ⟨a,ha,q,hq⟩ := mem_marks.mp (L.orderEmbOfCardLe_mem hL j)
      rw [Function.update_self, Function.update_of_ne ha.ne] at hq
      exact ⟨(a,q), hq.symm⟩
    choose b hb using hs
    exact mem_biUnion.mpr ⟨fun j => (u j,b j), mem_filter.mpr ⟨mem_univ _,u.strictMono⟩,
      mem_filter.mpr ⟨hU,hb⟩⟩
  have hf (f : F) (hA : f ∈ A) : ((B f).card : ℝ) ≤ C := by
    apply h _ (filter_subset _ _) _ (mem_filter.mp hA).2
    intro x hx y hy j
    exact ((mem_filter.mp hx).2 j).trans ((mem_filter.mp hy).2 j).symm
  have hall := (card_le_card sub).trans (card_biUnion_le (s := A) (t := B))
  calc
    _ ≤ ∑ f ∈ A, ((B f).card : ℝ) := by exact_mod_cast hall
    _ ≤ ∑ _ ∈ A, C := sum_le_sum hf
    _ = (A.card : ℝ) * C := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((k : ℝ) * (t*k)) ^ r * C := by
      apply mul_le_mul_of_nonneg_right _ hc
      have hcard := A.card_le_univ
      simp only [F,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] at hcard
      exact_mod_cast hcard

/-- The two relevant pair conditions are combined before charging
matrix classes. -/
theorem either_pair {c : Fin d → Fin k → V} {b : Fin d → Fin k → Q}
    {U : Finset (Fin d)} {C : ℝ} (hc : 0 ≤ C)
    (h : Fibers 2 c U C) (g : Fibers 2 b U C) (p : Draw t (Fin d)) (i : Fin t) :
    ((U.filter (fun x => 2 ≤ count c p i x ∨ 2 ≤ count b p i x)).card : ℝ) ≤
      2 * ((k : ℝ) * (t*k)) ^ 2 * C := by
  let A := U.filter (fun x => 2 ≤ count c p i x)
  let B := U.filter (fun x => 2 ≤ count b p i x)
  have he : U.filter (fun x => 2 ≤ count c p i x ∨ 2 ≤ count b p i x) = A ∪ B := by
    ext x
    simp only [A, B, mem_union, mem_filter, and_or_left]
  rw [he]
  calc
    _ ≤ (A.card : ℝ) + B.card := by exact_mod_cast card_union_le A B
    _ ≤ _ := by
      rw [show 2 * ((k : ℝ) * (t*k)) ^ 2 * C =
        ((k : ℝ) * (t*k)) ^ 2 * C + ((k : ℝ) * (t*k)) ^ 2 * C by ring]
      exact add_le_add (matches_bound hc h p i) (matches_bound hc g p i)

#print axioms matches_bound
#print axioms either_pair

end Incidence
