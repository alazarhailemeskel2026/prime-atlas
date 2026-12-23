import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Projecting finite families of records

Projection replaces the entries outside the selected coordinates by
a default value. This keeps all projections in the same type and
permits deletion of one more coordinate by a fixed map. The terminal
count uses only the individual coordinate range bounds.
-/

set_option autoImplicit false
namespace ShortFactor
namespace Rows
open Finset
open scoped Classical
noncomputable section

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β] [Inhabited β] {i : ι} {S : Finset ι}
variable {A F : Finset (ι → β)} {x y : ι → β}

def mask (S : Finset ι) (x : ι → β) : ι → β := fun j => if j ∈ S then x j else default
def drop (i : ι) (x : ι → β) : ι → β := fun j => if j = i then default else x j
def rows (A : Finset (ι → β)) (S : Finset ι) : Finset (ι → β) := A.image (mask S)
def fiber (F : Finset (ι → β)) (i : ι) (x : ι → β) : Finset (ι → β) :=
  F.filter fun y => drop i y = drop i x

omit [Fintype ι] [DecidableEq β] in
theorem mask_at (hi : i ∈ S) : mask S x i = x i := if_pos hi

omit [Fintype ι] [DecidableEq β] in
theorem drop_mask (S : Finset ι) (i : ι) (x : ι → β) :
    drop i (mask S x) = mask (S.erase i) x := by
  funext j
  by_cases h : j = i <;> simp [drop,mask,h]

theorem drop_rows (A : Finset (ι → β)) (S : Finset ι) (i : ι) :
    (rows A S).image (drop i) = rows A (S.erase i) := by
  rw [rows,rows,image_image]
  simp only [Function.comp_def,drop_mask]

theorem all_rows (A : Finset (ι → β)) : rows A univ = A := by
  have he : (mask univ : (ι → β) → ι → β) = id := by
    funext x i
    exact mask_at (mem_univ _)
  rw [rows,he,image_id]

omit [Fintype ι] [DecidableEq β] in
theorem agree {j : ι} (hne : j ≠ i) (he : drop i x = drop i y) : x j = y j := by
  simpa only [drop,if_neg hne] using congrFun he j

omit [Fintype ι] [DecidableEq β] in
theorem recover (he : drop i x = drop i y) (hi : x i = y i) : x = y := by
  funext j
  by_cases h : j = i
  · rwa [h]
  exact agree h he

theorem mem_fiber : y ∈ fiber F i x ↔ y ∈ F ∧ drop i y = drop i x := mem_filter

theorem self (hx : x ∈ F) (i : ι) : x ∈ fiber F i x := mem_fiber.mpr ⟨hx,rfl⟩

theorem fiber_card (F : Finset (ι → β)) (i : ι) (x : ι → β) :
    ((fiber F i x).image (fun y => y i)).card = (fiber F i x).card := by
  apply card_image_of_injOn
  intro a ha b hb he
  exact recover ((mem_fiber.mp ha).2.trans (mem_fiber.mp hb).2.symm) he

/-- Product bound on the number of projected records. -/
theorem base {N : ℕ} (h : ∀ i : ι, (A.image (fun x => x i)).card ≤ N)
    (S : Finset ι) : (rows A S).card ≤ N ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : rows A ∅ ⊆ {fun _ => default} := by
      intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      apply mem_singleton.mpr
      funext j
      simp [mask]
    simpa using card_le_card h0
  | @insert i S hi ih =>
    have hc : (rows A (insert i S)).card ≤
        ((A.image (fun x => x i)) ×ˢ rows A S).card := by
      apply card_le_card_of_injOn (fun x => (x i, drop i x))
      · intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        apply mem_product.mpr
        constructor
        · change mask (insert i S) x i ∈ A.image (fun y => y i)
          rw [mask_at (mem_insert_self _ _)]
          exact mem_image_of_mem _ hx
        · change drop i (mask (insert i S) x) ∈ rows A S
          rw [drop_mask,erase_insert hi]
          exact mem_image_of_mem _ hx
      · intro x _ y _ he
        exact recover (congrArg Prod.snd he) (congrArg Prod.fst he)
    rw [card_insert_of_notMem hi, pow_succ']
    rw [card_product] at hc
    exact hc.trans (Nat.mul_le_mul (h i) ih)

#print axioms base
end
end Rows
end ShortFactor
