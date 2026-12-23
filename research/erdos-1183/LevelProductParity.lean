import LevelProductPath

/-!
# Independent alternating additions along a route

Collecting every other addition on a path gives an actual induced
order whose ideal count is the product of those of the additions.
The class which omits the first addition is contained in the part
free relative to the initial persistent set.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

variable {P : Type} [PartialOrder P] {R : List (Finset P)}

/-- Start with the first addition when the Boolean argument is true. -/
def alternate (b : Bool) (R : List (Finset P)) : List (Finset P) :=
  R.foldr (fun X (f : Bool → List (Finset P)) (take : Bool) =>
      if take then X :: f false else f true)
    (fun _ : Bool => []) b

def atoms (R : List (Finset P)) : Finset P :=
  R.foldr (fun X W => X ∪ W) ∅

def factors (R : List (Finset P)) := (R.map J).prod

theorem factors_cons (X : Finset P) (R : List (Finset P)) :
    factors (X :: R) = J X * factors R := by
  simp [factors]

omit [PartialOrder P] in
theorem alternate_cons (b : Bool) (X : Finset P) (R : List (Finset P)) :
    alternate b (X :: R) =
      if b then X :: alternate false R else alternate true R := rfl

omit [PartialOrder P] in
theorem product_alternate (R : List (Finset P)) :
    product R = product (alternate true R) * product (alternate false R) := by
  induction R with
  | nil => rfl
  | cons X R ih =>
    simp only [alternate_cons,if_true,Bool.false_eq_true,if_false,product_cons,ih]
    rw [mul_assoc,mul_comm (product (alternate false R))]

theorem product_le_factors (R : List (Finset P)) : product R ≤ factors R := by
  induction R with
  | nil => exact le_rfl
  | cons X R ih =>
    rw [product_cons,factors_cons]
    exact Nat.mul_le_mul (J_lower X) ih

namespace Route
variable [Fintype P] {c e : Cell P}

theorem alternate_subset (h : Route c e R) :
    atoms (alternate true R) ⊆ e.H \ c.H ∧
    atoms (alternate false R) ⊆ Free e.H c.H := by
  induction h with
  | root => exact ⟨empty_subset _,empty_subset _⟩
  | @step c d e R _ hd tail ih =>
    refine ⟨union_subset ?_ (ih.2.trans ?_),ih.1.trans (hd.later_free tail.inside)⟩
    · intro x hx
      obtain ⟨h₁,h₂⟩ := Cell.mem_added.mp hx
      exact mem_sdiff.mpr ⟨tail.inside.persistent h₁,h₂⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨(mem_Free.mp hx).1,fun h =>
        free_not_mem hx (hd.inside.persistent h)⟩

theorem alternate_count (h : Route c e R) (b : Bool) :
    factors (alternate b R) = J (atoms (alternate b R)) := by
  induction h generalizing b with
  | root c =>
    have h₁ : J (∅ : Finset P) ≤ 1 := by simpa using J_upper (∅ : Finset P)
    exact (le_antisymm h₁ (J_pos _)).symm
  | @step c d e R _ _ tail ih =>
    cases b with
    | false => exact ih true
    | true =>
      have hp : Parallel (c.added d) (atoms (alternate false R)) :=
        (free_apart e.H d.H).mono (fun _ hx => (Cell.mem_added.mp hx).1)
          tail.alternate_subset.2
      change factors (c.added d :: alternate false R) =
        J (c.added d ∪ atoms (alternate false R))
      rw [factors_cons,J_union hp,ih false]

theorem parity (h : Route c e R) (b : Bool) :
    product (alternate b R) ≤ factors (alternate b R) ∧
      factors (alternate b R) ≤ J e.H := by
  refine ⟨product_le_factors _,?_⟩
  rw [h.alternate_count]
  apply J_mono
  cases b with
  | true => exact h.alternate_subset.1.trans sdiff_subset
  | false => exact h.alternate_subset.2.trans (free_subset _ _)

end Route

#print axioms product_alternate
#print axioms Route.alternate_subset
#print axioms Route.alternate_count
#print axioms Route.parity

end LevelProduct
