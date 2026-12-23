import LevelProductSplit

/-!
# Path products for persistent factors

A path records the newly persistent sets in root-to-leaf order. They
are disjoint, and any two nonconsecutive additions are incomparable.
For the product of their sizes plus one we use two induced orders.
The first contains all new persistent atoms. The second contains those
final atoms incomparable to the original persistent set. At a split
the first addition combines freely
with the second induced order of the child. This gives the square of
the final ideal count, hence the eighth-power bound after taking
fourth powers. A separate bound retains the size of the free part.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

variable {P : Type} [Fintype P] [PartialOrder P]
variable {c d e : Cell P} {X Y Z : Finset P} {R : List (Finset P)}

def product (R : List (Finset P)) : ℕ := (R.map (fun I => I.card + 1)).prod
def psi (R : List (Finset P)) : ℕ := (product R)^4
def charge (R : List (Finset P)) : ℝ := 1 / (psi R : ℝ)

section Arithmetic
omit [Fintype P] [PartialOrder P]

theorem product_nil : product ([] : List (Finset P)) = 1 := rfl

theorem product_cons (X : Finset P) (R : List (Finset P)) :
    product (X :: R) = (X.card+1) * product R := by
  simp [product]

theorem product_pos (R : List (Finset P)) : 0 < product R := by
  induction R with
  | nil => exact Nat.zero_lt_one
  | cons X R ih => rw [product_cons]; exact Nat.mul_pos (Nat.succ_pos _) ih

theorem psi_pos (R : List (Finset P)) : 0 < psi R := pow_pos (product_pos _) _

theorem charge_nonneg (R : List (Finset P)) : 0 ≤ charge R :=
  div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem charge_nil : charge ([] : List (Finset P)) = 1 := by
  simp [charge,psi,product_nil]

theorem charge_cons (X : Finset P) (R : List (Finset P)) :
    charge (X :: R) = (1 / ((X.card : ℝ) + 1)^4) * charge R := by
  rw [charge,charge,psi,psi,product_cons,mul_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
    Nat.cast_one,one_div,one_div,one_div,mul_inv]

end Arithmetic

inductive Route : Cell P → Cell P → List (Finset P) → Prop
  | root (c : Cell P) : Route c c []
  | step {c d e : Cell P} {R : List (Finset P)}
      (hn : ¬ c.Terminal) (h : c.Child d) (tail : Route d e R) :
      Route c e (c.added d :: R)

namespace Route

theorem inside (h : Route c e R) : e.Inside c := by
  induction h with
  | root c => exact c.inside_self
  | step _ h _ ih => exact ih.trans h.inside

theorem contains (h : Route c e R) (hx : X ∈ R) : X ⊆ e.H \ c.H := by
  induction h with
  | root c => simp at hx
  | @step c d e R _ hd tail ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · intro x hx
      obtain ⟨hd',hc⟩ := Cell.mem_added.mp hx
      exact mem_sdiff.mpr ⟨tail.inside.persistent hd',hc⟩
    · intro x hx'
      obtain ⟨he, hn⟩ := mem_sdiff.mp (ih hx hx')
      exact mem_sdiff.mpr ⟨he,fun h => hn (hd.inside.persistent h)⟩

theorem cover (h : Route c e R) {x : P} :
    x ∈ e.H \ c.H ↔ ∃ X ∈ R, x ∈ X := by
  refine ⟨?_,fun ⟨_,hx,hy⟩ => h.contains hx hy⟩
  induction h with
  | root c => simp
  | @step c d e R _ hd _ ih =>
    intro hx
    obtain ⟨he,hc⟩ := mem_sdiff.mp hx
    by_cases hxd : x ∈ d.H
    · exact ⟨_,List.mem_cons_self,Cell.mem_added.mpr ⟨hxd,hc⟩⟩
    obtain ⟨X,hX,hx⟩ := ih (mem_sdiff.mpr ⟨he,hxd⟩)
    exact ⟨X,List.mem_cons_of_mem _ hX,hx⟩

theorem disjoint (h : Route c e R) : R.Pairwise Disjoint := by
  induction h with
  | root => exact .nil
  | @step c d e R _ _ tail ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih⟩
    intro X hx
    apply disjoint_left.mpr
    intro x ha hx'
    exact (mem_sdiff.mp (tail.contains hx hx')).2 (Cell.mem_added.mp ha).1

theorem suffix {L : List (Finset P)} (h : Route c e (L ++ R)) : ∃ d, Route d e R := by
  induction L generalizing c with
  | nil => exact ⟨c,h⟩
  | cons X L ih =>
    rw [List.cons_append] at h
    cases h with
    | step _ _ h' => exact ih h'

theorem nonconsecutive {L : List (Finset P)}
    (h : Route c e (L ++ X :: Y :: R)) (hz : Z ∈ R) : Parallel X Z := by
  obtain ⟨d,h'⟩ := h.suffix
  cases h' with
  | @step _ a _ _ _ _ h'' =>
    cases h'' with
    | @step _ b _ _ _ hb ht =>
      apply hb.cross.mono
      · exact fun _ hx => (Cell.mem_added.mp hx).1
      · intro x hx
        obtain ⟨he,hn⟩ := mem_sdiff.mp (ht.contains hz hx)
        exact Cell.mem_Q.mpr ⟨ht.inside.whole_sub (e.H_whole he),hn⟩

/-- The induction uses the child free part to absorb the first new set,
and the parent free part to absorb all later new sets. -/
theorem two_counts (h : Route c e R) :
    product R ≤ J (e.H \ c.H) * J (Free e.H c.H) := by
  induction h with
  | root c => exact Nat.mul_pos (J_pos _) (J_pos _)
  | @step c d e R _ hd tail ih =>
    have ha : c.added d ⊆ d.H := fun _ hx => (Cell.mem_added.mp hx).1
    have h₁ : c.added d ⊆ e.H \ c.H := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := Cell.mem_added.mp hx
      exact mem_sdiff.mpr ⟨tail.inside.persistent h₁,h₂⟩
    have h₂ : Free e.H d.H ⊆ e.H \ c.H :=
      fun _ hx => mem_sdiff.mpr ⟨(mem_Free.mp hx).1,
        fun hc => free_not_mem hx (hd.inside.persistent hc)⟩
    have h₃ := J_mul_le ((free_apart e.H d.H).mono ha Subset.rfl) h₁ h₂
    rw [product_cons]
    calc
      _ ≤ J (c.added d) * (J (e.H \ d.H) * J (Free e.H d.H)) :=
        Nat.mul_le_mul (J_lower _) ih
      _ = (J (c.added d) * J (Free e.H d.H)) * J (e.H \ d.H) := by
        rw [Nat.mul_assoc,Nat.mul_comm (J (Free e.H d.H))]
      _ ≤ _ := Nat.mul_le_mul h₃ (J_mono (hd.later_free tail.inside))

theorem product_bound (h : Route c e R) : product R ≤ J e.H ^ 2 := by
  rw [pow_two]
  exact h.two_counts.trans (Nat.mul_le_mul (J_mono sdiff_subset) (J_mono (free_subset _ _)))

theorem psi_bound (h : Route c e R) : psi R ≤ J e.H ^ 8 := by
  have hp := Nat.pow_le_pow_left h.product_bound 4
  rw [← pow_mul] at hp
  exact hp

theorem exponential (h : Route c e R) : product R ≤ 2^(e.H \ c.H).card := by
  induction h with
  | root c => exact Nat.two_pow_pos _
  | @step c d e R _ hd tail ih =>
    have hsub := hd.inside.persistent
    have hsub' := tail.inside.persistent
    have he : (c.added d).card + (e.H \ d.H).card = (e.H \ c.H).card := by
      have h₁ := card_le_card hsub
      have h₂ := card_le_card hsub'
      rw [Cell.added,card_sdiff_of_subset hsub,card_sdiff_of_subset hsub',
        card_sdiff_of_subset (hsub.trans hsub')]
      omega
    rw [product_cons,← he,pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self ih

theorem first_and_free (h : Route c e R) :
    product R ≤ (e.H.card + 1) * 2^(Free e.H c.H).card := by
  cases h with
  | root c => exact Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  | @step _ d _ R _ hd tail =>
    have hsub : c.added d ⊆ e.H :=
      fun _ hx => tail.inside.persistent (Cell.mem_added.mp hx).1
    rw [product_cons]
    exact Nat.mul_le_mul (Nat.succ_le_succ (card_le_card hsub))
      (tail.exponential.trans (Nat.pow_le_pow_right (by decide)
        (card_le_card (hd.later_free tail.inside))))

end Route

#print axioms Route.cover
#print axioms Route.disjoint
#print axioms Route.nonconsecutive
#print axioms Route.two_counts
#print axioms Route.psi_bound
#print axioms Route.first_and_free

end LevelProduct
