import DCBase

/-!
Build a small correction poset by reading a positive integer in base two.
The new point is isolated for a doubling and greatest for an increment.
-/

namespace DC
namespace Binary

variable {P : Type} (r : P → P → Prop)

/-- Adjoin one point, represented by `none`. -/
private def extend (top : Prop) : Option P → Option P → Prop
  | none, none => True
  | none, some _ => False
  | some _, none => top
  | some x, some y => r x y

private theorem valid (top : Prop) (h : OrderOK r) : OrderOK (extend r top) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | x)
    · exact trivial
    · exact h.1 x
  · rintro (_ | x) (_ | y) (_ | z) <;> simp only [extend] <;>
      first | exact h.2.1 _ _ _ | tauto
  · rintro (_ | x) (_ | y) <;> simp only [extend, Option.some.injEq] <;>
      first | exact h.2.2 _ _ | tauto

private abbrev Family (top : Prop) := {s : Set (Option P) // Down (extend r top) s}

/-- A freely chosen state for the new point leaves all old ideals possible. -/
private theorem free (top q : Prop) (h : top → ¬q) :
    Nat.card {s : Family r top // (none ∈ s.1 ↔ q)} = ideals r := by
  let liftSet (s : Set P) : Set (Option P) := fun o =>
    match o with
    | none => q
    | some x => x ∈ s
  apply Nat.card_congr
  refine {
    toFun := fun s => ⟨{x | some x ∈ s.1.1}, fun x y hxy hy =>
      s.1.2 (some x) (some y) hxy hy⟩
    invFun := fun s => ⟨⟨liftSet s.1, ?_⟩, Iff.rfl⟩
    left_inv := ?_
    right_inv := ?_ }
  · rintro (_ | x) (_ | y) hxy hy
    · exact hy
    · exact False.elim hxy
    · exact False.elim (h hxy hy)
    · exact s.2 x y hxy hy
  · intro a
    apply Subtype.ext
    apply Subtype.ext
    apply Set.ext
    rintro (_ | x)
    · exact a.2.symm
    · exact Iff.rfl
  · intro a
    rfl

private theorem split [Fintype P] (top : Prop) :
    ideals (extend r top) = Nat.card {s : Family r top // none ∈ s.1} + ideals r := by
  classical
  have h := free r top False (fun _ => id)
  simp only [iff_false] at h
  have e := Equiv.sumCompl (fun s : Family r top => none ∈ s.1)
  have he := Nat.card_congr e.symm
  rw [Nat.card_sum, h] at he
  exact he

private theorem twice [Fintype P] : ideals (extend r False) = 2 * ideals r := by
  have h := free r False True (fun f => False.elim f)
  simp only [iff_true] at h
  rw [split, h, two_mul]

private theorem increment [Fintype P] : ideals (extend r True) = ideals r + 1 := by
  have h : Nat.card {s : Family r True // none ∈ s.1} = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨⟨Set.univ, fun _ _ _ _ => trivial⟩, trivial⟩, ?_⟩
    intro s
    apply Subtype.ext
    apply Subtype.ext
    apply Set.eq_univ_of_forall
    rintro (_ | x)
    · exact s.2
    · exact s.1.2 (some x) none trivial s.2
  rw [split, h, add_comm]

private theorem push {k n : ℕ} (a : HasOrder k n) (top : Prop) [Decidable top] :
    HasOrder (if top then k+1 else 2*k) (n+1) := by
  rcases a with ⟨P, inst, r, hr, he, hn⟩
  refine ⟨Option P, inferInstance, extend r top, valid r top hr, ?_, ?_⟩
  · by_cases h : top
    · rw [if_pos h, show top = True from propext (iff_true_intro h), increment, he]
    · rw [if_neg h, show top = False from propext (iff_false_intro h), twice, he]
  · simp only [Nat.card_eq_fintype_card, Fintype.card_option] at hn ⊢
    exact Nat.succ_le_succ hn

private theorem one (n : ℕ) : HasOrder 1 n := by
  refine ⟨Empty, inferInstance, Eq, ⟨fun _ => rfl, fun _ _ _ => Eq.trans, fun _ _ h _ => h⟩,
    ?_, ?_⟩
  · apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨Set.univ, fun _ _ _ _ => trivial⟩, ?_⟩
    intro s
    apply Subtype.ext
    exact Set.eq_univ_of_forall (fun x => nomatch x)
  · simp [Nat.card_eq_fintype_card]

end Binary
open Binary

/-- Any positive integer of size at most 2^h occurs as the number of ideals
of a finite partial order on at most 2h elements. -/
theorem binary (h k : ℕ) (hp : 1 ≤ k) (hk : k ≤ 2^h) : HasOrder k (2*h) := by
  induction h generalizing k with
  | zero =>
    rw [pow_zero] at hk
    rw [show k = 1 by omega]
    exact one _
  | succ h ih =>
    by_cases h1 : k = 1
    · rw [h1]
      exact one _
    rw [pow_succ] at hk
    have ev : HasOrder (2*(k/2)) (2*h+1) := push (ih (k/2) (by omega) (by omega)) False
    by_cases he : k = 2*(k/2)
    · rcases ev with ⟨P, inst, r, hr, hc, hn⟩
      exact ⟨P, inst, r, hr, hc.trans he.symm, by omega⟩
    · have od : HasOrder (2*(k/2)+1) (2*h+1+1) := push ev True
      rw [show 2 * (k / 2) + 1 = k by omega, show 2*h+1+1 = 2*(h+1) by omega] at od
      exact od

end DC

