import DCBase

/-!
An exact correction by a short auxiliary order.

The correction lies below every point of the two-level array except its
base points. A downset either contains the entire correction, contributing
one of the original choices, or contains a proper downset of the correction
and an arbitrary subset of the base.
-/
namespace DC
namespace Correction

noncomputable section
open scoped Classical
variable {W : ℕ} {Y : Type}

abbrev Low (W : ℕ) := Fin (W*W) ⊕ Fin W ⊕ Fin W ⊕ Fin W
abbrev High (W : ℕ) := Fin W ⊕ Ctrl W
abbrev Points (W : ℕ) (Y : Type) := Y ⊕ Low W ⊕ High W

/-- Whether a lower array point has the whole correction below it. -/
def above : Low W → Prop
  | .inl _ => False
  | .inr _ => True

/-- Strict comparisons across the two levels are the forbidden pairs in OK. -/
def link (δ : Bits W) : Low W → High W → Prop
  | .inl b, .inl t => ¬ b.val < W*t.val
  | .inr (.inl i), .inr u => ¬ i.val < u.1.val
  | .inr (.inr (.inl i)), .inr u => u ≠ (i,true)
  | .inr (.inr (.inr t)), .inl x => x ≠ t
  | .inr (.inr (.inr t)), .inr u => u.2 ≠ δ t u.1
  | _, _ => False

def rel (δ : Bits W) (r : Y → Y → Prop) : Points W Y → Points W Y → Prop
  | .inl y, .inl z => r y z
  | .inl _, .inr (.inl b) => above b
  | .inl _, .inr (.inr _) => True
  | .inr (.inl b), .inr (.inl c) => b = c
  | .inr (.inr u), .inr (.inr v) => u = v
  | .inr (.inl b), .inr (.inr u) => link δ b u
  | _, _ => False

variable (δ : Bits W) (r : Y → Y → Prop)

theorem valid (hr : OrderOK r) : OrderOK (rel δ r) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (x|x|x)
    · exact hr.1 x
    · rfl
    · rfl
  · rintro (x|x|x) (y|y|y) (z|z|z) h₁ h₂ <;>
      simp only [rel] at h₁ h₂ ⊢ <;>
      first
      | exact False.elim h₁
      | exact False.elim h₂
      | exact True.intro
      | exact h₂
      | subst x; exact h₂
      | subst z; exact h₁
      | exact hr.2.1 _ _ _ h₁ h₂
  · rintro (x|x|x) (y|y|y) h₁ h₂ <;>
      simp only [rel] at h₁ h₂ <;>
      first
      | exact False.elim h₁
      | exact False.elim h₂
      | subst x; rfl
      | exact congrArg Sum.inl (hr.2.2 _ _ h₁ h₂)

abbrev Ideals {P : Type} (s : P → P → Prop) := {a : Set P // Down s a}
def full (s : Ideals (rel δ r)) : Prop :=
  ∀ y : Y, Sum.inl y ∈ s.val

/-- Upper choices record membership. Lower choices record nonmembership. -/
def read (s : Set (Points W Y)) : Choice W where
  labels := {t | .inr (.inr (.inl t)) ∈ s}
  ctrl := {u | .inr (.inr (.inr u)) ∈ s}
  base := {b | .inr (.inl (.inl b)) ∉ s}
  pref := {i | .inr (.inl (.inr (.inl i))) ∉ s}
  priv := {i | .inr (.inl (.inr (.inr (.inl i)))) ∉ s}
  data := {t | .inr (.inl (.inr (.inr (.inr t)))) ∉ s}

def extend (s : Choice W) : Set (Points W Y)
  | .inl _ => True
  | .inr (.inl (.inl b)) => b ∉ s.base
  | .inr (.inl (.inr (.inl i))) => i ∉ s.pref
  | .inr (.inl (.inr (.inr (.inl i)))) => i ∉ s.priv
  | .inr (.inl (.inr (.inr (.inr t)))) => t ∉ s.data
  | .inr (.inr (.inl t)) => t ∈ s.labels
  | .inr (.inr (.inr u)) => u ∈ s.ctrl

theorem read_ok (s : Ideals (rel δ r)) : OK δ (read s.val) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b hb t ht
    exact not_not.mp fun h => hb (s.property (.inr (.inl (.inl b)))
      (.inr (.inr (.inl t))) h ht)
  · intro i hi u hu
    exact not_not.mp fun h => hi (s.property (.inr (.inl (.inr (.inl i))))
      (.inr (.inr (.inr u))) h hu)
  · intro i hi u hu
    exact not_not.mp fun h => hi (s.property (.inr (.inl (.inr (.inr (.inl i)))))
      (.inr (.inr (.inr u))) h hu)
  · intro t ht x hx
    exact not_not.mp fun h => ht (s.property (.inr (.inl (.inr (.inr (.inr t)))))
      (.inr (.inr (.inl x))) h hx)
  · intro t ht u hu
    exact not_not.mp fun h => ht (s.property (.inr (.inl (.inr (.inr (.inr t)))))
      (.inr (.inr (.inr u))) h hu)

theorem extend_down {s : Choice W} (hs : OK δ s) :
    Down (rel δ r) (extend s) := by
  rintro (y|b|u) (z|c|v) h hz
  · trivial
  · trivial
  · trivial
  · exact False.elim h
  · change b = c at h
    subst b
    exact hz
  · rcases b with b|i|i|t <;> rcases v with x|u
    · exact fun hb => h (hs.1 b hb x hz)
    · exact False.elim h
    · exact False.elim h
    · exact fun hi => h (hs.2.1 i hi u hz)
    · exact False.elim h
    · exact fun hi => h (hs.2.2.1 i hi u hz)
    · exact fun ht => h (hs.2.2.2.1 t ht x hz)
    · exact fun ht => h (hs.2.2.2.2 t ht u hz)
  · exact False.elim h
  · exact False.elim h
  · change u = v at h
    subst u
    exact hz

def fullEquiv : {s // full δ r s} ≃ {s // OK δ s} where
  toFun s := ⟨read s.val.val, read_ok δ r s.val⟩
  invFun t := ⟨⟨extend t.val, extend_down δ r t.property⟩, fun _ => True.intro⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    apply Set.ext
    rintro (y|(b|i|i|t)|(x|u))
    · exact iff_of_true True.intro (s.property y)
    · exact not_not
    · exact not_not
    · exact not_not
    · exact not_not
    · rfl
    · rfl
  right_inv t := by
    apply Subtype.ext
    apply Choice.ext
    · rfl
    · rfl
    all_goals exact Set.ext fun _ => not_not

def top : Ideals r := ⟨Set.univ, fun _ _ _ _ => Set.mem_univ _⟩
abbrev Proper := {s : Ideals r // s ≠ top r}

def trim (s : Ideals (rel δ r)) : Ideals r :=
  ⟨{y : Y | Sum.inl y ∈ s.val}, fun x y h hy => s.property (.inl x) (.inl y) h hy⟩

theorem trim_proper (s : Ideals (rel δ r)) (hs : ¬ full δ r s) : trim δ r s ≠ top r := by
  intro h
  apply hs
  intro y
  change y ∈ (trim δ r s).val
  rw [h]
  exact Set.mem_univ _

def partialSet (b : Set (Fin (W*W))) (a : Set Y) : Set (Points W Y)
  | .inl y => y ∈ a
  | .inr (.inl (.inl x)) => x ∈ b
  | _ => False

theorem partial_down (b : Set (Fin (W*W))) (a : Ideals r) :
    Down (rel δ r) (partialSet b a.val) := by
  rintro (y|l|u) (z|c|v) h hz
  · exact a.property y z h hz
  · rcases c with b|i
    · exact False.elim h
    · exact False.elim hz
  · exact False.elim hz
  · exact False.elim h
  · change l = c at h
    subst l
    exact hz
  · exact False.elim hz
  · exact False.elim h
  · exact False.elim h
  · exact False.elim hz

theorem partial_not_full (b : Set (Fin (W*W))) (a : Proper r) :
    ¬full δ r ⟨partialSet b a.val.val, partial_down δ r b a.val⟩ := by
  intro h
  apply a.property
  apply Subtype.ext
  exact Set.ext fun y => iff_of_true (h y) (Set.mem_univ y)

def partialEquiv : {s // ¬ full δ r s} ≃ Set (Fin (W*W)) × Proper r where
  toFun s := ( {b | .inr (.inl (.inl b)) ∈ s.val.val},
    ⟨trim δ r s.val,trim_proper δ r s.val s.property⟩ )
  invFun t := ⟨⟨partialSet t.1 t.2.val.val, partial_down δ r t.1 t.2.val⟩,
    partial_not_full δ r t.1 t.2⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    apply Set.ext
    rintro (y|(b|i)|u)
    · rfl
    · rfl
    · exact iff_of_false id fun h => s.property fun y =>
        s.val.property (.inl y) (.inr (.inl (.inr i))) True.intro h
    · exact iff_of_false id fun h => s.property fun y =>
        s.val.property (.inl y) (.inr (.inr u)) True.intro h
  right_inv _ := rfl

theorem proper_card [Fintype Y] {d : ℕ} (h : ideals r = d+1) : Nat.card (Proper r) = d := by
  unfold ideals at h
  rw [Nat.card_eq_fintype_card] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun s : Ideals r => s = top r),
      Fintype.card_subtype_eq]
  exact Nat.sub_eq_of_eq_add h

theorem total [Fintype Y] {d : ℕ} (h : ideals r = d+1) :
    ideals (rel δ r) = count δ + 2^(W*W)*d := by
  unfold ideals count
  rw [← Nat.card_congr (Equiv.sumCompl (full δ r)), Nat.card_sum,
      Nat.card_congr (fullEquiv δ r), Nat.card_congr (partialEquiv δ r),
      Nat.card_prod, proper_card r h]
  simp [Nat.card_eq_fintype_card]

theorem size [Fintype Y] : Nat.card (Points W Y) = W*W + 6*W + Nat.card Y := by
  simp only [Points, Low, High, Ctrl, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

end
end Correction

theorem correct {W d n : ℕ} (δ : Bits W) (h : HasOrder (d+1) n) :
    HasOrder (count δ + 2^(W*W) * d) (W*W+6*W+n) := by
  obtain ⟨Y, fY, r, hr, hd, hn⟩ := h
  exact ⟨Correction.Points W Y, inferInstance, Correction.rel δ r, Correction.valid δ r hr,
    Correction.total δ r hd, (Correction.size).trans_le (Nat.add_le_add_left hn _)⟩

end DC

