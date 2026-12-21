import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Fin

/-! Finite orders, inclusion-maximal independent sets, and the square array. -/
namespace DC
noncomputable section
open scoped Classical

def OrderOK {P : Type} (r : P → P → Prop) : Prop :=
  (∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧ (∀ x y, r x y → r y x → x = y)

def Down {P : Type} (r : P → P → Prop) (s : Set P) : Prop :=
  ∀ x y, r x y → y ∈ s → x ∈ s

noncomputable def ideals {P : Type} (r : P → P → Prop) : ℕ :=
  Nat.card {s : Set P // Down r s}

def HasOrder (k n : ℕ) : Prop :=
  ∃ P : Type, ∃ _ : Fintype P, ∃ r : P → P → Prop, OrderOK r ∧ ideals r = k ∧ Nat.card P ≤ n

def Independent {L R : Type} (e : L → R → Prop) (s : Set L × Set R) : Prop :=
  ∀ x ∈ s.1, ∀ y ∈ s.2, ¬e x y

def MaxInd {L R : Type} (e : L → R → Prop) (s : Set L × Set R) : Prop :=
  Independent e s ∧ ∀ t, Independent e t → s.1 ⊆ t.1 → s.2 ⊆ t.2 → t = s

noncomputable def mis {L R : Type} (e : L → R → Prop) : ℕ :=
  Nat.card {s : Set L × Set R // MaxInd e s}

def HasGraph (k n : ℕ) : Prop :=
  ∃ L R : Type, ∃ _ : Fintype L, ∃ _ : Fintype R, ∃ e : L → R → Prop,
    mis e = k ∧ Nat.card L + Nat.card R ≤ n

abbrev Bits (W : ℕ) := Fin W → Fin W → Bool
abbrev Ctrl (W : ℕ) := Fin W × Bool

/-- The lower entries are omitted from the ideal. Upper entries belong to it. -/
@[ext] structure Choice (W : ℕ) where
  labels : Set (Fin W)
  ctrl : Set (Ctrl W)
  base : Set (Fin (W*W))
  pref : Set (Fin W)
  priv : Set (Fin W)
  data : Set (Fin W)

def tupleEquiv (W : ℕ) : (Set (Fin W) × Set (Ctrl W) × Set (Fin (W*W)) ×
    Set (Fin W) × Set (Fin W) × Set (Fin W)) ≃ Choice W where
  toFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2⟩
  invFun s := (s.labels,s.ctrl,s.base,s.pref,s.priv,s.data)
  left_inv _ := rfl
  right_inv _ := rfl

instance (W : ℕ) : Fintype (Choice W) := Fintype.ofEquiv _ (tupleEquiv W)

def OK {W : ℕ} (δ : Bits W) (s : Choice W) : Prop :=
  (∀ b ∈ s.base, ∀ t ∈ s.labels, b.val < W * t.val) ∧
  (∀ i ∈ s.pref, ∀ u ∈ s.ctrl, i.val < u.1.val) ∧
  (∀ i ∈ s.priv, ∀ u ∈ s.ctrl, u = (i,true)) ∧
  (∀ t ∈ s.data, ∀ x ∈ s.labels, x = t) ∧
  (∀ t ∈ s.data, ∀ u ∈ s.ctrl, u.2 = δ t u.1)

noncomputable def count {W : ℕ} (δ : Bits W) : ℕ :=
  Nat.card {s : Choice W // OK δ s}

def val {W : ℕ} (δ : Bits W) : ℕ :=
  ∑ t : Fin W, ∑ j : Fin W, if δ t j then 2^(W*t.val+j.val) else 0

end
end DC

