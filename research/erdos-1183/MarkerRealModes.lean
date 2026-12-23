import MarkerRealCosts
import MatrixLabelMark

/-!
# The four local requests used in a slow record

An index can cost a full letter pair (one free slope), the bin term
alone (a second prescribed position), no principal term (a repeated
pair), or the slope term alone (a marked class through a nonomitted
anchor). In all cases the observed record retains the entire marked
class. Classes use a common natural-valued alphabet at every length.
-/

set_option autoImplicit false
open Finset Real GeoLabel MatrixLabel
open scoped Classical
noncomputable section
namespace MarkerReal

abbrev Flag := Option (Option ℕ)
abbrev Code := ℕ → Flag

variable {k : ℕ}

def forgetFin : MatrixLabel.Class k → Flag := Option.map (Option.map Fin.val)

def readFlag {σ : Type} (S : MatrixLabel.Scale) (T k : ℕ)
    (x h : σ → ℤ) : Flag := forgetFin (S.mark T k x h)

/-- A single early scale. -/
inductive Mode
  | free
  | pair
  | same
  | marked

def Mode.charge (q : Mode) (s : ℕ) (S : MatrixLabel.Scale) : ℝ :=
  match q with
  | .free => Charge.Q s S + Charge.F s S
  | .pair => Charge.F s S
  | .same => 0
  | .marked => Charge.Q s S

/-- The rule assigning a mode at each scale. -/
inductive Request
  | one
  | two
  | high (u : ℝ)
  | fixed (code : Code)

def Request.rule (R : Request) (l : ℕ) : Mode :=
  match R with
  | .one => .free
  | .two => .pair
  | .high u => if (l:ℝ)^4 ≤ u then .free else .same
  | .fixed f => if f l = none then .free else .marked

variable {α β : Type} {P : α → Prop} {f : α → β}

def Constant (P : α → Prop) (f : α → β) : Prop :=
  ∀ a, P a → ∀ b, P b → f a = f b

theorem Constant.post {γ : Type} (h : Constant P f) (g : β → γ) :
    Constant P (fun a => g (f a)) :=
  fun a ha b hb => congrArg g (h a ha b hb)

def Mode.Requires (q : Mode) (P : α → Prop) (v : α → Fin k → β)
    (φ : α → Flag) (z i j : Fin k) : Prop :=
  match q with
  | .free => True
  | .pair => Constant P (fun a => v a i) ∧ Constant P (fun a => v a j)
  | .same => ∀ a, P a → v a i = v a j
  | .marked => ∀ a, P a → φ a ≠ none ∧ φ a ≠ some (some z.val)

theorem Mode.transfer (q : Mode) {v v' : α → Fin k → β} {φ φ' : α → Flag} {z i j : Fin k}
    (h : q.Requires P v φ z i j)
    (hv : ∀ a, P a → ∀ l, v a l = v' a l)
    (hf : ∀ a, P a → φ a = φ' a) : q.Requires P v' φ' z i j := by
  cases q with
  | free => exact trivial
  | pair =>
    change Constant P _ ∧ Constant P _ at h
    constructor
    · intro a ha b hb
      exact (hv a ha i).symm.trans ((h.1 a ha b hb).trans (hv b hb i))
    · intro a ha b hb
      exact (hv a ha j).symm.trans ((h.2 a ha b hb).trans (hv b hb j))
  | same =>
    intro a ha
    exact (hv a ha i).symm.trans ((h a ha).trans (hv a ha j))
  | marked =>
    intro a ha
    rw [← hf a ha]
    exact h a ha

theorem bits_empty (h : ¬ ∃ a, P a) (f : α → β) (r : ℝ) : Bits P f r :=
  ⟨0,⟨∅,by simp,fun a ha => (h ⟨a,ha⟩).elim⟩,by rw [Nat.cast_zero]; exact rpow_nonneg (by norm_num) _⟩

#print axioms Mode.transfer

end MarkerReal
end