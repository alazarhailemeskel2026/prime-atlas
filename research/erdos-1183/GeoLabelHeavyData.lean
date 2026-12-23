import GeoLabelAux
import GeoLabelReading
import ForcedWordBalance

/-!
# Observations for the heavy-site incidence estimate

A slow key is required only to determine the geometric observations.
The high-coordinate hypotheses say precisely what is needed of the
norm and auxiliary tails. The selected record retains the positions
of heavy letters and all their enlarged values.
-/

set_option autoImplicit false

namespace GeoLabel

open ForcedWord Finset
open scoped Classical

noncomputable section

variable {β : Type} (slow : ℕ → β) (j₀ : ℕ) (F : Aux β)

def Refines : Prop :=
  ∀ n r, slow n = slow r → ∀ j ≥ j₀,
    reading (index j) n 0 0 = reading (index j) r 0 0

def TailFixed (m k x d : ℕ) : Prop :=
  (∀ j ≥ j₀, (m:ℝ)^(1.001:ℝ) < index j →
    ∀ z < k, sphere (index j) (x+z*d) = sphere (index j) x) ∧
  (∀ j ≥ F.first, (m:ℝ)^(1.001:ℝ) < ((2^j:ℕ):ℝ) →
    ∀ z < k, F.label slow j (x+z*d) = F.label slow j x)

def Gap (D : ℝ) (m k x d : ℕ) : Prop :=
  ∃ i l : ℕ, i < l ∧ l < k ∧ ((l-i:ℕ):ℝ) ≤ D * (m:ℝ)^(0.96:ℝ) ∧
    slow (x+i*d) = slow (x+l*d)

def HeavyCard (T : ℝ) (m k x d : ℕ) : Prop :=
  (((heavy slow m x d k).image (fun i => slow (x+i*d))).card:ℝ) ≤
    T * (m:ℝ)^(0.96:ℝ)

abbrev Enlarged (β : Type) (j₀ : ℕ) :=
  β × (∀ j, j₀ ≤ j → ℕ) × (ℕ → ℕ)

def selected (m k : ℕ) (a : ℕ × ℕ) :=
  let J := heavy slow m a.1 a.2 k
  (J, fun i : Fin k =>
    if i.val ∈ J then some (extend slow j₀ F (a.1 + i.val*a.2)) else none)

/-- The scale-uniform form of the fixed slow-word estimate. -/
def HeavyEstimate (T D ε : ℝ) (m : ℕ) : Prop :=
  ∀ {β : Type} (slow : ℕ → β) (j₀ : ℕ) (F : Aux β) (k : ℕ) (P : ℕ × ℕ → Prop),
    (∀ j ≥ j₀, Large (index j)) → Refines slow j₀ → (k:ℝ) ≤ T*m →
    (∀ a, P a → ∀ b, P b → ∀ i < k, slow (a.1 + i*a.2) = slow (b.1 + i*b.2)) →
    (∀ a, P a → TailFixed slow j₀ F m k a.1 a.2) →
    (∀ a, P a → Gap slow D m k a.1 a.2) →
    (∀ a, P a → HeavyCard slow T m k a.1 a.2) →
    ∀ v : Enlarged β j₀, (∀ a, P a → ∃ i < k, extend slow j₀ F (a.1 + i*a.2) = v) →
    Bits P (selected slow j₀ F m k) (ε * m)

end
end GeoLabel
