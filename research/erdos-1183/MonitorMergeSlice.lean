import MonitorListsStage
import StageRawRates

/-!
# The three kinds of monitor rows at a fixed scale

This is the input data for one conditional stage and one scale.
The four-site bound is shared by the two kinds of individual rows.
If the same test occurs in different kinds, their incidences are
counted separately. A geometric block is specified before any
raw signs are chosen.
-/

set_option autoImplicit false
open Finset MonitorLists StageRaw
open scoped Classical
noncomputable section

namespace MonitorMerge

variable {V β : Type}

/-- All sites of a test lie in one block for this scale. -/
def Local (p : ℝ → V → β) (m : ℕ) (r : Test V) : Prop :=
  ∀ u ∈ r.sites, ∀ v ∈ r.sites,
    p (2 * (m:ℝ) ^ (1.001:ℝ)) u = p (2 * (m:ℝ) ^ (1.001:ℝ)) v

variable [LinearOrder V]

structure RowSlice (p : ℝ → V → β) (j m : ℕ) (C : ℝ) where
  ordinary : Finset (Test V)
  sheets : Finset (Test V)
  light : Finset (Test V)
  nonempty : ∀ r ∈ ordinary ∪ sheets ∪ light, r.sites.Nonempty
  block : ∀ r ∈ ordinary ∪ sheets ∪ light, Local p m r
  small : ∀ r ∈ ordinary ∪ light, r.sites.card ≤ m
  big : ∀ r ∈ sheets, (r.sites.card : ℝ) ≤ C * (m:ℝ)^3
  separated : ∀ r ∈ ordinary ∪ sheets, SeparatedAt p (2^j) m r.sites
  four : ∀ Q : Finset V, Q.card = 4 →
    ((ordinary.filter fun r => Q ⊆ r.sites).card : ℝ) +
      ((light.filter fun r => Q ⊆ r.sites).card : ℝ) ≤ Real.exp (C * (m:ℝ)^(0.3:ℝ))
  cost : ∀ v, (∑ r ∈ ordinary with v ∈ r.sites, 1 / r.cap) ≤ allowance m
  adjusted : ∀ v, (∑ r ∈ light with v ∈ r.sites,
    (2:ℝ) ^ (gamma j * r.sites.card) / r.cap) ≤ allowance m
  lists : ∀ v, (∑ r ∈ sheets with v ∈ r.sites, 1 / r.cap) ≤
    (2:ℝ)^(-((m:ℝ) ^ (2.9:ℝ)))

end MonitorMerge
