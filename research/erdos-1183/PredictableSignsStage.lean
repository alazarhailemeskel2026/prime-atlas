import PredictableSignsLocal
import StageBudgets

/-!
# Product law for a budgeted plan

For a plan whose traversal is in increasing order, the decision to keep
the raw sign is predictable. When each reversal block is a subtree, the
decision also has the required block symmetry. The product for a row is
identified with its actual ordered gain.

The finite law below gives the two row orientations, an unrestricted
conditional product estimate, exact mean one for separated tests, and
the mixed estimate. Its inputs are the support description and numerical
bounds on the raw constraints, and the placement of blocks in the plan.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PredictableSigns
open StageBudgets

variable {V I ι β : Type}

/-- The amplitude for the selected orientation vanishes off the row. -/
def amplitude (r : Row V ℝ) (s : Bool) (v : V) : ℝ :=
  value ℝ (some s) * (if r.support v then r.coeff v else 0)

theorem amplitude_bounds (r : Row V ℝ) (s : Bool) (v : V) :
    -1 ≤ amplitude r s v ∧ amplitude r s v ≤ 1 := by
  obtain ⟨hl, hu⟩ := r.bounds v
  cases h : r.support v <;> cases s <;> simp [amplitude, value, h] <;> constructor <;> linarith

/-- Interpret deferred signs in the deterministic output format. -/
def output (g : Decision V) (x : Config V) (v : V) : Output V :=
  (v, if g v x then some (x v) else none)

theorem output_value (g : Decision V) (x : Config V) (v : V) :
    value ℝ (output g x v).2 = Z g v x := by
  cases h : g v x <;> cases k : x v <;> simp [output, Z, raw, value, h, k]

/-- A product over distinct sites agrees with the ordered gain. -/
theorem gain_list [DecidableEq V] {u : List V} (hu : u.Nodup)
    (r : Row V ℝ) (s : Bool) (g : Decision V) (x : Config V) :
    r.gain s (u.map (output g x)) = gain g (amplitude r s) u.toFinset x := by
  induction u with
  | nil => simp [Row.gain, gain]
  | cons v u ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hu
    have hm : v ∉ u.toFinset := fun h => hn (List.mem_toFinset.mp h)
    rw [List.map_cons, Row.gain, r.factor_formula, output_value, ih hd]
    simp only [gain, List.toFinset_cons, prod_insert hm]
    rfl

section Ordered

variable [LinearOrder V] (P : Stage V I ℝ) {t : Plan V} {q : V → β}

/-- Both orientations satisfy the prescribed cap, pointwise. -/
theorem plan_caps (ht : t.sites.Pairwise (· < ·)) (x : Config V) :
    ∀ i ∈ P.priority, ∀ s, gain (P.keep t) (amplitude (P.row i) s) t.sites.toFinset x ≤
      (P.row i).cap := by
  intro i hi s
  have h := P.simultaneous_bound x t i hi s
  rw [P.run_from_keep x t ht.nodup] at h
  rw [← gain_list ht.nodup]
  exact h

theorem plan_predictable (ht : t.sites.Pairwise (· < ·)) :
    Predictable (P.keep t) := P.keep_predictable ht

/-- A block is precisely the site list of a subplan. -/
def PlanBlocks (t : Plan V) (q : V → β) : Prop :=
  ∀ v : V, ∃ b : Plan V, b.Inside t ∧ ∀ w, w ∈ b.sites ↔ q w = q v

theorem plan_even (ht : t.sites.Pairwise (· < ·)) (hb : PlanBlocks t q)
    (U : Finset V) : EvenDecision q (P.keep t) U := by
  intro v _ x
  obtain ⟨b, hp, hsites⟩ := hb v
  refine P.keep_reverse hp ht.nodup ((hsites v).mpr rfl) ?_ ?_
  · intro w hw
    exact if_pos ((hsites w).mp hw)
  · intro w hw
    exact if_neg (fun h => hw ((hsites w).mpr h))

/-- Finite signing law for a specific online algorithm. The charges
can be upper bounds on twice the unconditional failure probabilities. -/
theorem plan_law [Fintype V] [LinearOrder β] [DecidableEq ι]
    {F : Finset ι} {bad : ι → Finset (Config V)} {S : ι → Finset V}
    {c : ι → ℝ} {τ : ℝ} {B : ℕ}
    (ht : t.sites.Pairwise (· < ·)) (hp : PlanBlocks t q) (hq : Monotone q)
    (hs : Localized bad F S) (hsym : SymmetricFamily bad F S)
    (hb : WithinBlocks q F S)
    (hc : ∀ i ∈ F, 0 ≤ c i ∧ c i ≤ 1 / 2)
    (hbase : ∀ i ∈ F, 2 * ((bad i).card : ℝ) ≤ c i * Fintype.card (Config V))
    (hsize : ∀ i ∈ F, (S i).card ≤ B)
    (hτ : ∀ v, (∑ i ∈ F with v ∈ S i, c i) ≤ τ)
    (hτ0 : 0 ≤ τ) (hsmall : 1 ≤ 2 * Real.exp (-(2 * τ * B))) :
    let A := avoid bad F
    let g := P.keep t
    A.Nonempty ∧
    (∀ x ∈ A, ∀ i ∈ P.priority, ∀ s,
      gain g (amplitude (P.row i) s) t.sites.toFinset x ≤ (P.row i).cap) ∧
    (∀ (T : Finset V) (a : V → ℝ), (∀ v ∈ T, -1 ≤ a v ∧ a v ≤ 1) →
      mean A (gain g a T) ≤ Real.exp (2 * τ * T.card)) ∧
    (∀ (T : Finset V) (a : V → ℝ), Set.InjOn q T → mean A (gain g a T) = 1) ∧
    (∀ (T U : Finset V) (a : V → ℝ), Isolated q T U →
      (∀ v ∈ T ∪ U, -1 ≤ a v ∧ a v ≤ 1) →
      mean A (gain g a (T ∪ U)) ≤ Real.exp (2 * τ * T.card)) := by
  have h := hs.charges_of_incidence hc hbase hsize hτ hτ0 hsmall
  have ha := h.nonempty (fun i hi => by linarith [(hc i hi).2])
  have hg := plan_predictable P ht
  refine ⟨ha, fun x _ => plan_caps P ht x, ?_, ?_, ?_⟩
  · intro T a hw
    exact tilted_mean hg hs h hc (fun v _ => hτ v) hw
  · intro T a hsep
    exact separated_mean hg hs hsym hb ha hq hsep (plan_even P ht hp T) a
  · intro T U a hsep hw
    exact tilted_mixed hg hs hsym hb hq hsep (plan_even P ht hp U) h hc
      (fun v _ => hτ v) hw

end Ordered

#print axioms plan_caps
#print axioms plan_predictable
#print axioms plan_even
#print axioms plan_law

end PredictableSigns
