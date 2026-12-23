import PredictableSignsWitness

/-!
# Constant coefficients on finite supports

A cap applied by the deterministic signing algorithm is a bound on the
two products of the retained factors over its prescribed sites. Sections
on monitor design may therefore work with products on finite sets. A
deferred site contributes the multiplicative identity.
-/

set_option autoImplicit false
open Finset StageBudgets PredictableSigns
open scoped Classical
noncomputable section

namespace MonitorLists
variable {V I : Type}

/-- The contribution to the product for orientation s. -/
def factor (c : ℝ) (s : Bool) : Option Bool → ℝ
  | none => 1
  | some b => 1 + (if b = s then c else -c)

theorem factor_bounds {c : ℝ} (hc : -1 < c ∧ c < 1) (s : Bool) (b : Option Bool) :
    0 < factor c s b ∧ factor c s b < 2 := by
  cases b with
  | none => norm_num [factor]
  | some b => rw [factor]; split <;> constructor <;> linarith [hc.1,hc.2]

/-- Input data common to both individual and list rows. -/
structure Test (V : Type) where
  sites : Finset V
  cap : ℝ
  initial : 1 ≤ cap
  c : ℝ
  bounds : -1 < c ∧ c < 1

def sample (g : Decision V) (x : Config V) (v : V) : Option Bool :=
  if g v x then some (x v) else none

namespace Test
variable [DecidableEq V] (r : Test V)

def row : Row V ℝ where
  cap := r.cap
  initial := r.initial
  support := fun v => decide (v ∈ r.sites)
  coeff := fun _ => r.c
  bounds := fun _ => r.bounds

@[simp] theorem support_iff (v : V) : r.row.support v = true ↔ v ∈ r.sites := by
  simp [row]

@[simp] theorem support [Fintype V] : rowSupport r.row = r.sites := by
  ext v
  simp [rowSupport]

omit [DecidableEq V] in
theorem cap_pos : 0 < r.cap := lt_of_lt_of_le zero_lt_one r.initial

/-- The output depends on one bit per site and a keep decision. -/
def Pass (z : V → Option Bool) : Prop :=
  ∀ s, (∏ v ∈ r.sites, factor r.c s (z v)) ≤ r.cap

theorem product_eq (g : Decision V) (x : Config V) (s : Bool) {T : Finset V}
    (hT : r.sites ⊆ T) :
    (∏ v ∈ r.sites, factor r.c s (sample g x v)) = gain g (amplitude r.row s) T x := by
  unfold gain
  rw [← prod_subset hT (fun v _ hv => by simp [amplitude, row, hv])]
  refine prod_congr rfl ?_
  intro v hv
  cases h : g v x <;> cases e : x v <;> cases s <;>
    simp [factor, sample, amplitude, row, hv, Z, raw, value, h, e]

end Test

variable [LinearOrder V]

theorem pass_of_plan (P : Stage V I ℝ) {t : Plan V} (ht : t.sites.Pairwise (· < ·))
    (x : Config V) {i : I} (hi : i ∈ P.priority)
    {r : Test V} (hr : P.row i = r.row) (hs : r.sites ⊆ t.sites.toFinset) :
    r.Pass (sample (P.keep t) x) := by
  intro s
  have h := plan_caps P ht x i hi s
  rw [hr, ← r.product_eq _ _ _ hs] at h
  exact h

#print axioms pass_of_plan

end MonitorLists
