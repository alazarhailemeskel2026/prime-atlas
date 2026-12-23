import MonitorListsStage
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Aggregating finite sets of tests

Repeated presentations of the same test can be identified. Empty
supports can be removed without changing the set of passing outputs.
The upper estimates allow overlaps, both before and after identification.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace MonitorLists

variable {ι κ V : Type}

theorem cost_image {s : Finset ι} {f : ι → κ} (c : κ → ℝ) (h : ∀ y, 0 ≤ c y) :
    (∑ y ∈ s.image f, c y) ≤ ∑ i ∈ s, c (f i) :=
  sum_image_le_of_nonneg (fun y _ => h y)

theorem cost_union {s : Finset ι} {T : ι → Finset κ}
    (c : κ → ℝ) (h : ∀ y, 0 ≤ c y) :
    (∑ y ∈ s.biUnion T, c y) ≤ ∑ i ∈ s, ∑ y ∈ T i, c y := by
  let U : Finset (Σ _i : ι, κ) := s.sigma T
  have he : s.biUnion T = U.image (fun x => x.2) := by
    ext y
    simp [U]
  rw [he, sum_sigma' s T (fun _ y => c y)]
  exact cost_image _ h

def live (S : Finset (Test V)) := S.filter fun r => r.sites.Nonempty

theorem live_iff {r : Test V} {S : Finset (Test V)} :
    r ∈ live S ↔ r ∈ S ∧ r.sites.Nonempty := mem_filter

def PassAll (S : Finset (Test V)) (z : V → Option Bool) :=
  ∀ r ∈ S, r.Pass z

theorem pass_live {z : V → Option Bool} {S : Finset (Test V)} :
    PassAll (live S) z ↔ PassAll S z := by
  constructor
  · intro h r hr
    rcases r.sites.eq_empty_or_nonempty with he|he
    · intro b
      simpa [he] using r.initial
    · exact h r (live_iff.mpr ⟨hr,he⟩)
  exact fun h r hr => h r (live_iff.mp hr).1

def fee (r : Test V) := 1 / r.cap

theorem fee_nonneg (r : Test V) : 0 ≤ fee r :=
  div_nonneg zero_le_one ((by norm_num : (0:ℝ) ≤ 1).trans r.initial)

theorem union_filter {s : Finset ι} {T : ι → Finset κ} (p : κ → Prop) :
    ((s.biUnion T).filter p) = s.biUnion (fun i => (T i).filter p) := by
  ext y
  simp [← and_assoc, exists_and_right]

theorem sum_live {S : Finset (Test V)} (c : Test V → ℝ) (hc : ∀ r, 0 ≤ c r)
    (p : Test V → Prop) :
    (∑ r ∈ live S with p r, c r) ≤ ∑ r ∈ S with p r, c r := by
  apply sum_le_sum_of_subset_of_nonneg
  · exact filter_subset_filter _ (filter_subset _ _)
  exact fun r _ _ => hc r

#print axioms cost_union
#print axioms pass_live
end MonitorLists
