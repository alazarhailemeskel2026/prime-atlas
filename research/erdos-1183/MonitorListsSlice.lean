import MonitorListsBatch
import MonitorMergeFamily
import MonitorExpFour

/-!
# From charged records to one scale of the stage budget

All monitor lists are chosen before the raw signs of the stage.
Every ordinary or list test comes with pointwise guarantees for both
orientations. The same row slice also includes the unrestricted rows on
the light positions of internal segments.
-/

set_option autoImplicit false
open Finset MonitorMerge MonitorExp
open scoped Classical
noncomputable section
namespace MonitorLists

variable {V δ α : Type} [LinearOrder V] {p : ℝ → V → δ} {j m : ℕ} {C : ℝ}

namespace Collection
variable (D : Collection p j m C)

def slice (hC : 1 ≤ C) (he : Bounds C m)
    (F : LightFamily α V) (hf : F.Bounds p m C) : RowSlice p j m (4*C) where
  ordinary := D.ordinary
  sheets := D.sheets
  light := F.light j m
  nonempty r hr := by
    rcases mem_union.mp hr with ho|hl
    · obtain ⟨B,_,hb⟩ := D.joint ho
      exact B.nonempty r hb
    · exact LightFamily.nonempty hl
  block r hr := by
    rcases mem_union.mp hr with ho|hl
    · obtain ⟨B,_,hb⟩ := D.joint ho
      exact B.block r hb
    · exact LightFamily.local_test hf hl
  small r hr := by
    rcases mem_union.mp hr with ho|hl
    · obtain ⟨B,_,hb⟩ := mem_biUnion.mp ho
      exact B.small r hb
    · exact LightFamily.small hf hl
  big r hr := by
    obtain ⟨B,_,hb⟩ := mem_biUnion.mp hr
    have h : (r.sites.card : ℝ) ≤ (m:ℝ)^3 := by exact_mod_cast B.big r hb
    exact h.trans (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 4*C))
  separated r hr := by
    obtain ⟨B,_,hb⟩ := D.joint hr
    exact B.separated r hb
  four Q hQ := by
    have h := (add_le_add (D.four Q hQ) (F.four hf j Q hQ)).trans
      (MonitorExp.four_large hC he.one)
    rw [show (0.30:ℝ) = 0.3 by norm_num] at h
    refine le_trans (le_of_eq ?_) h
    congr 4
  cost v := by
    refine le_trans (le_of_eq ?_) (D.cost he v)
    congr 3
  adjusted := F.adjusted hf he j
  lists v := by
    refine le_trans (le_of_eq ?_) (D.lists he v)
    congr 3

/-- The slice includes all the requested tests. Any assignment that
passes the rows meets each prescribed goal at once. -/
theorem all_rows {ι : Type} (U : Finset ι) (hU : (U.card : ℝ) ≤ classCount C m)
    (ok : ι → (V → Option Bool) → Prop)
    (one : ∀ i ∈ U, ∃ B : Batch p j m C, ∀ z, B.Pass z → ok i z)
    (hC : 1 ≤ C) (he : Bounds C m) (F : LightFamily α V) (hf : F.Bounds p m C) :
    ∃ R : RowSlice p j m (4*C), R.light = F.light j m ∧
      ∀ z, PassAll R.ordinary z → PassAll R.sheets z → ∀ i ∈ U, ok i z := by
  obtain ⟨B,h⟩ := collect U hU ok one
  exact ⟨B.slice hC he F hf,rfl,h⟩

#print axioms all_rows
end Collection
end MonitorLists
