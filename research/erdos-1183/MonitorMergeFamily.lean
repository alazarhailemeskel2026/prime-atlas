import MonitorMergeRead
import MonitorListsCollect
import MonitorExpDefs

/-!
# Light tests for a family of eligible site sets

Distinct underlying records can give the same light row. We identify
such rows in the test set and omit empty supports. Each active light
row has coefficient one half. The size-dependent factor in its cap
cancels the size-dependent charge for an unrestricted row.
-/

set_option autoImplicit false
open Finset MonitorLists StageRaw StageLaw
open scoped Classical
noncomputable section

namespace MonitorMerge

structure LightFamily (α V : Type) where
  R : Finset α
  sites : α → Finset V

namespace LightFamily

variable {α V β : Type} [LinearOrder V] (F : LightFamily α V)

structure Bounds (p : ℝ → V → β) (m : ℕ) (C : ℝ) : Prop where
  size : ∀ w ∈ F.R, (F.sites w).card ≤ m
  block : ∀ w ∈ F.R, ∀ u ∈ F.sites w, ∀ v ∈ F.sites w,
    p (2 * (m:ℝ) ^ (1.001:ℝ)) u = p (2 * (m:ℝ) ^ (1.001:ℝ)) v
  one : ∀ v, ((F.R.filter fun w => v ∈ F.sites w).card : ℝ) ≤
    (2:ℝ) ^ (C * (m:ℝ) ^ (0.90:ℝ))
  four : ∀ Q : Finset V, Q.card = 4 →
    ((F.R.filter fun w => Q ⊆ F.sites w).card : ℝ) ≤
      (2:ℝ) ^ (C * (m:ℝ) ^ (0.30:ℝ))

def test (j m : ℕ) (w : α) : Test V where
  sites := F.sites w
  cap := lightCap j m (F.sites w).card
  initial := light_initial _ _ _
  c := 1/2
  bounds := by norm_num

def light (j m : ℕ) : Finset (Test V) := live (F.R.image (F.test j m))

variable {F} {j m : ℕ} {p : ℝ → V → β} {C : ℝ}

omit [LinearOrder V] in
theorem nonempty {r : Test V} (hr : r ∈ F.light j m) : r.sites.Nonempty :=
  (live_iff.mp hr).2

omit [LinearOrder V] in
theorem source {r : Test V} (hr : r ∈ F.light j m) :
    ∃ w ∈ F.R, F.test j m w = r := mem_image.mp (live_iff.mp hr).1

theorem small (H : F.Bounds p m C) {r : Test V} (hr : r ∈ F.light j m) :
    r.sites.card ≤ m := by
  obtain ⟨w,hw,rfl⟩ := source hr
  exact H.size w hw

theorem local_test (H : F.Bounds p m C) {r : Test V} (hr : r ∈ F.light j m) :
    Local p m r := by
  obtain ⟨w,hw,rfl⟩ := source hr
  exact H.block w hw

variable (F)

omit [LinearOrder V] in
theorem matching (j m : ℕ) (A : Finset V → Prop) [DecidablePred A] :
    ((F.light j m).filter fun r => A r.sites) ⊆
      (F.R.filter (fun w => A (F.sites w))).image (F.test j m) := by
  intro r hr
  obtain ⟨hr,hA⟩ := mem_filter.mp hr
  obtain ⟨w,hw,rfl⟩ := source hr
  exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,hA⟩,rfl⟩

theorem four (H : F.Bounds p m C) (j : ℕ) (Q : Finset V) (hQ : Q.card = 4) :
    (((F.light j m).filter fun r => Q ⊆ r.sites).card : ℝ) ≤
      (2:ℝ) ^ (C * (m:ℝ) ^ (0.30:ℝ)) :=
  le_trans (Nat.cast_le.mpr ((card_le_card
    (F.matching j m (fun T => Q ⊆ T))).trans card_image_le)) (H.four Q hQ)

def bill (j : ℕ) (r : Test V) := (2:ℝ) ^ (gamma j * r.sites.card) / r.cap

omit [LinearOrder V] in
theorem bill_nonneg (j : ℕ) (r : Test V) : 0 ≤ bill j r :=
  div_nonneg (by positivity) r.cap_pos.le

omit [LinearOrder V] in
theorem bill_test (j m : ℕ) (w : α) :
    bill j (F.test j m w) = 1 / (2:ℝ)^((m:ℝ)^(0.94:ℝ)) := by
  change (2:ℝ) ^ (gamma j * (F.sites w).card) /
    (2:ℝ) ^ ((m:ℝ)^(0.94:ℝ) + gamma j * (F.sites w).card) = _
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  have hp : 0 < (2:ℝ) ^ (gamma j * (F.sites w).card) := by positivity
  field_simp

theorem adjusted (H : F.Bounds p m C) (he : MonitorExp.Bounds C m) (j : ℕ) (v : V) :
    (∑ r ∈ F.light j m with v ∈ r.sites,
      (2:ℝ) ^ (gamma j * r.sites.card) / r.cap) ≤ allowance m := by
  let T := F.R.filter fun w => v ∈ F.sites w
  calc
    _ ≤ ∑ r ∈ T.image (F.test j m), bill j r :=
      sum_le_sum_of_subset_of_nonneg (F.matching j m fun T => v ∈ T)
        (fun r _ _ => bill_nonneg j r)
    _ ≤ ∑ w ∈ T, bill j (F.test j m w) := cost_image _ (bill_nonneg j)
    _ = (T.card:ℝ) / (2:ℝ)^((m:ℝ)^(0.94:ℝ)) := by
      simp only [F.bill_test, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ _ := (div_le_div_of_nonneg_right (H.one v) (by positivity)).trans he.light

/-- The same test remains available for every underlying row,
including repeated uses of the same test. -/
theorem realizes (S : Signing ℕ V ℕ) (j : ℕ) (w : History ℕ V) {ι : Type}
    (a : ι → ℕ) (U : Finset ι) (m : ℕ) {r : α} (hmem : r ∈ F.R)
    (heq : F.sites r = activeSites S j w a U) : Light S j w a U m (F.light j m) := by
  intro hn
  have hs : (F.sites r).Nonempty := heq.symm ▸ hn
  exact ⟨F.test j m r,live_iff.mpr ⟨mem_image_of_mem _ hmem,hs⟩,
    heq,rfl,le_rfl⟩

theorem read_bound (S : Signing ℕ V ℕ) (j : ℕ) (w : History ℕ V) {ι : Type}
    (a : ι → ℕ) (U : Finset ι) (m : ℕ)
    (hi : Set.InjOn (S.index j ∘ a) (activeIndices S j w a U))
    (ht : PassAll (F.light j m) (sample (S.decision j (before S.base j w)) (w j)))
    {r : α} (hmem : r ∈ F.R) (heq : F.sites r = activeSites S j w a U) (b : Bool) :
    (∏ l ∈ U, factor (1/2) b (S.read j (a l) w)) ≤
      (2:ℝ)^((m:ℝ)^(0.94:ℝ) + gamma j * U.card) :=
  light_row S j w a U hi ht (F.realizes S j w a U m hmem heq) b

#print axioms four
#print axioms adjusted
#print axioms read_bound

end LightFamily
end MonitorMerge
