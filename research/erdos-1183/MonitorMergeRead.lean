import MonitorMergeSlice
import StageLawSigns

/-!
# Transport of monitor products to the actual word

At a single stage, the inactive positions have product factor one.
If the active positions have distinct sites, their product agrees
with the product at the active support. The test need only be supplied
if that support is nonempty. The light row bound includes both the
actual cost at the active sites and the larger cost on the entire row.
-/

set_option autoImplicit false
open Finset MonitorLists StageRaw StageLaw
open scoped Classical
noncomputable section

namespace MonitorMerge

variable {V ι : Type} (S : Signing ℕ V ℕ) (j : ℕ) (w : History ℕ V)
  (a : ι → ℕ) (U : Finset ι)

/-- The positions in this row eligible to receive a sign. -/
def activeIndices : Finset ι :=
  U.filter fun l => S.active j (before S.base j w) (a l)

variable [DecidableEq V]

def activeSites : Finset V :=
  (activeIndices S j w a U).image (S.index j ∘ a)

theorem active_le : (activeSites S j w a U).card ≤ U.card :=
  card_image_le.trans (card_le_card (filter_subset _ _))

theorem record_product (hi : Set.InjOn (S.index j ∘ a) (activeIndices S j w a U))
    (c : ℝ) (b : Bool) :
    (∏ l ∈ U, factor c b (S.read j (a l) w)) =
      ∏ v ∈ activeSites S j w a U,
        factor c b (sample (S.decision j (before S.base j w)) (w j) v) := by
  have sub : activeIndices S j w a U ⊆ U := filter_subset _ _
  have inactive (l : ι) (hl : l ∈ U) (hn : l ∉ activeIndices S j w a U) :
      factor c b (S.read j (a l) w) = 1 := by
    have he : ¬S.active j (before S.base j w) (a l) :=
      fun ha => hn (mem_filter.mpr ⟨hl,ha⟩)
    simp [Signing.read,Signing.locked,he,factor]
  rw [← prod_subset sub inactive, activeSites, prod_image hi]
  refine prod_congr rfl ?_
  intro l hl
  have he : S.active j (before S.base j w) (a l) := (mem_filter.mp hl).2
  simp [Signing.read,Signing.locked,he,sample]

/-- Any constant-coefficient cap supported by this family passes to the row. -/
theorem product_of_tests (hi : Set.InjOn (S.index j ∘ a) (activeIndices S j w a U))
    (T : Finset (Test V)) (ht : ∀ r ∈ T, r.Pass (sample (S.decision j (before S.base j w)) (w j)))
    {c cap : ℝ} (h1 : 1 ≤ cap)
    (hr : (activeSites S j w a U).Nonempty → ∃ r ∈ T,
      r.sites = activeSites S j w a U ∧ r.c = c ∧ r.cap ≤ cap) (b : Bool) :
    (∏ l ∈ U, factor c b (S.read j (a l) w)) ≤ cap := by
  rw [record_product S j w a U hi]
  by_cases h : (activeSites S j w a U).Nonempty
  · obtain ⟨r,hm,hs,hc,hle⟩ := hr h
    rw [← hs,← hc]
    exact (ht r hm b).trans hle
  · rw [not_nonempty_iff_eq_empty.mp h,prod_empty]
    exact h1

def lightCap (j m n : ℕ) := (2:ℝ) ^ ((m:ℝ)^(0.94:ℝ) + gamma j * n)

theorem light_initial (j m n : ℕ) : 1 ≤ lightCap j m n :=
  Real.one_le_rpow (by norm_num) (add_nonneg (by positivity)
    (mul_nonneg (gamma_pos _).le (Nat.cast_nonneg _)))

theorem light_mono {n q : ℕ} (m : ℕ) (h : n ≤ q) :
    lightCap j m n ≤ lightCap j m q :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (gamma_pos _).le))

def Light (m : ℕ) (T : Finset (Test V)) : Prop :=
  (activeSites S j w a U).Nonempty → ∃ r ∈ T,
    r.sites = activeSites S j w a U ∧ r.c = 1/2 ∧ r.cap ≤ lightCap j m r.sites.card

theorem light_of_tests {m : ℕ}
    (hi : Set.InjOn (S.index j ∘ a) (activeIndices S j w a U))
    {T : Finset (Test V)} (ht : ∀ r ∈ T, r.Pass (sample (S.decision j (before S.base j w)) (w j)))
    (hr : Light S j w a U m T) (b : Bool) :
    (∏ l ∈ U, factor (1/2) b (S.read j (a l) w)) ≤
      lightCap j m (activeSites S j w a U).card := by
  apply product_of_tests S j w a U hi T ht (light_initial _ _ _)
  intro h
  obtain ⟨r,hT,hs,hc,hcap⟩ := hr h
  rw [hs] at hcap
  exact ⟨r,hT,hs,hc,hcap⟩

theorem light_row {m : ℕ}
    (hi : Set.InjOn (S.index j ∘ a) (activeIndices S j w a U))
    {T : Finset (Test V)} (ht : ∀ r ∈ T, r.Pass (sample (S.decision j (before S.base j w)) (w j)))
    (hr : Light S j w a U m T) (b : Bool) :
    (∏ l ∈ U, factor (1/2) b (S.read j (a l) w)) ≤
      (2:ℝ)^((m:ℝ)^(0.94:ℝ) + gamma j * U.card) :=
  (light_of_tests S j w a U hi ht hr b).trans (light_mono j m (active_le S j w a U))

#print axioms record_product
#print axioms product_of_tests
#print axioms light_row
end MonitorMerge
