import LongProgressionTerminals
import LongProgressionSize
import LongProgressionPacking

/-!
# Progression choices in top-band cells

A heaviest active atom remains persistent in the terminal cell.
Its actual weight is used for the giant-weight lemma. The grid uses
the lower endpoint of the dyadic interval containing it, so a factor
of two is retained in all comparisons with the step.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction WeightedLevel LevelProduct
open scoped Classical
noncomputable section
namespace LongProgression

variable {H : Candidate} {i j k d : ℕ} {B : Cells H 1} {S : Finset ℕ}
    {R : Selection B S} {I : Window} {J : Finset H.carrier}
    {Y : Finset (Finset H.carrier)} {θ : Params}
    {P : Profile} {T : Finset ℤ} {a : ℤ} {b : Bool} {w : Signs}

namespace Plan
variable {Z : Schedule R} (h : Plan Z Y θ T a k d P b w) {K M : ℕ}
include h

theorem heaviest (hi : i ∈ Z.ids) (hJ : J ∈ Z.ideals i) :
    ∃ x, largest H J ≤ (Z.factor i).H.weight x := by
  obtain ⟨_,hat,hk⟩ := h.assigned _ hi _ hJ
  obtain ⟨y,hy,_⟩ := hk.top.1
  obtain ⟨x,hx,he⟩ := (U H.carrier J.card).exists_mem_eq_sup ⟨y,hy⟩ H.weight
  have htail : x ∈ Band.tail H J.card (R.band i) := by
    rw [← h.band _ hi]
    exact mem_filter.mpr ⟨hx,he ▸ hk.top.scale⟩
  have hp := Band.tail_in_cell (h.used hi) hat htail
  rw [h.actual i (h.used hi)]
  exact ⟨⟨x,hp⟩,he.le⟩

theorem small_z (hi : i ∈ Z.ids) (hJ : J ∈ Z.ideals i) :
    ((Z.factor i).z:ℝ) ≤ (Z.scale i:ℝ)^(0.0005:ℝ) := by
  obtain ⟨_,hat,hk⟩ := h.assigned _ hi _ hJ
  exact (Nat.cast_le.mpr (Band.z_le_active hat (h.actual i (h.used hi)))).trans hk.small

theorem choices (ht : Run T k a d) (hk : K ≤ k) (hg : GiantAt θ M K) :
    ∃ u : ℕ → Offer, ∀ i ∈ Z.ids, Wins (u i) θ M (Z.factor i) T a k d := by
  have pick (i : ℕ) : ∃ u : Offer, i ∈ Z.ids → Wins u θ M (Z.factor i) T a k d := by
    by_cases hi : i ∈ Z.ids
    · obtain ⟨J,hJ⟩ := h.nonempty i hi
      have hs := (h.assigned _ hi _ hJ).2.2
      have hle : (Z.scale i:ℝ)^(0.0005:ℝ) ≤ (largest H J:ℝ)^(0.0005:ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hs.top.scale) (by norm_num)
      obtain ⟨u,hu⟩ := hg (Z.factor i) T a k d (largest H J) hk ht hs.heavy
        (hs.mask.trans hle) ((h.small_z hi hJ).trans hle) (h.heaviest hi hJ)
      exact ⟨u,fun _ => hu⟩
    exact ⟨⟨0,0,0,0,0⟩,fun h => (hi h).elim⟩
  exact Classical.axiomOfChoice pick

theorem comparisons (hi : i ∈ Z.ids) (hm : Z.mode i = .recursive)
    (ht : Run T k a d) (hM : M ≤ k) {u : Offer}
    (hu : Wins u θ M (Z.factor i) T a k d) :
    |u.η| ≤ (Z.length i:ℤ) ∧
      (u.b < (Z.factor i).z → 2000 * deficit (Z.factor i).H ≤ u.b ∧
        (Z.factor i).d < 2^(R.band i+1) ∧
        (Z.factor i).z * (Z.factor i).d ≤ Z.length i) ∧
      d ≤ (Z.grid i).length := by
  obtain ⟨J,hJ⟩ := h.nonempty i hi
  have hs := (h.assigned _ hi _ hJ).2.2
  have h₁ : d^25 < 2*Z.scale i := hs.heavy.trans_lt hs.end_upper
  have h₂ := h.small_z hi hJ
  have hr : minimum (Z.scale i) ≤ Z.length i := (h.recursing hi hm).2
  have hr' : minimum (Z.scale i) ≤ (Z.grid i).length := h.lower hi hm
  obtain ⟨he,hf⟩ := step_bounds ht hM h₁ hs.mask h₂ hu hr
  refine ⟨he,?_,(power_bounds ht.1 hM ht.card h₁ hs.mask h₂ hr').1⟩
  rw [← h.band i hi,pow_succ,mul_comm (2 ^ Z.index i)]
  exact hf

theorem prices (ht : Run T k a d) (hk : K ≤ k) (hM : M ≤ K) (hg : GiantAt θ M K) :
    ∃ u : ℕ → Offer, Prices R (Z.family .recursive) u θ M T a k d := by
  obtain ⟨u,hu⟩ := h.choices ht hk hg
  have hp (i : ℕ) (hi : i ∈ (Z.family .recursive).ids) :
      i ∈ Z.ids ∧ Z.mode i = .recursive := mem_filter.mp hi
  have hq (i : ℕ) (hi : i ∈ (Z.family .recursive).ids) :=
    h.comparisons (hp i hi).1 (hp i hi).2 ht (hM.trans hk) (hu i (hp i hi).1)
  exact ⟨u,h.geometry (by norm_num [shape]),fun i hi => hu i (hp i hi).1,
    fun i hi => (hq i hi).2.1,fun i hi => (hq i hi).1,fun i hi _ _ => (hq i hi).2.2⟩

end Plan

#print axioms Plan.heaviest
#print axioms Plan.prices
end LongProgression
