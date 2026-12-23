import MaskInductionPacking

/-!
# Dominant step at a critical persistent factor

For a factor whose support deficit is less than one seventy-second
of its support size, the equal-weight class has more than five sixths
of the support size. Thus its weight is the chosen longest step.
The stronger critical threshold in the band selection forces a
progression at least as long as the transfer threshold.
-/

set_option autoImplicit false
open Finset PilotTransfer
open scoped Classical
noncomputable section

namespace MaskInduction.Band

variable {c : Scale} {F : MaskInduction.Factor}

def Critical (c : Scale) (F : MaskInduction.Factor) : Prop :=
  c.critical < F.z ∧ 1000 * deficit F.H < (F.z : ℝ)

theorem z_eq (F : MaskInduction.Factor) :
    F.z = (WeightedPoset.support F.H.weight).card := supp_card _

theorem deficit_eq (F : MaskInduction.Factor) :
    deficit F.H = WeightEqual.deficit F.H.weight := by
  rw [deficit, supp_card]
  rfl

theorem equal_of_small (F : MaskInduction.Factor)
    (hs : 72 * deficit F.H < (F.z : ℝ)) :
    ∃ U : Finset F.H.carrier, WeightEqual.EqualWeights F.H.weight U F.d := by
  have h₀ := deficit_ge_one F.H
  rw [deficit_eq, z_eq] at hs
  rw [deficit_eq] at h₀
  obtain ⟨U,e,hu⟩ := WeightEqual.equal_weights_and_overlap F.H.weight F.H.positive
    (by linarith only [hs,h₀])
  have hlen : 5 * (WeightedPoset.support F.H.weight).card < 6 * (U.card + 1) := by
    have hh : 5 * ((WeightedPoset.support F.H.weight).card : ℝ) < 6 * ((U.card:ℝ)+1) := by
      linarith only [hs,hu.large]
    exact_mod_cast hh
  obtain ⟨a,ha⟩ := F.natural
  have he := hu.longest hlen a F.d F.l ha
  exact ⟨U, he ▸ hu⟩

theorem Critical.equal (h : Critical c F) :
    ∃ U : Finset F.H.carrier, WeightEqual.EqualWeights F.H.weight U F.d :=
  equal_of_small F (by linarith only [h.2,deficit_ge_one F.H])

theorem Critical.large (h : Critical c F) {U : Finset F.H.carrier}
    (hu : WeightEqual.EqualWeights F.H.weight U F.d) :
    988 * F.z ≤ 1000 * U.card := by
  have hm := hu.large
  rw [← z_eq F, ← deficit_eq F] at hm
  have hr : 988 * (F.z : ℝ) ≤ 1000 * (U.card : ℝ) := by linarith only [h.2, hm]
  exact_mod_cast hr

theorem Critical.long (h : Critical c F) : c.threshold ≤ F.l := by
  obtain ⟨U,hu⟩ := h.equal
  obtain ⟨a,ha⟩ := F.natural
  have hlen := ha.2.2 _ _ _ hu.positive hu.progression
  have hz : 100 * c.threshold < F.z := h.1
  have hm := h.large hu
  omega

/-- In the original carrier the same class belongs to the chosen
persistent set, so it can be compared with the occupied bands. -/
theorem Critical.class_in (h : Critical c F) {H : Candidate} {V : Finset H.carrier}
    (ha : F.H = persistent H V) :
    ∃ U ⊆ V, 988 * F.z ≤ 1000 * U.card ∧ ∀ x ∈ U, H.weight x = F.d := by
  have hx : ∃ U : Finset ↥V, 988 * F.z ≤ 1000 * U.card ∧
      ∀ x ∈ U, H.weight x.val = F.d := by
    have hc : ∃ U : Finset F.H.carrier, 988 * F.z ≤ 1000 * U.card ∧
        ∀ x ∈ U, F.H.weight x = F.d := by
      obtain ⟨U,hu⟩ := h.equal
      exact ⟨U,h.large hu,hu.uniform⟩
    rw [ha] at hc
    exact hc
  obtain ⟨U,hu,hw⟩ := hx
  refine ⟨LevelProduct.spread U, LevelProduct.spread_subset _, ?_, ?_⟩
  · rwa [LevelProduct.spread_card]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact hw y hy

#print axioms equal_of_small
#print axioms Critical.long
#print axioms Critical.class_in
end MaskInduction.Band
