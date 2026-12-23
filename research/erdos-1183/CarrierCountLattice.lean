import CarrierCountGrowth
import CarrierCountStrict
import PilotTransferCapped
import ShortFactorWidth

/-!
# From the three tests to every available lattice

A weighted candidate includes its own finite carrier, order, positive
integer weights and integer shift. The estimates hold uniformly over all
candidates, including candidates chosen after observing the retained set.
The statements here combine the finite projection bound, its uniform
asymptotic estimate and the exact finite-law union bound.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real Filter PilotTransfer
open scoped Classical
noncomputable section

/-- The shifted ranks of the candidate all belong to Y. -/
def Available (Y : Finset ℤ) (K : Candidate) : Prop :=
  (WeightedPoset.ideals K.carrier).image K.rank ⊆ Y

/-- Common upper bound on the largest active ideal count of all
available weighted candidates. -/
def Controls (Y : Finset ℤ) (d : ℝ) : Prop :=
  ∀ K : Candidate, Available Y K →
    K.width ≤ WeightedLevel.D K.carrier ∧ (WeightedLevel.D K.carrier:ℝ) ≤ d

variable {X r : ℕ} {Y Z A : Finset ℤ} {η d d' lam ε θ piBound : ℝ}

theorem Controls.mono (h : Controls Y d) (hz : Z ⊆ Y) (hd : d ≤ d') : Controls Z d' := by
  intro K hk
  obtain ⟨hw,hb⟩ := h K (Finset.Subset.trans hk hz)
  exact ⟨hw,hb.trans hd⟩

theorem WidthScale.finite (h : WidthScale X r η)
    (hsafe : ¬Failure X (factorCut X) (supportCut X) ⌈η*X/2⌉₊ r Y) :
    Controls Y (fixedBound X r η) := by
  intro K hk
  refine ⟨WeightedLevel.width_bound K.carrier,Nat.cast_le.mpr ?_⟩
  exact ShortFactor.width_bound h.eta_pos h.eta_le h.short h.rect h.length_pos hsafe
    K.positive (s := K.shift) hk

theorem WidthScale.controls (h : WidthScale X r η)
    (hsafe : ¬Failure X (factorCut X) (supportCut X) ⌈η*X/2⌉₊ r Y) :
    Controls Y ((2:ℝ)^(3*η*X)) := (h.finite hsafe).mono Subset.rfl h.size

/-- The exclusion lemma, with the asymptotic coefficient made explicit
through an arbitrary positive ε. -/
theorem deterministic (he : 0 < η) (he' : η ≤ 1) (hl : 0 < lam) (hep : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : Finset ℤ,
      ¬Failure X (factorCut X) (supportCut X) ⌈η*X/2⌉₊ ⌈lam*X⌉₊ Y →
      Controls Y ((2:ℝ)^((logb 2 (27/4)+ε)*η*X)) := by
  have hb : ∀ᶠ X : ℕ in atTop, lam ≤ (X:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_widthScale he he' hl, eventually_fixedBound he he' hep,
    eventually_ge_atTop 2,hb] with X hx hs hx' hlam
  intro Y hy
  exact (hx.finite hy).mono Subset.rfl (hs _ (ceil_length hx' hlam))

theorem length_eventually (he : 0 < η) :
    ∀ᶠ X : ℕ in atTop, 2 ≤ ⌈η*X/2⌉₊ := by
  have h : ∀ᶠ X : ℕ in atTop, 4 / η ≤ (X:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h] with X hX
  have hl : (2:ℝ) ≤ (⌈η*X/2⌉₊:ℝ) :=
    le_trans (by linarith [(div_le_iff₀' he).mp hX]) (Nat.le_ceil _)
  exact_mod_cast hl

def Large (d : ℝ) (Y : Finset ℤ) : Prop :=
  ∃ K : Candidate, Available Y K ∧ d < (WeightedLevel.D K.carrier:ℝ)

theorem controls_iff : Controls Y d ↔ ¬Large d Y := by
  constructor
  · rintro h ⟨K,hk,hd⟩
    exact hd.not_ge (h K hk).2
  · intro h K hk
    exact ⟨WeightedLevel.width_bound K.carrier,le_of_not_gt (fun hd => h ⟨K,hk,hd⟩)⟩

/-- Probability of a large variable interval under any law obeying the
three containment bounds. The threshold is uniform in the carrier and
in the choice of the finite probability space. -/
theorem probability_large (he : 0 < η) (he' : η ≤ 1) (hl : 0 < lam)
    (ht : 0 < θ) (ht' : θ < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ {Ω : Type} {A : Finset ℤ} (W : Sample Ω A) {piBound : ℝ},
      A.card ≤ 2^X → 0 ≤ piBound →
      (∀ U ⊆ A, IsProgression ⌈η*X/2⌉₊ U → W.contains U ≤ piBound) →
      (∀ U ⊆ A, (X:ℝ)^((26:ℝ)/25) < U.card →
        StrictSupport X U → W.contains U ≤ θ^U.card) →
      (∀ U ⊆ A, FullPair ⌈lam*X⌉₊ U → W.contains U ≤ θ^U.card) →
      W.prob (Large ((2:ℝ)^(3*η*X))) ≤
        (A.card:ℝ)^2 * piBound + (2:ℝ)^(-2 * decay θ * (X:ℝ)^((26:ℝ)/25)) +
          (A.card:ℝ)^(4*⌈lam*X⌉₊+1) * θ^(⌈lam*X⌉₊^2) := by
  filter_upwards [eventually_widthScale he he' hl,eventually_scale (decay_pos ht ht'),
    length_eventually he] with X hw hx hlen
  intro Ω A W piBound hA hp ha hs hr
  refine le_trans (W.mono ?_)
    (W.event_probability (Large ((2:ℝ)^(3*η*X))) hx hA hlen hp ht ht' ha hs hr ?_)
  · exact fun Y _ hY => ⟨Y,Subset.rfl,hY⟩
  · exact fun _ _ hsafe => controls_iff.mp (hw.controls hsafe)

end
end CarrierCount

#print axioms CarrierCount.deterministic
#print axioms CarrierCount.probability_large