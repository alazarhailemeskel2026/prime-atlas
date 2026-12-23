import CarrierCountPairActive
import CarrierCountPairMoments

/-!
# Counting at one anchor across all levels

Equal center ranks force the common lower ideals to agree by
nesting and strict positivity. The active-ideal bound pays for the
number of levels and also for the number of ideals on each level.
This gives the square of the bound with constant one, even when the
subfamily at that center spans several lower weight scales.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real PilotTransfer MaskInduction
open scoped Classical
noncomputable section

variable {S : DefectSystem} {Λ : Finset ℕ} {c ν w A : ℝ} {P : Profile}
  {T D : Finset ℤ} {a u l : ℤ} {m M i j k N d : ℕ} {z : Signs} {b : Bool}
  {H : Candidate} {J : Finset H.carrier}

open WeightedLevel WeightedPoset

private theorem anchor_mono_eq {J K : Finset H.carrier}
    (hk : J.card ≤ K.card) (he : center H J = center H K) :
    WeightedLevel.A H.carrier J.card = WeightedLevel.A H.carrier K.card := by
  have hs := A_mono hk K.card_le_univ
  apply Subset.antisymm hs
  by_contra h
  have hh := mass_strict H.weight H.positive ⟨hs,h⟩
  unfold center Candidate.rank WeightedPoset.rank at he
  omega

theorem anchor_eq {J K : Finset H.carrier} (he : center H J = center H K) :
    WeightedLevel.A H.carrier J.card = WeightedLevel.A H.carrier K.card := by
  rcases le_total J.card K.card with h | h
  · exact anchor_mono_eq h he
  · exact (anchor_mono_eq h he.symm).symm

variable {E : Finset (Finset H.carrier)}

private theorem anchor_levels {q : ℕ}
    (h : ∀ J ∈ E, center H J = u ∧ (ideals (U H.carrier J.card)).card ≤ q) :
    (E.image Finset.card).card ≤ q := by
  rcases E.eq_empty_or_nonempty with he | ⟨J,hJ⟩
  · simp [he]
  let b := (WeightedLevel.A H.carrier J.card).card
  have hs : E.image Finset.card ⊆ (range q).image (fun i => b+i) := by
    intro t ht
    obtain ⟨K,hK,rfl⟩ := mem_image.mp ht
    have hb : b = (WeightedLevel.A H.carrier K.card).card :=
      congrArg Finset.card (anchor_eq ((h J hJ).1.trans (h K hK).1.symm))
    have hx := active_card_le H.carrier K.card
    have hy := (h K hK).2
    have hz := card_le_B K.card_le_univ
    rw [card_B K.card_le_univ] at hz
    have hw := A_card_le K.card_le_univ
    exact mem_image.mpr ⟨K.card-b,mem_range.mpr (by omega),by omega⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)

theorem anchor_count {q : ℕ} (he : E ⊆ ideals H.carrier)
    (h : ∀ J ∈ E, center H J = u ∧ (ideals (U H.carrier J.card)).card ≤ q) :
    E.card ≤ q*q := by
  let I := E.image Finset.card
  have hs : E ⊆ I.biUnion (level H.carrier) := by
    intro J hJ
    exact mem_biUnion.mpr ⟨J.card,mem_image_of_mem _ hJ,mem_level.mpr ⟨he hJ,rfl⟩⟩
  refine (card_le_card hs).trans (le_trans ?_ (Nat.mul_le_mul_right q (anchor_levels h)))
  apply card_biUnion_le_card_mul
  intro i hi
  obtain ⟨J,hJ,rfl⟩ := mem_image.mp hi
  exact (level_card_le J.card_le_univ).trans (h J hJ).2

private theorem giant_contract (hd : 2 ≤ d)
    (hv : ν ≤ 0.0001) (hp : 0 < ν)
    (hr : largest H J < 2*d^25)
    (hsize : ((ideals (U H.carrier J.card)).card:ℝ) ≤ dyadic (firstIndex (d^25))^ν) :
    activeMass H J ≤ d^40 := by
  have hd' : 1 ≤ d := by omega
  have he : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hx : dyadic (firstIndex (d^25)) ≤ (d:ℝ)^26 := by
    have h := (first_bounds (one_le_pow₀ hd' (n := 25))).2
    rw [Nat.cast_pow] at h
    refine h.trans ?_
    rw [show (26:ℕ)=25+1 by decide,pow_succ' (d:ℝ) 25]
    exact mul_le_mul_of_nonneg_right he (pow_nonneg (Nat.cast_nonneg _) 25)
  have hh : dyadic (firstIndex (d^25))^ν ≤ (d:ℝ) := by
    refine (rpow_le_rpow (dyadic_pos _).le hx hp.le).trans ?_
    rw [← rpow_natCast_mul (Nat.cast_nonneg _)]
    exact (rpow_le_rpow_of_exponent_le (show 1 ≤ (d:ℝ) by linarith)
      (show ((26:ℕ):ℝ) * ν ≤ 1 by push_cast; linarith)).trans_eq (rpow_one _)
  have hc : (U H.carrier J.card).card ≤ d :=
    (Nat.le_of_succ_le (active_card_le _ _)).trans (Nat.cast_le.mp (hsize.trans hh))
  refine (activeMass_bound hr).trans ((Nat.mul_le_mul_right _ hc).trans ?_)
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)).trans ?_
  rw [← pow_succ',← pow_succ']
  exact Nat.pow_le_pow_right hd' (by decide)

variable (g : PairGrid S Λ c ν P T D a u m M)
include g

theorem PairGrid.controls (hk : m ≤ k)
    (hh : H.Admissible l N (masked T S.b z)) (hN : (N:ℝ) ≤ M * ν)
    (he : E ⊆ ideals H.carrier)
    (h : ∀ J ∈ E, center H J = u ∧ largest H J < 2^(k+1)) :
    (E.card:ℝ) ≤ pairCharge u a S.b ν T k M z := by
  rcases E.eq_empty_or_nonempty with h₀ | ⟨J,hJ⟩
  · rw [h₀,card_empty,Nat.cast_zero]
    exact pair_nonneg _ _ _ _ _ _ _ _
  have hh' : masked T S.b z u := by
    rw [← (h J hJ).1]
    exact (hh _ A_ideal).2.2
  let x := dyadic (stop u a S.b ν k M z)
  have hp : 0 < x := dyadic_pos _
  have hc : E.card ≤ ⌊x^ν⌋₊ * ⌊x^ν⌋₊ :=
    anchor_count he fun K hK => ⟨(h K hK).1,
      Nat.le_floor (g.active_stop hk hh hN (he hK) (h K hK).1 (h K hK).2)⟩
  rw [pairCharge,if_pos hh',mul_one]
  change (E.card:ℝ) ≤ x^(2*ν)
  rw [show 2*ν = ν*((2:ℕ):ℝ) by push_cast; ring,rpow_mul_natCast hp.le,sq]
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul]
  have hb := Nat.floor_le (rpow_nonneg hp.le ν)
  exact mul_le_mul hb hb (by positivity) (by positivity)

theorem PairGrid.removed_controls (hk : m ≤ k)
    (hh : H.Admissible l N (masked T S.b z)) (hN : (N:ℝ) ≤ M * ν)
    (he : E ⊆ ideals H.carrier)
    (h : ∀ J ∈ E, center H J = u ∧ largest H J < 2^(k+1) ∧ dropPair S Λ P T a u ν w k M z) :
    (E.card:ℝ) ≤ removedCharge S Λ P T a u ν w k M z := by
  rw [removedCharge]
  split
  · exact g.controls hk hh hN he fun K hK => ⟨(h K hK).1,(h K hK).2.1⟩
  next hd =>
    have h₀ : E = ∅ := eq_empty_of_forall_notMem fun J hj => hd (h J hj).2.2
    simp [h₀]

theorem PairGrid.giant_controls (hd : 2 ≤ d) (hk : m ≤ firstIndex (d^25))
    (hh : H.Admissible l N (masked T S.b z)) (hN : (N:ℝ) ≤ M * ν)
    (he : E ⊆ ideals H.carrier)
    (h : ∀ J ∈ E, center H J = u ∧ largest H J < 2*d^25 ∧ d^40 < activeMass H J) :
    (E.card:ℝ) ≤ giantCharge u a S.b ν T d M z := by
  have hd' : 1 ≤ d := by omega
  let k := firstIndex (d^25)
  have hb : 2*d^25 ≤ 2^(k+1) := by
    have he' := (first_bounds (one_le_pow₀ hd' (n := 25))).1
    unfold dyadic at he'
    rw [pow_succ' (2:ℕ) k]
    exact Nat.mul_le_mul_left 2 (by exact_mod_cast he' : d^25 ≤ 2^k)
  unfold giantCharge
  dsimp only
  split
  · exact g.controls hk hh hN he fun K hK => ⟨(h K hK).1,(h K hK).2.1.trans_le hb⟩
  next hn =>
    have hstop : stop u a S.b ν k M z = k := le_antisymm (le_of_not_gt hn) stop_lower
    have h₀ : E = ∅ := by
      apply eq_empty_of_forall_notMem
      intro K hK
      obtain ⟨hu,hr,hq⟩ := h K hK
      have hv := g.active_stop (show m ≤ k from hk) hh hN (he hK) hu (hr.trans_le hb)
      rw [hstop] at hv
      exact hq.not_ge (giant_contract hd g.tiny g.params.pos hr hv)
    simp [h₀]

end
end CarrierCount

#print axioms CarrierCount.anchor_count
#print axioms CarrierCount.PairGrid.controls
#print axioms CarrierCount.PairGrid.removed_controls
#print axioms CarrierCount.PairGrid.giant_controls