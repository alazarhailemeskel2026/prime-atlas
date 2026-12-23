import CarrierCountPairStop

/-!
# Active ideal intervals at a fixed center

Lifting the active interval into the original lattice preserves all
the shifted ranks. The projected level varies at every point of the
active order. Starting with the deterministic bound at the terminal
index and descending through the successful structural tests proves
the scale bound without any unbounded search.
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

private theorem full_active_count {Q : Type} [PartialOrder Q] [Fintype Q] {t : ℕ}
    (ht : t ≤ Fintype.card Q) (hu : ∀ p : Q, p ∈ U Q t) :
    (ideals Q).card ≤ WeightedLevel.D Q := by
  have h : U Q t = univ := eq_univ_of_forall hu
  have hg : IsGap (∅ : Finset Q) univ univ := by intro p; simp
  have hb : ideals Q ⊆ interval (∅ : Finset Q) univ :=
    fun K hK => mem_interval.mpr ⟨hK,empty_subset _,subset_univ _⟩
  have he := active_le_D ht
  rw [h] at he
  exact (card_le_card hb).trans ((interval_card empty_ideal full_ideal
    (empty_subset _) hg).le.trans he)

theorem active_D (hJ : J ∈ ideals H.carrier) :
    (ideals (U H.carrier J.card)).card ≤ WeightedLevel.D (U H.carrier J.card) := by
  have h := piece_level (mem_level.mpr ⟨hJ,rfl⟩)
  exact full_active_count (t := J.card - (WeightedLevel.A H.carrier J.card).card)
    ((mem_level.mp h).2.ge.trans (card_le_univ _)) projected_active

def activeCandidate (H : Candidate) (J : Finset H.carrier) : Candidate where
  carrier := ↥(U H.carrier J.card)
  weight := fun x => H.weight x.val
  positive := fun x => H.positive x.val
  shift := center H J

theorem active_lift (K : Finset (activeCandidate H J).carrier)
    (hK : K ∈ ideals (activeCandidate H J).carrier) :
    ∃ L ∈ interval (WeightedLevel.A H.carrier J.card) (B H.carrier J.card),
      (activeCandidate H J).rank K = H.rank L := by
  refine ⟨paste (WeightedLevel.A H.carrier J.card) (W := U H.carrier J.card) K,?_,?_⟩
  · exact paste_mem_interval A_ideal B_ideal (A_subset_B J.card_le_univ) U_gap hK
  exact (paste_rank U_gap K H.weight H.shift).symm

theorem active_near {L : Finset H.carrier}
    (hL : L ∈ interval (WeightedLevel.A H.carrier J.card) (B H.carrier J.card)) :
    center H J ≤ H.rank L ∧ H.rank L ≤ center H J + activeMass H J := by
  obtain ⟨_,hl,hu⟩ := mem_interval.mp hL
  have he := rank_gap H.weight H.shift U_gap (A_subset_B J.card_le_univ)
  have h₁ := mass_mono H.weight hl
  have h₂ := mass_mono H.weight hu
  unfold center Candidate.rank activeMass
  unfold WeightedPoset.rank at he ⊢
  omega

theorem active_test (hh : H.Admissible l N (masked T b z)) (ha : a ∈ T)
    (hJ : J ∈ ideals H.carrier) (hu : center H J = u)
    (hp : passes u a b ν i z) (hm : activeMass H J ≤ 2 * ((2:ℕ)^i)^2) :
    ((ideals (U H.carrier J.card)).card:ℝ) ≤ dyadic i ^ ν := by
  have hav : (activeCandidate H J).Admissible (pairLeft u i) (pairLength i)
      (masked T b z) := by
    intro K hK
    obtain ⟨L,hL,he⟩ := active_lift K hK
    rw [he]
    obtain ⟨h₁,h₂⟩ := active_near hL
    have hm' : (activeMass H J:ℤ) ≤ 2 * ((((2:ℕ)^i)^2:ℕ):ℤ) := by exact_mod_cast hm
    refine ⟨?_,?_,(hh _ (mem_interval.mp hL).1).2.2⟩
    · unfold pairLeft
      omega
    · unfold pairLeft pairLength
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      omega
  exact (Nat.cast_le.mpr (active_D hJ)).trans
    (hp (activeCandidate H J) (available_mask ha hav)).2

theorem activeMass_bound {r : ℕ} (hr : largest H J < r) :
    activeMass H J ≤ (U H.carrier J.card).card * r := by
  unfold activeMass WeightedPoset.mass
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx => (le_sup (f := H.weight) hx).trans hr.le

theorem active_terminal (hh : H.Admissible l N (masked T b z))
    (hN : (N:ℝ) ≤ i * ν) (J : Finset H.carrier) :
    ((ideals (U H.carrier J.card)).card:ℝ) ≤ dyadic i ^ ν := by
  have hx : (ideals (U H.carrier J.card)).card ≤ 2 ^ N := by
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_finset,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide)
      ((card_le_univ _).trans (hh.atom_bound.trans (Nat.sub_le _ _)))
  refine le_trans (by exact_mod_cast hx : ((ideals (U H.carrier J.card)).card:ℝ) ≤
    (2:ℝ)^N) ?_
  unfold dyadic
  rw [← rpow_natCast (2:ℝ) N, ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) hN

private theorem contract_step (hp : 0 < ν) (hv : ν ≤ 0.0001) (hi : 2 ≤ dyadic i) :
    dyadic (i+1)^ν ≤ dyadic i := by
  have hb : dyadic (i+1) ≤ (dyadic i)^2 := by
    rw [dyadic_step,sq]
    exact mul_le_mul_of_nonneg_right hi (dyadic_pos _).le
  refine (rpow_le_rpow (dyadic_pos _).le hb hp.le).trans ?_
  rw [← rpow_natCast_mul (dyadic_pos _).le]
  exact (rpow_le_rpow_of_exponent_le (dyadic_one _)
    (show ((2:ℕ):ℝ)*ν ≤ 1 by push_cast; linarith)).trans_eq (rpow_one _)

theorem active_contract (hp : 0 < ν) (hv : ν ≤ 0.0001) (hi : 2 ≤ dyadic i)
    (hki : k ≤ i) (hr : largest H J < 2^(k+1))
    (hsize : ((ideals (U H.carrier J.card)).card:ℝ) ≤ dyadic (i+1)^ν) :
    activeMass H J ≤ 2 * ((2:ℕ)^i)^2 := by
  have hu : (U H.carrier J.card).card ≤ 2^i := by
    have he := hsize.trans (contract_step hp hv hi)
    unfold dyadic at he
    exact (Nat.le_of_succ_le (active_card_le _ _)).trans (by exact_mod_cast he)
  refine (activeMass_bound hr).trans ((Nat.mul_le_mul hu
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hki))).trans ?_)
  rw [pow_succ]
  exact le_of_eq (by ring)

variable (g : PairGrid S Λ c ν P T D a u m M)
include g

theorem PairGrid.active_stop (hk : m ≤ k)
    (hh : H.Admissible l N (masked T S.b z)) (hN : (N:ℝ) ≤ M * ν)
    (hJ : J ∈ ideals H.carrier) (hu : center H J = u)
    (hr : largest H J < 2^(k+1)) :
    ((ideals (U H.carrier J.card)).card:ℝ) ≤ dyadic (stop u a S.b ν k M z)^ν := by
  have hterminal (i : ℕ) (hi : M ≤ i) :
      ((ideals (U H.carrier J.card)).card:ℝ) ≤ dyadic i^ν :=
    active_terminal hh (hN.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi)
      g.params.pos.le)) J
  have aux (n i : ℕ) (hi : M ≤ i+n) (hj : stop u a S.b ν k M z ≤ i) :
      ((ideals (U H.carrier J.card)).card:ℝ) ≤ dyadic i^ν := by
    induction n generalizing i with
    | zero => exact hterminal i (by simpa using hi)
    | succ n ih =>
      rcases le_or_gt M i with h | h
      · exact hterminal i h
      have hi' := stop_lower.trans hj
      have hb := (g.scales i (hk.trans hi')).large
      exact active_test hh g.ref hJ hu (stop_passes hj h)
        (active_contract g.params.pos g.tiny hb hi' hr
          (ih (i+1) (by omega) (by omega)))
  exact aux M _ (by omega) le_rfl

end
end CarrierCount

#print axioms CarrierCount.active_D
#print axioms CarrierCount.active_test
#print axioms CarrierCount.PairGrid.active_stop