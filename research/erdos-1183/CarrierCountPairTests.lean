import CarrierCountPairDefs

/-!
# Single-scale failures at one center

The numerical condition for simultaneous concentration is eventually
automatic. The finite grid supplies one structural test per dyadic
scale and a concentration test at each eligible scale. Failures cost
at most the scale to the power −250 or −200, respectively.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real PilotTransfer MaskInduction
open scoped Classical
noncomputable section

variable {S : DefectSystem} {Λ : Finset ℕ} {c ν w A : ℝ} {P : Profile}
  {T D : Finset ℤ} {a u l : ℤ} {m M i j k N d : ℕ} {z : Signs} {b : Bool}
  {H : Candidate} {J : Finset H.carrier}

private theorem pow_exp_estimate {x : ℝ} (hx : 1 ≤ x) (hh : 200000 ≤ x^(0.017:ℝ)) :
    exp (-(x^(0.04:ℝ))) ≤ x^(-200:ℝ) := by
  have hp := zero_lt_one.trans_le hx
  have ht := log_le_sub_one_of_pos (rpow_pos_of_pos hp (0.017:ℝ))
  rw [log_rpow hp] at ht
  have h := mul_le_mul_of_nonneg_right hh (rpow_nonneg hp.le (0.017:ℝ))
  rw [← rpow_add hp] at h
  have h' := rpow_le_rpow_of_exponent_le hx (by norm_num : (0.017:ℝ)+0.017 ≤ 0.04)
  rw [← log_le_log_iff (exp_pos _) (rpow_pos_of_pos hp _), log_exp, log_rpow hp]
  linarith

theorem eventually_pairConcentration :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ j ≥ m, 200000 ≤ (dyadic j)^(0.017:ℝ) ∧
      exp (-((dyadic j)^(0.04:ℝ))) ≤ (dyadic j)^(-200:ℝ) := by
  have hd : Filter.Tendsto dyadic Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.017)).comp hd
  obtain ⟨m,hm⟩ := Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_ge_atTop 200000))
  filter_upwards [Filter.eventually_ge_atTop m] with m' hm'
  intro j hj
  exact ⟨hm j (hm'.trans hj),pow_exp_estimate (dyadic_one _) (hm j (hm'.trans hj))⟩

theorem pairCenter (u : ℤ) (j : ℕ) : u ∈ sites (pairLeft u j) (pairLength j) := by
  rw [mem_sites,pairLeft,pairLength]
  push_cast
  have hh := sq_nonneg ((2:ℤ)^j)
  omega

theorem pairLength_le (hj : 2 ≤ dyadic j) : (pairLength j : ℝ) ≤ (dyadic j)^50 := by
  have h₁ : 1 ≤ (dyadic j)^2 := one_le_pow₀ (dyadic_one _)
  have h₂ : 5 ≤ (dyadic j)^3 :=
    le_trans (by norm_num : (5:ℝ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num) hj _)
  have ht := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (dyadic j))
  rw [← pow_add] at ht
  have he : (pairLength j : ℝ) = 4 * (dyadic j)^2 + 1 := by
    unfold pairLength dyadic
    push_cast
    rfl
  rw [he]
  exact le_trans (by linarith : 4 * (dyadic j)^2 + 1 ≤ (dyadic j)^(3+2))
    (pow_le_pow_right₀ (dyadic_one _) (by decide))

variable (h : PairGrid S Λ c ν P T D a u m M)
include h

theorem PairGrid.prob (x : ℤ) : 0 ≤ P x ∧ P x ≤ 1 :=
  ⟨S.θ.p_pos.le.trans (h.profile x).1,(h.profile x).2.trans (sub_le_self _ S.θ.p_pos.le)⟩

theorem PairGrid.hit :
    siteProb P D (fun z => masked T S.b z u) = maskProduct P T S.b u := by
  let E := T.image (fun t => u + t)
  have hd : E ⊆ D := fun _ hx => h.inside (mem_union_left _ hx)
  have he (z : Signs) : masked T S.b z u ↔ ∀ x ∈ E, z x = S.b := by
    simp only [E, masked, forall_mem_image]
  unfold siteProb maskProduct
  simp_rw [he]
  rw [siteMean_cylinder P hd]
  exact prod_image (fun _ _ _ _ h' => add_left_cancel h')

theorem PairGrid.structural (hj : m ≤ j) (hj' : j < M)
    (hc : ¬S.elementary j (PilotTransfer.translate (u+a) P)) :
    siteProb P D (fun z => ¬passes u a S.b ν j z) ≤ (dyadic j)^(-250:ℝ) := by
  have hx := h.scales j hj
  have hl := pairLength_le hx.large
  have hd : ∀ x ∈ sites (pairLeft u j) (pairLength j), x+a ∈ D := by
    intro x hx'
    exact h.inside (mem_union_right _ (mem_biUnion.mpr
      ⟨j,mem_Ico.mpr ⟨hj,hj'⟩,mem_union_left _ (mem_image.mpr ⟨x,hx',rfl⟩)⟩))
  have ht : LocalPilot S.ε S.A S.θ S.b P (pairLeft u j+a) (pairLength j)
      (localLength (dyadic j) c) :=
    LocalPilot.of_center hx.tests h.params.pilot_small le_rfl
      (le_mul_of_one_le_left (dyadic_pos j).le (by norm_num)) hl (h.box _ hj hj')
      (same_interval (pairCenter u j) hl) hc
  have hf := local_failure_bound hx.tests hl hd h.profile S.ε_pos h.params.pilot_small
    h.params.cost_pos h.params.cost ht
  refine le_trans (siteProb_mono h.prob (F := fun z =>
    localFailure (dyadic j) c S.θ
      (retained (sites (pairLeft u j) (pairLength j)) a S.b z)) ?_) hf
  intro z hz
  exact Classical.byContradiction fun hn =>
    hz (local_controls hx.large h.params.c_pos h.params.c_width hx.width hn)

theorem PairGrid.deviation (hj : m ≤ j) (hj' : j < M)
    (ht : (T.card:ℝ) ≤ (dyadic j)^(0.0005:ℝ)) :
    siteProb P D (exceptional P T u S.b (dyadic_one j)) ≤ (dyadic j)^(-200:ℝ) := by
  have hd : simultaneousSites (dyadic j) T u ⊆ D := fun _ hx =>
    h.inside (mem_union_right _ (mem_biUnion.mpr
      ⟨j,mem_Ico.mpr ⟨hj,hj'⟩,mem_union_right _ hx⟩))
  exact (concentration_at (dyadic_one j) (h.scales j hj).large
    (h.concentration j hj).1 ht hd h.prob S.b).trans (h.concentration j hj).2

theorem PairGrid.clean (hk : m ≤ k) (hbad : ¬S.bad Λ k (PilotTransfer.translate (u+a) P))
    (hj : k ≤ j) (hj' : j < M) :
    ¬S.elementary j (PilotTransfer.translate (u+a) P) := by
  intro he
  refine hbad ⟨0, DefectSystem.mem_offsets.mpr
    ⟨neg_nonpos.mpr (by positivity), by positivity⟩,
    j,h.band j (hk.trans hj) hj', by omega,?_⟩
  have ht : PilotTransfer.translate 0 (PilotTransfer.translate (u+a) P) =
      PilotTransfer.translate (u+a) P := by funext x; simp [PilotTransfer.translate]
  rw [ht]
  exact DefectSystem.elementary_enlarged he

end
end CarrierCount

#print axioms CarrierCount.eventually_pairConcentration
#print axioms CarrierCount.PairGrid.hit
#print axioms CarrierCount.PairGrid.structural
#print axioms CarrierCount.PairGrid.deviation