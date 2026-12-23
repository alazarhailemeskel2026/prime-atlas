import CarrierCountLocal
import PilotTransferClean

/-!
# Obtaining the local pilot condition at the next dyadic scale

A single clean center within the elementary defect radius of the whole
shifted window rules out every required failed product. The only size
restriction coming from the finite pilot box is that the interval
length fit into the box. The starting location itself is unrestricted.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real PilotTransfer
open scoped Classical
noncomputable section

variable {S : DefectSystem} {P : Profile} {B c : ℝ} {j N d k : ℕ} {u x y : ℤ}

private theorem ap_in_interval (hk : 2 ≤ k)
    (hf : ∀ i < k, x + (↑(i*d):ℤ) ∈ sites u N) :
    x ∈ sites u N ∧ d ≤ N ∧ apSpan d k ≤ N := by
  have h₀ : x ∈ sites u N := by simpa using hf 0 (by omega)
  have h₁ : x + (d:ℤ) ∈ sites u N := by simpa using hf 1 (by omega)
  have hlast := hf (k-1) (by omega)
  refine ⟨h₀,?_⟩
  rw [mem_sites] at h₀ h₁ hlast
  unfold apSpan
  omega

/-- The step and both length cutoffs of an elementary defect. -/
theorem local_longSet (hs : LocalScale B c S.θ) (he : S.ε ≤ c/4)
    (hlo : B ≤ (2:ℝ)^j) (hhi : (2:ℝ)^j ≤ 2*B)
    (hN : (N:ℝ) ≤ B^50) (hbox : N ≤ 2*S.R+1)
    (hlong : Long S.ε S.θ d (localLength B c))
    (hf : ∀ i < localLength B c, x + (↑(i*d):ℤ) ∈ sites u N) :
    x ∈ sites u N ∧ d ∈ DefectSystem.steps j ∧ localLength B c ∈ S.longSet j d := by
  obtain ⟨hx,hd,hspan⟩ := ap_in_interval hs.length hf
  have hB := zero_le_one.trans hs.large
  have hl := hs.dyadic S.ε_pos he (by positivity) hhi
  rw [logb_pow,logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] at hl
  have hd' : (d:ℝ) ≤ ((2:ℝ)^j)^50 :=
    (Nat.cast_le.mpr hd).trans (hN.trans (pow_le_pow_left₀ hB hlo _))
  rw [← pow_mul,Nat.mul_comm] at hd'
  exact ⟨hx,DefectSystem.mem_steps.mpr (by exact_mod_cast hd'),
    DefectSystem.mem_longSet.mpr ⟨hlong,hl,hspan.trans hbox⟩⟩

/-- One clean center suffices, even if it is outside the window. -/
theorem LocalPilot.of_center (hs : LocalScale B c S.θ) (he : S.ε ≤ c/4)
    (hlo : B ≤ (2:ℝ)^j) (hhi : (2:ℝ)^j ≤ 2*B)
    (hN : (N:ℝ) ≤ B^50) (hbox : N ≤ 2*S.R+1)
    (hnear : ∀ z ∈ sites u N, |z-y| ≤ (2:ℤ)^(100*j))
    (hclean : ¬ S.elementary j (PilotTransfer.translate y P)) :
    LocalPilot S.ε S.A S.θ S.b P u N (localLength B c) := by
  intro z d hl hfit hfail
  obtain ⟨hz,hd,hk⟩ := local_longSet hs he hlo hhi hN hbox hl hfit
  have ho : z - y ∈ DefectSystem.origins 1 j := by
    apply DefectSystem.mem_offsets.mpr
    push_cast
    simpa using abs_le.mp (hnear z hz)
  have hf : longFailure S.A S.b d (localLength B c) (z-y) (PilotTransfer.translate y P) :=
    (long_local _ _ _ _ z (z-y) P (PilotTransfer.translate y P) (fun i _ => by
      unfold PilotTransfer.translate
      congr 1
      ring)).mp hfail
  exact hclean (DefectSystem.long_defect ho hd hk hf)

/-- Cleanliness throughout the window at all scales above the lower
cutoff also supplies the pilot hypothesis. -/
theorem LocalPilot.of_clean {J : Finset ℕ} {g : ℕ}
    (hs : LocalScale B c S.θ) (he : S.ε ≤ c/4)
    (hlo : B ≤ (2:ℝ)^j) (hhi : (2:ℝ)^j ≤ 2*B)
    (hN : (N:ℝ) ≤ B^50) (hbox : N ≤ 2*S.R+1)
    (hj : j ∈ J) (hg : g ≤ 2^j) (hclean : S.CleanOn J g u N P) :
    LocalPilot S.ε S.A S.θ S.b P u N (localLength B c) := by
  intro z d hl hfit hfail
  obtain ⟨hz,hd,hk⟩ := local_longSet hs he hlo hhi hN hbox hl hfit
  have ho : (0:ℤ) ∈ DefectSystem.origins 1 j :=
    DefectSystem.mem_offsets.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg _),Int.natCast_nonneg _⟩
  have hf : longFailure S.A S.b d (localLength B c) 0 (PilotTransfer.translate z P) :=
    (long_local _ _ _ _ z 0 P (PilotTransfer.translate z P) (fun i _ => by
      simp [PilotTransfer.translate])).mp hfail
  exact hclean z hz j hj hg (DefectSystem.long_defect ho hd hk hf)

end
end CarrierCount

#print axioms CarrierCount.LocalPilot.of_center
#print axioms CarrierCount.LocalPilot.of_clean