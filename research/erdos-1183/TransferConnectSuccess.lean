import TransferConnectModerate
import SumsetModerateSetting
import MaskBandCutoff

/-!
# From estimates for a fixed setting to uniform success

The exposure threshold and mean bound depend only on the pilot
parameters. The scale of the light cut is then fixed once for every
candidate, irrespective of the successful signs or profile. A single
pair of lower thresholds embeds every required pointwise estimate in
a setting with precisely these constants.
-/

set_option autoImplicit false
open Finset Filter PilotTransfer MaskInduction
open SumsetModerate (Constants Setting)
open scoped Classical
noncomputable section

namespace TransferConnect

theorem constants_exist (θ : Params) : Nonempty (Constants θ) := by
  obtain ⟨K,N,C,hK,hKN,hC,hi,he⟩ := SumsetModerate.exposure θ
  obtain ⟨M,hm⟩ := exists_nat_gt (32 / xi θ)
  have hM : 32 ≤ xi θ * M := by
    rw [mul_comm]
    exact (div_le_iff₀ (xi_pos θ)).mp hm.le
  obtain ⟨L,hL,hmean⟩ := SumsetModerate.mean_uniform θ M hM
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (hK.trans_le hKN)
  let κ := min (xi θ / 10^14) (1 / (2*(N:ℝ)))
  have hk : 0 < κ :=
    lt_min (div_pos (xi_pos θ) (by norm_num)) (by positivity)
  have hsep : 2*κ*N ≤ 1 := by
    rw [show 2*κ*N = κ*(2*(N:ℝ)) by ring]
    exact (le_div_iff₀ (by positivity : 0 < 2*(N:ℝ))).mp (min_le_right _ _)
  obtain ⟨r,hr,_,hcut,_⟩ := Band.cutoff_exists hk
  exact ⟨⟨K,N,C,L,M,κ,r,hC,hL,hk,lt_trans (by decide : 0 < 2) hr,
    min_le_left _ _,hcut,hsep,hi,he,hmean⟩⟩

variable {θ : Params}

theorem length_threshold (p : Constants θ) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀,
      10*p.M^2+10 ≤ k ∧ 100000000 ≤ k ∧
      (2*p.K ≤ k ∧ p.N ≤ k) ∧ 1 ≤ p.κ*k := by
  obtain ⟨l,hl⟩ := exists_nat_gt (1/p.κ)
  refine ⟨max (max (10*p.M^2+10) 100000000) (max (max (2*p.K) p.N) l),?_⟩
  intro k hk
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hk
  obtain ⟨ha,hb⟩ := max_le_iff.mp h₁
  obtain ⟨hc,hd⟩ := max_le_iff.mp h₂
  refine ⟨ha,hb,max_le_iff.mp hc,?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ p.κpos).mp (hl.le.trans (Nat.cast_le.mpr hd))

theorem step_threshold (p : Constants θ) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀,
      2*(4*p.M)^2 ≤ d ∧ (10:ℝ)^14 ≤ (d:ℝ)^(0.01:ℝ) ∧
      ∀ k s : ℕ, (d:ℝ)^(-0.001:ℝ) < progCost θ k s →
        (s:ℝ) ≤ (d:ℝ)^(2/10^10:ℝ) := by
  have ht : Tendsto (fun d : ℕ => (d:ℝ)^(0.01:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.01)).comp tendsto_natCast_atTop_atTop
  exact eventually_atTop.mp ((eventually_ge_atTop (2*(4*p.M)^2)).and
    ((ht.eventually (eventually_ge_atTop ((10:ℝ)^14))).and (mask_card θ)))

/-- A uniform bound over all settings with a given choice of constants.
The heterogeneous equality transports that choice along the equality of
the pilot parameters. -/
def Count (θ : Params) (p : Constants θ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Setting, s.S.θ = θ → HEq s.p p →
    (s.H.size:ℝ) ≤ C * s.cost * s.I.n

theorem success_of_count (h : ∀ p : Constants θ, Count θ p) : Successful θ := by
  obtain ⟨p⟩ := constants_exist θ
  obtain ⟨K₀,hk₀⟩ := length_threshold p
  obtain ⟨D₀,hd₀⟩ := step_threshold p
  obtain ⟨C,hC,hbound⟩ := h p
  refine ⟨K₀,D₀,C,hC,?_⟩
  intro S hθ hA Λ P K d₀ hK hD hP hΛ
  subst θ
  intro T a d k I hr hk hd hlong _ _ _ hbox hw hclean z hz H ha hlocal
  obtain ⟨hlen,hlarge,hexp,hreach⟩ := hk₀ k (hK.trans hk)
  obtain ⟨hscale,hpow,hmask⟩ := hd₀ d (hD.trans hd.le)
  let s : Setting := ⟨S,p,P,I,T,a,d,k,z,H,hA,hP,hr,hlen,hlarge,hexp,hreach,
    hmask k T.card hw,hscale,hpow,hbox,hlong,⟨Λ,hΛ d hd hbox,hclean⟩,
    hw.le,hz,ha,hlocal⟩
  exact hbound s rfl HEq.rfl

#print axioms constants_exist
#print axioms step_threshold
#print axioms success_of_count

end TransferConnect
