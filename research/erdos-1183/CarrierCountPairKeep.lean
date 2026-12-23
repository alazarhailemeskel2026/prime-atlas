import CarrierCountPairActive
import CarrierCountPairTests
import CarrierCountPairArithmetic

/-!
# What an unmarked active level retains

One center outside the enlarged bad event gives cleanliness on
the entire smaller neighborhood, including all the required step
sizes. The same structural success supplies the singleton mask
width and the active ideal count, with the latter keeping the
small exponent ν.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real PilotTransfer MaskInduction
open scoped Classical
noncomputable section

variable {S : DefectSystem} {Λ : Finset ℕ} {c ν w A : ℝ} {P : Profile}
  {T D : Finset ℤ} {a u l : ℤ} {m M i j k N d : ℕ} {z : Signs} {b : Bool}
  {H : Candidate} {J : Finset H.carrier}

private theorem index_near {e : ℕ} (he : (dyadic k)^(0.06:ℝ) ≤ e) (hi : e ≤ 2^i) :
    k ≤ 100*i := by
  have he' : (dyadic k)^((1:ℝ)/100) ≤ dyadic i :=
    (rpow_le_rpow_of_exponent_le (dyadic_one _) (by norm_num : (1:ℝ)/100 ≤ 0.06)).trans
      (he.trans ((Nat.cast_le.mpr hi).trans_eq (dyadic_cast _)))
  have ht := pow_le_pow_left₀ (rpow_nonneg (dyadic_pos _).le _) he' 100
  rw [← rpow_mul_natCast (dyadic_pos _).le,show (1:ℝ)/100*((100:ℕ):ℝ)=1 by norm_num,
    rpow_one] at ht
  unfold dyadic at ht
  rw [← pow_mul,Nat.mul_comm] at ht
  by_contra! hl
  exact ht.not_gt (pow_lt_pow_right₀ (by norm_num) hl)

private theorem offset_near {x : ℤ} (hk : 2 ≤ dyadic k)
    (hx : |x-(u+a)| ≤ 3*((((2^k)^2:ℕ)):ℤ)) :
    x-(u+a) ∈ DefectSystem.offsets (2^(10*k)) := by
  have hk' : 2 ≤ (2:ℕ)^k := by
    unfold dyadic at hk
    exact_mod_cast hk
  have hh : 3 * (((2:ℕ)^k)^2) ≤ 2^(10*k) := by
    rw [Nat.mul_comm 10 k,pow_mul,show (10:ℕ)=8+2 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (le_trans (by decide : 3 ≤ (2:ℕ)^8)
      (Nat.pow_le_pow_left hk' _))
  exact DefectSystem.mem_offsets.mpr (abs_le.mp (hx.trans (by exact_mod_cast hh)))

theorem near_clean (hk : 2 ≤ dyadic k)
    (hbad : ¬S.bad Λ k (PilotTransfer.translate (u+a) P))
    {e : ℕ} (he : (dyadic k)^(0.06:ℝ) ≤ e) {x : ℤ}
    (hx : |x-(u+a)| ≤ 3*((((2^k)^2:ℕ)):ℤ)) :
    S.Clean Λ e (PilotTransfer.translate x P) := by
  intro i hi hd hf
  refine hbad ⟨_,offset_near hk hx,i,hi,index_near he hd,?_⟩
  have heq : PilotTransfer.translate (x-(u+a)) (PilotTransfer.translate (u+a) P) =
      PilotTransfer.translate x P := by
    funext z
    unfold PilotTransfer.translate
    congr 1
    ring
  rw [heq]
  exact DefectSystem.elementary_enlarged hf

theorem PairGrid.keep (g : PairGrid S Λ c ν P T D a u m M) (hk : m ≤ k) (hk' : k < M)
    (ht : (dyadic k)^(-0.001:ℝ) ≤ w → (T.card:ℝ) ≤ (dyadic k)^(0.0005:ℝ))
    (z : Signs) (H : Candidate) {l : ℤ} {N : ℕ} (hh : H.Admissible l N (masked T S.b z))
    (hN : (N:ℝ) ≤ M * ν) (J : Finset H.carrier) (hJ : J ∈ WeightedPoset.ideals H.carrier)
    (hu : center H J = u) (hr : largest H J < 2^(k+1))
    (hn : ¬dropPair S Λ P T a u ν w k M z) :
    KeptAt S Λ P T a u ν w k z H J := by
  unfold dropPair at hn
  obtain ⟨hw,hb,hs,he⟩ := (show (dyadic k)^(-0.001:ℝ) ≤ w ∧
      ¬S.bad Λ k (PilotTransfer.translate (u+a) P) ∧ stop u a S.b ν k M z ≤ k ∧
      ¬PilotTransfer.exceptional P T u S.b (dyadic_one k) z from by
        simpa only [not_or,not_lt] using hn)
  have hp : passes u a S.b ν k z := stop_passes hs hk'
  have ht' : stop u a S.b ν k M z = k := le_antisymm hs stop_lower
  have hx := g.active_stop hk hh hN hJ hu hr
  rw [ht'] at hx
  refine ⟨hw,ht hw,hx,?_,fun _ h₁ _ h₂ => near_clean (g.scales k hk).large hb h₁ h₂⟩
  refine ⟨one_le_pow₀ (by decide),?_,?_⟩
  · rw [dyadic_cast]
    have hm := Controls.maskWidth (T := {a}) (mem_singleton_self _)
      (rpow_nonneg (dyadic_pos _).le _) hp
    exact hm.trans (rpow_le_rpow_of_exponent_le (dyadic_one _)
      (show ν ≤ 0.001 by linarith [g.tiny]))
  · rw [dyadic_cast]
    exact fun _ => he

end
end CarrierCount

#print axioms CarrierCount.near_clean
#print axioms CarrierCount.PairGrid.keep