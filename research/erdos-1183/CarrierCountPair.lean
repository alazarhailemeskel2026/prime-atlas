import CarrierCountPairKeep
import CarrierCountPairSharp
import CarrierCountPairCount

/-!
# Single-center exceptional charges and retained levels

These are the local estimates in parts (i) and (ii) of the costs
lemma. The low levels have one aggregate charge. For large levels
the exceptional charge at index k includes a summable factor
2^(-.002 k). The large-mass estimate with saving d^(-10) covers
all scales below d^25 in one charge. Each estimate is conditional
on a fixed profile and a finite sign domain.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real PilotTransfer MaskInduction
open scoped Classical
noncomputable section

variable {S : DefectSystem} {Λ : Finset ℕ} {c ν w A : ℝ} {P : Profile}
  {T D : Finset ℤ} {a u l : ℤ} {m M i j k N d : ℕ} {z : Signs} {b : Bool}
  {H : Candidate} {J : Finset H.carrier}

variable (g : PairGrid S Λ c ν P T D a u m M)
include g

theorem PairGrid.exponent : 2*ν + 4*S.ε ≤ 0.001 := by
  linarith [g.tiny,g.params.eps]

theorem PairGrid.small (h : PairInput S P Λ T a (2^m) A w) (ha : 1 ≤ A) :
    PairBound S P T D u ν M (pairCharge u a S.b ν T m M)
      (10000 * √A * w * dyadic m * S.weight Λ (PilotTransfer.translate (u+a) P))
      (fun _ r _ => r < 2^(m+1)) := by
  refine ⟨pair_nonneg _ _ _ _ _ _ _,?_,?_⟩
  · have he := h.paid (t := 1) (s := 2*ν) ha (dyadic_one m) (dyadic_cast m).le
      (by linarith [g.exponent]) (.inl (by linarith [g.exponent])) (g.pairMean le_rfl)
    rwa [rpow_one] at he
  · intro z H l N hh hN E he hf
    exact g.controls le_rfl hh hN he hf

theorem PairGrid.removal (hk : m ≤ k) (hk' : k < M)
    (h : PairInput S P Λ T a (2^k) A w) (ha : 1 ≤ A)
    (ht : (dyadic k)^(-0.001:ℝ) ≤ w → (T.card:ℝ) ≤ (dyadic k)^(0.0005:ℝ)) :
    PairBound S P T D u ν M (removedCharge S Λ P T a u ν w k M)
      (10000 * √A * w * (dyadic k)^(-0.002:ℝ) * S.weight Λ (PilotTransfer.translate (u+a) P))
      (fun z r _ => r < 2^(k+1) ∧ dropPair S Λ P T a u ν w k M z) := by
  refine ⟨?_,?_,?_⟩
  · intro z
    unfold removedCharge
    split
    · exact pair_nonneg _ _ _ _ _ _ _ _
    · exact le_rfl
  · by_cases hc : w < (dyadic k)^(-0.001:ℝ) ∨
        S.bad Λ k (PilotTransfer.translate (u+a) P)
    · have h₀ : siteMean P D (removedCharge S Λ P T a u ν w k M) ≤
          siteMean P D (pairCharge u a S.b ν T k M) := by
        apply siteMean_mono g.prob
        intro z
        unfold removedCharge
        split
        · exact le_rfl
        · exact pair_nonneg _ _ _ _ _ _ _ _
      refine h₀.trans (h.paid (s := 2*ν) ha (dyadic_one k) (dyadic_cast k).le
        (by linarith [g.exponent]) (.inr ?_) (g.pairMean hk))
      exact hc.imp (fun h' => h'.le) (dyadic_weight (g.band k hk hk'))
    · obtain ⟨hw,hb⟩ := not_or.mp hc
      have hw' := le_of_not_gt hw
      exact h.paid (s := -2) ha (dyadic_one k) (dyadic_cast k).le
        (by linarith [g.exponent,g.params.pos]) (.inl (by linarith [g.exponent,g.params.pos]))
        (g.markedMean hk hk' hw' (ht hw') hb)
  · intro z H l N hh hN E he hf
    exact g.removed_controls hk hh hN he hf

theorem PairGrid.giant_dyadic (hd : 2 ≤ d) (hk : m ≤ firstIndex (d^25))
    (h : PairInput S P Λ T a (d^25) A w) (ha : 1 ≤ A) :
    PairBound S P T D u ν M (giantCharge u a S.b ν T d M)
      (10000 * √A * w * (d:ℝ)^(-10:ℝ) * S.weight Λ (PilotTransfer.translate (u+a) P))
      (fun _ r q => r < 2*d^25 ∧ d^40 < q) := by
  let k := firstIndex (d^25)
  have he : (d:ℝ) > 0 := by exact_mod_cast (show 0 < d by omega)
  have hl : ((d^25:ℕ):ℝ) ≤ dyadic k :=
    (first_bounds (one_le_pow₀ (show 1 ≤ d by omega) (n := 25))).1
  have hf := zero_lt_one.trans_le (S.one_le_weight Λ (PilotTransfer.translate (u+a) P))
  refine ⟨tail_nonneg _ _ _ _ _ _ _,?_,?_⟩
  · have hh := g.tailMean hk
    have hh' : siteMean P D (tailCharge u a S.b ν T k M) ≤
        3 * (dyadic k)^(-2:ℝ) * S.weight Λ (PilotTransfer.translate (u+a) P)^(0.1:ℝ) *
        √(maskProduct P T S.b u) :=
      hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (rpow_nonneg (dyadic_pos _).le _))
        (rpow_nonneg hf.le _)) (sqrt_nonneg _))
    have hb := h.paid (t := -0.4) (s := -2) ha (dyadic_one k) hl
      (by linarith [g.exponent,g.params.pos]) (.inl (by linarith [g.exponent,g.params.pos])) hh'
    have ho : (dyadic k)^(-0.4:ℝ) ≤ (d:ℝ)^(-10:ℝ) := by
      rw [Nat.cast_pow] at hl
      refine le_trans (rpow_le_rpow_of_nonpos (by positivity) hl (by norm_num : (-0.4:ℝ) ≤ 0)) ?_
      rw [← rpow_natCast_mul he.le,show ((25:ℕ):ℝ)*(-0.4) = -10 by norm_num]
    have hw := h.cost
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ho (by positivity)) hf.le)
  · intro z H l N hh hN E he' hf'
    exact g.giant_controls hd hk hh hN he' hf'

theorem PairGrid.giant (hd : 2 ≤ d) (hk : m ≤ firstIndex (d^25))
    (h : PairInput S P Λ T a (d^25) A w) (ha : 1 ≤ A) :
    PairBound S P T D u ν M (giantCharge u a S.b ν T d M)
      (10000 * √A * w * (d:ℝ)^(-10:ℝ) * S.weight Λ (PilotTransfer.translate (u+a) P))
      (fun _ r q => r < d^25 ∧ d^40 < q) := by
  have hg := g.giant_dyadic hd hk h ha
  refine ⟨hg.positive,hg.mean,?_⟩
  intro z H l N hh hN E he hf
  refine hg.controls z H hh hN E he ?_
  intro J hJ
  obtain ⟨hu,hr,hq⟩ := hf J hJ
  exact ⟨hu,by omega,hq⟩

theorem PairGrid.service : PairService S Λ c ν P T D a u m M :=
  ⟨fun h₁ h₂ h₃ h₄ h₅ => g.removal h₁ h₂ h₃ h₄ h₅,fun h₁ h₂ => g.small h₁ h₂,
    fun h₁ h₂ h₃ h₄ => g.giant h₁ h₂ h₃ h₄,fun h₁ h₂ h₃ => g.keep h₁ h₂ h₃⟩

end
end CarrierCount

#print axioms CarrierCount.PairGrid.small
#print axioms CarrierCount.PairGrid.removal
#print axioms CarrierCount.PairGrid.giant_dyadic
#print axioms CarrierCount.PairGrid.giant
#print axioms CarrierCount.PairGrid.keep
#print axioms CarrierCount.PairGrid.service