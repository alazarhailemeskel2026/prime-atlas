import SumsetModerateCoefficient

/-!
# The two exponent savings for a large persistent weight

The growth hypotheses are explicit finite cardinality inequalities.
In the first case the original length k is retained. In the second,
the new length m is within 1+8M² of k+l from below. Multiplying
through by the positive original cost gives the two ratio estimates
of Section 7 without division.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
noncomputable section
namespace SumsetModerate

variable {M k l m s Z : ℕ} {C : ℝ} {θ : Params}
  {H : Candidate} {b : ℤ} {D : ℕ}

/-- Keep the original progression exactly in this branch. -/
def Keep (M l s Z : ℕ) : Prop := l < 4*M ∨ s + M*(l-1) ≤ Z

theorem threshold (θ : Params) (M : ℕ) (C : ℝ) :
    ∃ K : ℕ, 10*M^2 + 10 ≤ K ∧ ∀ k ≥ K, 20*loss M C ≤ rho θ*k := by
  obtain ⟨n, hn⟩ := exists_nat_gt (20*loss M C / rho θ)
  refine ⟨max (10*M^2+10) n, le_max_left _ _, ?_⟩
  intro k hk
  rw [mul_comm (rho θ)]
  exact (div_le_iff₀ (rho_pos θ)).mp
    (hn.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hk)))

private theorem log_ratio {y : ℝ}
    (he : height H - (1-rho θ)*((m : ℝ)-k) - rho θ*((Z : ℝ)-s) ≤ y) :
    (H.size : ℝ) * progCost θ m Z ≤ progCost θ k s * (2 : ℝ)^y := by
  rw [← height_power, progCost, progCost, ← Real.rpow_add (by norm_num),
    ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [he]

theorem giant_keep (hM : 32 ≤ rho θ*M) (hk : 0 < k)
    (hK : 20*loss M C ≤ rho θ*k) (hst : StableRun θ C H b D l)
    (h₁ : s+k ≤ Z) (h₂ : s+(supp H).card ≤ Z+1) (hkeep : Keep M l s Z) :
    (H.size : ℝ) * progCost θ k Z ≤ progCost θ k s *
      (2 : ℝ)^(-rho θ*((k : ℝ)+(supp H).card)/10) := by
  have hr := rho_pos θ
  have hkp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hℓ : (1 : ℝ) ≤ l := by exact_mod_cast hst.pos
  have hk' : (s : ℝ)+k ≤ Z := by exact_mod_cast h₁
  have hz' : (s : ℝ)+(supp H).card ≤ (Z : ℝ)+1 := by exact_mod_cast h₂
  have hkg := mul_le_mul_of_nonneg_left hk' hr.le
  have hzg := mul_le_mul_of_nonneg_left hz' hr.le
  have hrk := mul_le_mul_of_nonneg_left hkp hr.le
  have hrl := mul_le_mul_of_nonneg_left hℓ hr.le
  have hlen : (l : ℝ) ≤ 4*M + 1 + rho θ/32*((Z : ℝ)-s) := by
    rcases hkeep with hsmall | hlarge
    · have hl : (l : ℝ) ≤ 4*M := by exact_mod_cast hsmall.le
      linarith only [hl, hkg, hrk, hr]
    · have hg := Nat.cast_le (α := ℝ) |>.mpr hlarge
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hst.pos, Nat.cast_one] at hg
      have hg' := mul_le_mul_of_nonneg_left hg hr.le
      have hmul := mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr hℓ)
      linarith only [hg', hmul, Nat.cast_nonneg (α := ℝ) M]
  have hs := hst.bound
  unfold rate sigma at hs
  unfold loss at hK
  apply log_ratio
  linarith only [hs, hK, hlen, hkg, hzg, hrk, hrl, hr, sq_nonneg (M : ℝ)]

theorem giant_change (hc : 0 ≤ C) (hK : 20*loss M C ≤ rho θ*k)
    (hst : StableRun θ C H b D l) (h₂ : s+(supp H).card ≤ Z+1)
    (hgap : 2*s+k+2*l ≤ 2*Z+2) (hm : k+l ≤ m+1+8*M^2) :
    (H.size : ℝ) * progCost θ m Z ≤ progCost θ k s *
      (2 : ℝ)^(-rho θ*((k : ℝ)+deficit H)/20) := by
  have hr := rho_pos θ
  have hr' : rho θ ≤ 1 := by unfold rho; linarith only [xi_le_one θ]
  have hz : (l : ℝ) ≤ (supp H).card := by exact_mod_cast hst.run.card
  have h₁ : (s : ℝ)+(supp H).card ≤ (Z : ℝ)+1 := by exact_mod_cast h₂
  have h₂' : 2*(s : ℝ)+k+2*l ≤ 2*(Z : ℝ)+2 := by exact_mod_cast hgap
  have h₃ : (k : ℝ)+l ≤ (m : ℝ)+1+8*(M : ℝ)^2 := by exact_mod_cast hm
  have h₄ := mul_le_mul_of_nonneg_left h₁ hr.le
  have h₅ := mul_le_mul_of_nonneg_left h₂' hr.le
  have h₆ := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hr')
  have h₇ := mul_le_mul_of_nonneg_left hst.bound
    (show 0 ≤ 1-rho θ/20 by linarith only [hr'])
  have h₈ := mul_nonneg hr.le (sub_nonneg.mpr hz)
  have h₉ := mul_nonneg hr.le h₈
  have h₁₀ := mul_nonneg hr.le hc
  have h₁₁ := mul_nonneg hr.le (sq_nonneg (M : ℝ))
  unfold rate sigma at h₇
  unfold loss at hK
  apply log_ratio
  unfold deficit
  linarith only [h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, hK, hr, hc,
    sq_nonneg (M : ℝ), Nat.cast_nonneg (α := ℝ) M]

#print axioms threshold
#print axioms giant_keep
#print axioms giant_change
end SumsetModerate
