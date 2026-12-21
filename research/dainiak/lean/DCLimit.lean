import DCTopology
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The real-variable limit in the conjecture. -/
namespace DC
open Filter Topology

private theorem ratio_limit (b : ℕ → ℕ)
    (hb : ∀ k, 0 < k → 2*Nat.clog 2 k ≤ b k ∧
      b k ≤ 2*Nat.log 2 k + 32*Nat.sqrt (Nat.log 2 k) + 28) :
    Tendsto (fun k : ℕ => (b k : ℝ) / (2 * Real.logb 2 (k : ℝ))) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let a := n+1
  have ha : 0 < (a:ℝ) := by exact_mod_cast (Nat.succ_pos n)
  have hε' : 1 / (a:ℝ) < ε := by simpa [a] using hn
  filter_upwards [eventually_ge_atTop (2^((30*a)^2)), eventually_ge_atTop 2] with k hk hk'
  have hpos : 1 < (k:ℝ) := by exact_mod_cast show 1 < k by omega
  have hℓ : 0 < 2 * Real.logb 2 (k : ℝ) :=
    mul_pos (by norm_num) (Real.logb_pos (by norm_num) hpos)
  obtain ⟨hl,hu⟩ := effective (Nat.succ_pos n) hk (hb k (by omega))
  have hc : Real.logb 2 (k : ℝ) ≤ (Nat.clog 2 k : ℝ) := by
    rw [← Real.natCeil_logb_natCast]
    norm_num
    exact Nat.le_ceil _
  have hf : (Nat.log 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    simpa using Real.natLog_le_logb k 2
  have hlo : 1 ≤ (b k : ℝ) / (2 * Real.logb 2 (k : ℝ)) := by
    rw [le_div_iff₀ hℓ, one_mul]
    exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)).trans (by exact_mod_cast hl)
  have hhi : (a:ℝ) * b k ≤ ((a:ℝ)+1)*(2 * Real.logb 2 (k : ℝ)) := by
    calc
      _ ≤ ((a:ℝ)+1)*(2 * (Nat.log 2 k : ℝ)) := by exact_mod_cast hu
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hf (by norm_num)) (by positivity)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  apply lt_of_le_of_lt _ hε'
  rw [sub_le_iff_le_add]
  rw [show (1:ℝ) / a + 1 = ((a:ℝ)+1)/a by
    rw [add_div, div_self ha.ne',add_comm]]
  rw [div_le_div_iff₀ hℓ ha, mul_comm (b k : ℝ)]
  exact hhi

theorem dainiak_limit :
    Tendsto (fun k : ℕ => (B k : ℝ) / (2 * Real.logb 2 (k : ℝ))) atTop (𝓝 1) := by
  exact ratio_limit B (fun _ h => bounds h)

theorem topology_limit :
    Tendsto (fun k : ℕ => (M k : ℝ) / Real.logb 2 (k : ℝ)) atTop (𝓝 1) := by
  have h := ratio_limit (fun k => 2*M k) (by
    intro k hk
    obtain ⟨hl,hu⟩ := topology_bounds hk
    dsimp only
    omega)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] using h

#print axioms dainiak_limit
#print axioms topology_limit
end DC
