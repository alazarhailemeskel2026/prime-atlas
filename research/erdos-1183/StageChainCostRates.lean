import StageChainPowers
import StageRawRates

/-!
# Absorbing table lengths into a scale charge

The cost of a witness table of length at most C m^d, including a
constant bound exp(C) for a separated row's block penalty, is absorbed
by reducing 0.91 to 0.90 or 2.9 to 2.8. Both thresholds are uniform in
the stage index. This permits one common lower scale cutoff.
-/

set_option autoImplicit false
open Finset Filter Real
open LocalDeletion.Marker.Scale (dominate)
open scoped Classical Topology
noncomputable section
namespace StageChain
open StageRaw Powers

def listAllowance (s : ℕ) := (2 : ℝ)^(-((s:ℝ) ^ (2.9:ℝ)))

def multiplier (C : ℝ) (d s : ℕ) := 2 * C * exp C * (s:ℝ)^d

theorem list_le {s : ℕ} (hs : 1 ≤ s) : listAllowance s ≤ allowance s := by
  exact rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hs) (by norm_num)))

theorem multiplier_pos {C : ℝ} (hc : 0 < C) (d : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    0 < multiplier C d s := by
  have h : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  unfold multiplier
  positivity

theorem absorb_poly (d : ℕ) {K a b : ℝ}
    (hK : 0 < K) (ha : 0 < a) (hb : b < a) :
    ∀ᶠ s : ℕ in atTop, K * (s:ℝ)^d * (2:ℝ)^(-((s:ℝ)^a)) ≤ exp (-((s:ℝ)^b)) := by
  obtain ⟨N,hN⟩ := eventually_decay d ha (show (0:ℝ)<1/2 by norm_num) (one_div_pos.mpr hK)
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hu := dominate hb 1 (half_pos hl)
  filter_upwards [eventually_ge_atTop N, tendsto_natCast_atTop_atTop.eventually hu]
    with s hs hu
  let w := (2:ℝ)^(-((1/2) * (s:ℝ)^a))
  have hw : 0 ≤ w := (rpow_pos_of_pos (by norm_num) _).le
  have h₁ : K * (s:ℝ)^d * w ≤ 1 := by
    rw [mul_assoc,mul_comm]
    exact (le_div_iff₀ hK).mp (hN _ hs)
  have h₂ : w ≤ exp (-((s:ℝ)^b)) := by
    unfold w
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),exp_le_exp]
    linarith only [hu]
  have he : (2:ℝ)^(-((s:ℝ)^a)) = w*w := by
    unfold w
    rw [← rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  rw [he,← mul_assoc]
  exact (mul_le_of_le_one_left hw h₁).trans h₂

structure Calibrated (C : ℝ) (d M : ℕ) : Prop where
  one : 1 ≤ C
  ordinary : ∀ s ≥ M, multiplier C d s * (3 * allowance s) ≤ rate s
  sheets : ∀ s ≥ M, multiplier C d s * listAllowance s ≤ fast s

theorem calibrated_eventually {C : ℝ} (hc : 1 ≤ C) (d : ℕ) :
    ∀ᶠ M : ℕ in atTop, Calibrated C d M := by
  have hp : 0 < C := zero_lt_one.trans_le hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (absorb_poly d
    (show 0 < 3 * (2 * C * exp C) by positivity) (show (0:ℝ)<0.91 by norm_num)
    (show (0.9:ℝ)<0.91 by norm_num))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (absorb_poly d
    (show 0 < 2 * C * exp C by positivity) (show (0:ℝ)<2.9 by norm_num)
    (show (2.8:ℝ)<2.9 by norm_num))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop K] with M hn hk
  refine ⟨hc,?_,fun s hs => hK s (hk.trans hs)⟩
  intro s hs
  refine le_trans ?_ (hN s (hn.trans hs))
  unfold multiplier allowance
  exact le_of_eq (by ring)

#print axioms absorb_poly
#print axioms calibrated_eventually

end StageChain