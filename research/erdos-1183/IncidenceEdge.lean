import IncidenceScale
import ForcedWordScales

/-!
# The integer matrix cutoff and the high projection

An upper bound on the fixed rounding shift is included in the scale
constant. The actual cutoff m + clog₂ m + shift then lies at most
m^0.75 above m. The information lost in the high projection costs at
most a fixed multiple of m^0.9.
-/

set_option autoImplicit false
open Real
noncomputable section

namespace Incidence.Scale
variable {a C K : ℝ} {m : ℕ} {p : ForcedWord.Config}
variable (s : Incidence.Scale a C m)
include s

theorem logarithm : (Nat.clog 2 m:ℝ) ≤ logb 2 m + 1 := by
  have hm : 0 < m := by have := s.large; omega
  have h : Nat.clog 2 m ≤ Nat.log 2 m + 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  have hh := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity)
    (show (2:ℝ) ^ Nat.log 2 m ≤ m by exact_mod_cast Nat.pow_log_le_self 2 hm.ne')
  rw [logb_pow, logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one] at hh
  exact (Nat.cast_le.mpr h).trans (by rw [Nat.cast_add,Nat.cast_one]; exact add_le_add hh le_rfl)

theorem constant : C ≤ (m:ℝ)^(3/1000:ℝ) := by
  have hm := s.pos
  have e := s.early
  unfold total at e
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ)^(985/1000:ℝ))
  rw [← rpow_add hm,show (3/1000:ℝ)+985/1000 = 988/1000 by norm_num]
  linarith [show 0 ≤ (m:ℝ)^(985/1000:ℝ) by positivity,
    show 0 ≤ (m:ℝ)^(988/1000:ℝ) by positivity]

theorem edge (hs : (p.shift:ℝ) ≤ C) :
    m ≤ p.U m ∧ (p.U m:ℝ) ≤ m+(m:ℝ)^(3/4:ℝ) := by
  have h₁ := one_le_rpow s.one (by norm_num : (0:ℝ) ≤ 3/1000)
  have h₂ := rpow_le_rpow_of_exponent_le s.one (by norm_num : (1/1000:ℝ) ≤ 3/1000)
  have h₃ : 3 * (m:ℝ)^(3/1000:ℝ) ≤ (m:ℝ)^(3/4:ℝ) := by
    refine (mul_le_mul_of_nonneg_right (show 3 ≤ (m:ℝ)^(1/1000:ℝ) by linarith [s.power])
      (by positivity : 0 ≤ (m:ℝ)^(3/1000:ℝ))).trans ?_
    rw [← rpow_add s.pos]
    exact rpow_le_rpow_of_exponent_le s.one (by norm_num)
  unfold ForcedWord.Config.U ForcedWord.edge
  constructor
  · omega
  · push_cast
    linarith only [h₁,h₂,h₃,hs,s.logarithm,s.constant,s.logSmall]

theorem edge_le (hs : (p.shift:ℝ) ≤ C) : p.U m ≤ 2*m := by
  have h := rpow_le_self_of_one_le s.one (by norm_num : (3/4:ℝ) ≤ 1)
  have hh : (p.U m:ℝ) ≤ 2*m := by linarith [(s.edge hs).2]
  exact_mod_cast hh

theorem constant_le (hK : K ≤ C) : K ≤ (m:ℝ) := by
  exact (hK.trans s.constant).trans (rpow_le_self_of_one_le s.one (by norm_num))

theorem high :
    1 ≤ (m:ℝ)^(9/10:ℝ) ∧ (m:ℝ)^(9/10:ℝ) ≤ m :=
  ⟨one_le_rpow s.one (by norm_num),rpow_le_self_of_one_le s.one (by norm_num)⟩

theorem projection_cost (hC : 0 ≤ C) (hK : 2*K ≤ C) :
    K*((m:ℝ)^(3/4:ℝ) + (m:ℝ)^(9/10:ℝ)) ≤ C*(m:ℝ)^(9/10:ℝ) := by
  have h := rpow_le_rpow_of_exponent_le s.one (by norm_num : (3/4:ℝ) ≤ 9/10)
  have h' : K ≤ C/2 := by linarith
  refine (mul_le_mul h' (show (m:ℝ)^(3/4:ℝ) + (m:ℝ)^(9/10:ℝ) ≤
    2*(m:ℝ)^(9/10:ℝ) by linarith) (by positivity) (by positivity)).trans_eq ?_
  ring

#print axioms logarithm
#print axioms constant
#print axioms edge
#print axioms edge_le
#print axioms projection_cost
end Incidence.Scale
