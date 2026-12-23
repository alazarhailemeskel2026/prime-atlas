import MatrixLabelMarked

/-!
# Explicit savings for marked matrix scales

All fractional exponents are checked after raising to the 200th power.
The assumptions on P and F are the integer sides of their defining floor
relations. Thus the slope factor is at most Q^(0.89s), and the entire
nonpolynomial factor is at most Q^(0.91s), up to a displayed polynomial
in T. The same size assumptions imply the unmarked separation threshold.
-/

set_option autoImplicit false

namespace MatrixLabel
noncomputable section

variable {T m s : ℕ} (S : Scale)

theorem Scale.P_le_Q : S.P ≤ S.Q :=
  (Nat.le_mul_of_pos_right S.P S.fpos).trans S.product

theorem Scale.F_le_Q : S.F ≤ S.Q :=
  (Nat.le_mul_of_pos_left S.F S.ppos).trans S.product

theorem Scale.tolerance_pos : 1 ≤ S.tolerance := by
  rw [tolerance,Nat.le_sqrt',Nat.le_div_iff_mul_le S.ppos,one_pow,one_mul]
  exact S.P_le_Q.trans (by rw [sq]; exact Nat.le_mul_of_pos_right _ S.qpos)

theorem Scale.tolerance_pow (hP : S.Q < (S.P+1)^4) :
    S.tolerance^8 ≤ 16*S.Q^7 := by
  have ht : S.tolerance^2*S.P ≤ S.Q^2 := by
    rw [← Nat.le_div_iff_mul_le S.ppos]
    exact Nat.sqrt_le' _
  have hP' : S.Q ≤ 16*S.P^4 := by
    have h := Nat.pow_le_pow_left (show S.P+1 ≤ 2*S.P by have := S.ppos; omega) 4
    rw [mul_pow] at h
    exact hP.le.trans h
  have hc := Nat.pow_le_pow_left ht 4
  rw [mul_pow, ← pow_mul, ← pow_mul] at hc
  apply Nat.le_of_mul_le_mul_right _ S.qpos
  calc
    _ ≤ S.tolerance^8 * (16*S.P^4) := Nat.mul_le_mul_left _ hP'
    _ = 16 * (S.tolerance^8 * S.P^4) := by ring
    _ ≤ 16 * S.Q^8 := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

private theorem tolerance_factor (hP : S.Q < (S.P+1)^4) :
    (2*S.tolerance+1)^200 ≤ 6^200 * S.Q^175 := by
  have h₁ : (2*S.tolerance+1)^8 ≤ 6^8 * S.Q^7 := by
    calc
      _ ≤ (3*S.tolerance)^8 := Nat.pow_le_pow_left (by have := S.tolerance_pos; omega) 8
      _ = 3^8 * S.tolerance^8 := mul_pow _ _ _
      _ ≤ 3^8 * (16*S.Q^7) := Nat.mul_le_mul_left _ (S.tolerance_pow hP)
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
  have h₂ := Nat.pow_le_pow_left h₁ 25
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at h₂
  exact h₂

private theorem witness_factor (hT : 0 < T) (hF : S.F^100 ≤ S.Q) :
    ((2*S.width T+1)^2)^200 ≤ ((9*T)^2)^200 * S.Q^4 := by
  have hp : 1 ≤ T*S.F := Nat.mul_pos hT S.fpos
  have h : 2*S.width T+1 ≤ 9*T*S.F := by unfold Scale.width; linarith
  have h' : (S.F^2)^200 ≤ S.Q^4 := by
    rw [← pow_mul,show 2*200 = 100*4 by rfl,pow_mul]
    exact Nat.pow_le_pow_left hF 4
  calc
    _ ≤ ((9*T*S.F)^2)^200 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h 2) 200
    _ = ((9*T)^2)^200 * (S.F^2)^200 := by rw [mul_pow, mul_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ h'

def markedOverhead (s T : ℕ) := (9*T)^2 * 6^s

/-- The exponent 178/200 of Q^s in the slope count. -/
theorem marked_slope_power (hs : 2 ≤ s) (hT : 0 < T)
    (hP : S.Q < (S.P+1)^4) (hF : S.F^100 ≤ S.Q) :
    (markedPrice S s T)^200 ≤ (markedOverhead s T)^200 * S.Q^(178*s) := by
  have h₁ := witness_factor S hT hF
  have h₂ : ((2*S.tolerance+1)^s)^200 ≤ (6^s)^200 * S.Q^(175*s) := by
    rw [← pow_mul _ s 200,← pow_mul 6 s 200,mul_comm s 200,
      pow_mul _ 200 s,pow_mul 6 200 s,pow_mul S.Q 175 s,← mul_pow]
    exact Nat.pow_le_pow_left (tolerance_factor S hP) s
  rw [markedPrice,mul_pow]
  apply (Nat.mul_le_mul h₁ h₂).trans
  unfold markedOverhead
  rw [mul_mul_mul_comm,← mul_pow,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.qpos (by omega))

/-- The exponent 182/200 after charging the two free coefficient bins. -/
theorem marked_record_power (hs : 2 ≤ s) (hT : 0 < T)
    (hP : S.Q < (S.P+1)^4) (hF : S.F^100 ≤ S.Q) :
    (markedPrice S s T * (S.F^2)^s)^200 ≤
      (markedOverhead s T)^200 * S.Q^(182*s) := by
  have h : ((S.F^2)^s)^200 ≤ S.Q^(4*s) := by
    rw [← pow_mul _ s 200,mul_comm s 200,pow_mul _ 200 s,← pow_mul S.F 2 200,
      show 2*200 = 100*4 by rfl,pow_mul S.F 100 4,pow_mul S.Q 4 s]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hF 4) s
  rw [mul_pow]
  apply (Nat.mul_le_mul (marked_slope_power S hs hT hP hF) h).trans
  rw [mul_assoc,← pow_add,← add_mul]

/-- The same large-Q cutoff suffices both for invertibility of marked
slope multipliers and for the small error needed for Fourier separation. -/
theorem large_scale (hm : 2 ≤ m) (ht : T ≤ m^2) (hF : S.F^100 ≤ S.Q)
    (hq : m^100 < S.Q) :
    (T+1) * S.width T < S.Q ∧
      4 * (S.F : ℝ) * ((T : ℝ)+2) ≤ (S.Q : ℝ) / Real.sqrt S.P := by
  have hp : 1 < S.Q := (one_le_pow₀ (by omega : 1 ≤ m)).trans_lt hq
  have hsq : (m^7*S.F)^2 < S.Q := by
    have h₁ : ((m^7*S.F)^2)^50 ≤ S.Q^8 := by
      rw [← pow_mul,mul_pow,← pow_mul,show 7*(2*50) = 100*7 by rfl,pow_mul]
      exact (Nat.mul_le_mul (Nat.pow_le_pow_left hq.le 7) hF).trans_eq (pow_succ S.Q 7).symm
    by_contra! h
    exact (Nat.pow_lt_pow_right hp (by decide : 8 < 50)).not_ge
      ((Nat.pow_le_pow_left h 50).trans h₁)
  have h₁ : 2 ≤ m^2 := hm.trans (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))
  have h₂ : 8 ≤ m^3 := Nat.pow_le_pow_left hm 3
  have h₃ : 8*m^4*S.F ≤ m^7*S.F := by
    rw [show 7=3+4 by rfl,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₂)
  constructor
  · have h₄ : (T+1)*S.width T ≤ m^7*S.F := by
      apply le_trans _ h₃
      have h₅ : T+1 ≤ 2*m^2 := by omega
      apply le_trans (Nat.mul_le_mul h₅ (Nat.mul_le_mul_right S.F (Nat.mul_le_mul_left 4 ht)))
      exact le_of_eq (by ring)
    exact h₄.trans_lt ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt hsq)
  · have h₄ : 4*S.F*(T+2) ≤ m^7*S.F := by
      apply le_trans _ h₃
      have h₅ : T+2 ≤ 2*m^4 :=
        (show T+2 ≤ 2*m^2 by omega).trans
          (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)))
      exact (Nat.mul_le_mul_left _ h₅).trans_eq (by ring)
    have h₆ : (4*S.F*(T+2))^2*S.P ≤ S.Q^2 :=
      (Nat.mul_le_mul ((Nat.pow_le_pow_left h₄ 2).trans hsq.le) S.P_le_Q).trans_eq (sq _).symm
    have hs := Real.sqrt_pos.mpr (show (0:ℝ) < S.P by exact_mod_cast S.ppos)
    rw [le_div_iff₀ hs,← sq_le_sq₀ (by positivity) (by positivity),mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast h₆

#print axioms marked_slope_power
#print axioms marked_record_power
#print axioms large_scale

end
end MatrixLabel
