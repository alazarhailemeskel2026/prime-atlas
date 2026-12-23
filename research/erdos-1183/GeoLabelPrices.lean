import GeoLabelAt
import GeoLabelCutoff

/-!
# Polynomial bounds for the single-index cover

The explicit constants here are loose. They are independent of the
length multiplier once m is large enough that k ≤ m². No frequency,
resolution, or dyadic step enters the polynomial loss.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace GeoLabel

open MatrixLabel

variable {m k ℓ : ℕ}

private theorem pad {a b c n : ℕ} (hm : 16 ≤ m) (ha : a ≤ m^n)
    (hb : b ≤ 8) (hc : c ≤ 8) : b*a+c ≤ m^(n+1) := by
  have hp : 0 < m^n := Nat.pow_pos (by omega)
  have h₁ := Nat.mul_le_mul hb ha
  have h₂ := Nat.mul_le_mul_left (m^n) hm
  rw [pow_succ]
  omega

private theorem times {a b n r : ℕ} (ha : a ≤ m^n) (hb : b ≤ m^r) :
    a*b ≤ m^(n+r) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

private theorem floor_bound {a b r : ℕ} (hm : 16 ≤ m)
    (ha : a ≤ m^29) (hb : b ≤ m^3) (hr : r ≤ 3) : floorPrice a b r ≤ m^103 := by
  have h₁ : 2*b+1 ≤ m^4 := pad hm hb (by decide) (by decide)
  have h₂ : 2*(a*(2*b+1))+1 ≤ m^34 :=
    pad hm (times ha h₁) (by decide) (by decide)
  have h₃ : (2*(a*(2*b+1))+1)^r ≤ m^102 := by
    apply (Nat.pow_le_pow_left h₂ r).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h₄ : r+1 ≤ m^1 := by rw [pow_one]; omega
  exact times h₄ h₃

theorem carry_bound (hm : 16 ≤ m) (hk : k ≤ m^2) : carryPrice k ≤ m^103 := by
  apply floor_bound hm _ _ (by decide)
  · exact hk.trans (Nat.pow_le_pow_right (by omega) (by decide))
  · simpa only [one_mul] using pad hm hk (by decide : 1 ≤ 8) (by decide : 1 ≤ 8)

theorem uniform_bound (hm : 16 ≤ m) (hk : k ≤ m^2) : uniformPrice k ≤ m^309 := by
  have hk' := hk.trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 29))
  have h₁ : k+2 ≤ m^3 := by
    simpa only [one_mul] using pad hm hk (by decide : 1 ≤ 8) (by decide : 2 ≤ 8)
  have h₂ : 2*k+3 ≤ m^3 := pad hm hk (by decide) (by decide)
  exact times (carry_bound hm hk)
    (times (floor_bound hm hk' h₁ (by decide : 3 ≤ 3))
      (floor_bound hm hk' h₂ (by decide : 2 ≤ 3)))

theorem adaptive_bound (hm : 16 ≤ m) (hk : k ≤ m^2) (hℓ : ℓ ≤ m^2) :
    adaptivePrice k ℓ ≤ m^206 := by
  have h₁ : ℓ^13 ≤ m^26 := by
    apply (Nat.pow_le_pow_left hℓ 13).trans
    rw [← pow_mul]
  have h₂ : 8*ℓ^13+4 ≤ m^27 := pad hm h₁ (by decide) (by decide)
  have h₃ : 2*k+3 ≤ m^3 := pad hm hk (by decide) (by decide)
  exact times (carry_bound hm hk)
    (floor_bound hm (times hk h₂) h₃ (by decide : 2 ≤ 3))

theorem parity_bound (hm : 16 ≤ m) (hk : k ≤ m^2) :
    carryPrice k * 4 ≤ m^104 := by
  have h : 4 ≤ m^1 := by rw [pow_one]; omega
  exact times (carry_bound hm hk) h

theorem index_bound (hm : 16 ≤ m) (hk : k ≤ m^2) (hℓ : ℓ ≤ m^2) :
    atPrice k ℓ ≤ m^(515 * cap m) := by
  have h₁ : uniformPrice k * adaptivePrice k ℓ ≤ m^515 :=
    times (uniform_bound hm hk) (adaptive_bound hm hk hℓ)
  have h₂ := Nat.pow_le_pow_left h₁ (dim ℓ)
  rw [← pow_mul] at h₂
  have h₃ := dim_cap (by omega) hℓ
  exact (times h₂ (parity_bound hm hk)).trans (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms index_bound
#print axioms parity_bound

end GeoLabel
