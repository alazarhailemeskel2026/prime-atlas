import GeoLabelAux
import GeoLabelPeriod

/-!
# Dyadic auxiliary coordinates

At a prescribed slow letter a dyadic bin through U is determined
by the site modulo 2^(C U). At higher indices equality of the
retained roundings suffices for agreement of the selected frequency
and of the rounded argument. The labels are literal coordinates on
the finite interval [0,N).
-/

set_option autoImplicit false
open GeoLabel
open scoped Classical
noncomputable section

namespace ForcedWord
namespace Through

variable {β : Type} {c : Config} {N C J : ℕ} {slow : ℕ → β} {F : Aux β}

structure Grid (c : Config) (N C J : ℕ) (slow : ℕ → β) (F : Aux β) : Prop where
  large : 9 ≤ C
  geo : ∀ j ≥ J, c.retained (GeoLabel.index j)
  dyadic : ∀ j ≥ F.first, c.retained (2^j)
  discrete : ∀ j ≥ F.first, ∀ n < N, ∃ a : ℤ, F.theta j (slow n) * (2:ℝ)^(C*2^j) = a
  depends : ∀ j ≥ F.first, ∀ x < N, ∀ y < N,
    (∀ l, c.retained (l+1) → 2^j ≤ l+1 → cell l x = cell l y) →
    F.theta j (slow x) = F.theta j (slow y)

namespace Grid

variable (g : Grid c N C J slow F) {x y j U : ℕ}

include g in
theorem high_label (j : ℕ) (hj : F.first ≤ j) (x : ℕ) (hx : x < N) (y : ℕ) (hy : y < N)
    (he : ∀ l, c.retained (l+1) → 2^j ≤ l+1 → cell l x = cell l y) :
    F.label slow j x = F.label slow j y := by
  have hr : nearest ((x:ℝ)/grid (2^j)) = nearest ((y:ℝ)/grid (2^j)) := by
    have hp : 1 ≤ (2:ℕ)^j := Nat.pow_pos (by decide)
    have ht := Nat.sub_add_cancel hp
    have hc := he _ (show c.retained (2^j-1+1) by rw [ht]; exact g.dyadic j hj) ht.ge
    have e := (nearest_cell (2^j-1) x).trans
      ((congrArg Nat.cast hc).trans (nearest_cell (2^j-1) y).symm)
    rwa [ht] at e
  simp only [Aux.label, g.depends j hj x hx y hy he, hr]

private theorem phase {ℓ v : ℕ} {t : ℝ} {a : ℤ} (h : ℓ ≤ v)
    (ht : t * 2^v = a) (n : ℕ) :
    Int.fract (t * gridRound (grid ℓ) (n:ℝ)) =
      Int.fract (t * gridRound (grid ℓ) (↑(n % 2^v):ℝ)) := by
  have he := round_power_add h (n % 2^v) (n / 2^v)
  rw [Nat.mod_add_div] at he
  have hm : t * ((2:ℝ)^v * ↑(n / 2^v : ℕ)) = ((a * (↑(n / 2^v : ℕ):ℤ):ℤ):ℝ) := by
    rw [← mul_assoc,ht,Int.cast_mul,Int.cast_natCast]
  rw [he,mul_add,hm,Int.fract_add_intCast]

include g in
theorem low_label (hx : x < N) (he : slow x = slow y) (hu : 2^j ≤ U)
    (hr : x % 2^(C*U) = y % 2^(C*U)) :
    F.label slow j x = F.label slow j y := by
  by_cases hj : F.first ≤ j
  · obtain ⟨a,ha⟩ := g.discrete j hj x hx
    have hp : 2^j ≤ C*2^j := Nat.le_mul_of_pos_left _ (by have := g.large; omega)
    have hv : C*2^j ≤ C*U := Nat.mul_le_mul_left _ hu
    let b := a * (2:ℤ)^(C*U-C*2^j)
    have hb : F.theta j (slow x) * (2:ℝ)^(C*U) = b := by
      unfold b
      rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← ha,mul_assoc,← pow_add,Nat.add_sub_of_le hv]
    have hm := (phase (hp.trans hv) hb x).trans
      ((congrArg (fun z : ℕ => Int.fract (F.theta j (slow x) * gridRound (grid (2^j)) z)) hr).trans
        (phase (hp.trans hv) hb y).symm)
    unfold gridRound at hm
    simp only [Aux.label,hj,if_true,← he,mul_assoc,hm]
  · simp [Aux.label,hj]

#print axioms high_label
#print axioms low_label

end Grid
end Through
end ForcedWord
