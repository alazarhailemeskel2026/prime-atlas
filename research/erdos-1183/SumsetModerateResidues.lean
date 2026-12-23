import SumsetModerateRuns
import Mathlib.Data.Nat.ModEq

/-!
# Two residue bounds for progression masks

We work with integer origins and positive natural steps d and D.
Each pair of positive steps admits a common scale g with d = vg,
D = ug, and u,v coprime. The first min(k,u) original terms generate
distinct run endpoints of step D. Subtracting the original mask size
gives the first residue bound. Interchanging the two summands gives
the second. The sets may have arbitrary additional points.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
namespace SumsetModerate

variable {d D g u v k l : ℕ} {T U : Finset ℤ} {a b : ℤ}

/-- D/d in lowest terms, retaining the common scale. -/
structure Reduced (d D g u v : ℕ) : Prop where
  scale : 0 < g
  num : 0 < u
  den : 0 < v
  coprime : Nat.Coprime u v
  step : d = v*g
  other : D = u*g

theorem reduced_exists (hd : 0 < d) (hD : 0 < D) : ∃ g u v, Reduced d D g u v := by
  let g := D.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hD
  have h₁ : D / g * g = D := Nat.div_mul_cancel (Nat.gcd_dvd_left D d)
  have h₂ : d / g * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right D d)
  have hp {x : ℕ} (h : 0 < x) (he : x / g * g = x) : 0 < x / g := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at he
    omega
  exact ⟨g, D/g, d/g, hg, hp hD h₁, hp hd h₂,
    Nat.coprime_div_gcd_div_gcd hg, h₂.symm, h₁.symm⟩

namespace Reduced
variable (r : Reduced d D g u v)
include r

theorem swap : Reduced D d g v u :=
  ⟨r.scale, r.den, r.num, r.coprime.symm, r.other, r.step⟩

theorem scale_le : g ≤ d := by
  rw [r.step]
  exact Nat.le_mul_of_pos_left _ r.den

theorem other_le : D ≤ u*d := r.other.le.trans (Nat.mul_le_mul_left _ r.scale_le)

theorem step_le : d ≤ v*D := r.step.le.trans (Nat.mul_le_mul_left _ r.swap.scale_le)

/-- A collision in the addition table forces the indices in the first
progression to agree modulo u. -/
theorem congruent {i j p q : ℕ} (he : i*d + p*D = j*d + q*D) :
    i ≡ j [MOD u] := by
  have hm : i*d ≡ j*d [MOD D] := by
    unfold Nat.ModEq
    simpa only [Nat.add_mul_mod_self_right] using congrArg (· % D) he
  rw [r.step, r.other, ← mul_assoc, ← mul_assoc] at hm
  exact Nat.ModEq.cancel_right_of_coprime r.coprime
    (Nat.ModEq.mul_right_cancel' r.scale.ne' hm)

/-- Version with translated integer origins. -/
theorem collision {i j p q : ℕ}
    (he : a + (i : ℤ)*d + b + (p : ℤ)*D = a + (j : ℤ)*d + b + (q : ℤ)*D) :
    i ≡ j [MOD u] ∧ p ≡ q [MOD v] := by
  have h : i*d + p*D = j*d + q*D := by
    apply Int.ofNat_inj.mp
    push_cast
    omega
  exact ⟨r.congruent h, r.swap.congruent (by omega : p*D+i*d = q*D+j*d)⟩

theorem endpoint_count {W : Finset ℤ} (R : Runs T W b D l) (ht : Run T k a d) :
    min k u ≤ R.ends.card := by
  apply le_card_of_inj_on_range (fun i => R.endpoint (a + (i : ℤ)*d))
  · exact fun i hi => R.endpoint_mem (ht.2 i (lt_min_iff.mp hi).1)
  · intro i hi j hj he
    exact (r.collision he).1.eq_of_lt_of_lt (lt_min_iff.mp hi).2 (lt_min_iff.mp hj).2

theorem growth (ht : Run T k a d) (hs : Run U l b D) (hl : 0 < l) :
    T.card + min k u * (l-1) ≤ (maskSum T U).card := by
  obtain ⟨R⟩ := runs_exist hl hs T
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (r.endpoint_count R ht)) _).trans R.growth

/-- Both residue bounds, with the subtractions moved to the left. -/
theorem residues (ht : Run T k a d) (hs : Run U l b D) (hk : 0 < k) (hl : 0 < l) :
    T.card + min k u * (l-1) ≤ (maskSum T U).card ∧
    U.card + min l v * (k-1) ≤ (maskSum T U).card := by
  exact ⟨r.growth ht hs hl, by rw [sum_commute]; exact r.swap.growth hs ht hk⟩

end Reduced

#print axioms reduced_exists
#print axioms Reduced.collision
#print axioms Reduced.residues
end SumsetModerate
