import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
set_option autoImplicit false
open scoped NumberTheorySymbols
namespace JacobiTools

theorem congr {A B : ℤ} {m : ℕ} (e : A ≡ B [ZMOD (m:ℤ)]) : J(A | m) = J(B | m) :=
  jacobiSym.mod_left' e

theorem neg1 {m : ℕ} (h : m%4=1) : J(-1 | m)=1 :=
  (jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega))).trans (ZMod.χ₄_nat_one_mod_four h)

theorem neg3 {m : ℕ} (h : m%4=3) : J(-1 | m) = -1 :=
  (jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega))).trans (ZMod.χ₄_nat_three_mod_four h)

theorem two1 {m : ℕ} (h : m%8=1) : J(2 | m)=1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight]
  simp [show m%2≠0 by omega,h]

theorem two3 {m : ℕ} (h : m%8=3) : J(2 | m) = -1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight]
  simp [show m%2≠0 by omega,h]

/-- Signed quadratic reciprocity, with the denominator on the right positive. -/
theorem signed {m : ℕ} {z : ℤ} (hm : m%2=1) (hz : z%2=1) :
    J(z | m) = if m%4=1 ∨ z%4=1 then J(m | z.natAbs) else -J(m | z.natAbs) := by
  have za := Int.natAbs_eq z
  have h0 : Odd z.natAbs := Nat.odd_iff.mpr (by omega)
  have h1 : J(z | m) = if z = (z.natAbs:ℤ) then J(z.natAbs | m)
      else J(-1 | m)*J(z.natAbs | m) := by
    split
    · rename_i h
      exact congrArg (fun a : ℤ => jacobiSym a m) h
    · rename_i h
      have v : z= -1*(z.natAbs:ℤ) := by omega
      rw [← jacobiSym.mul_left]
      exact congrArg (fun a : ℤ => jacobiSym a m) v
  rw [h1]
  by_cases h : m%4=1
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four' h0 h,neg1 h]
    simp [h]
  · have k : m%4=3 := by omega
    rw [neg3 k]
    by_cases d : z.natAbs%4=1
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four d (Nat.odd_iff.mpr hm)]
      split_ifs <;> omega
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four (by omega : z.natAbs%4=3) k]
      split_ifs <;> omega

theorem symbol_on_divisor {X Y : ℤ} {m k : ℕ}
    (h : (m:ℤ)=X^2+2*Y^2) (hc : IsCoprime X Y) (hd : (k:ℤ) ∣ Y) :
    J(m | k)=1 := by
  have hmod : X^2 ≡ (m:ℤ) [ZMOD (k:ℤ)] := by
    rw [Int.modEq_iff_dvd,h]
    rw [show X^2+2*Y^2-X^2=Y*(2*Y) by ring]
    exact dvd_mul_of_dvd_left hd _
  rw [← congr hmod]
  exact jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp
    (hc.symm.of_isCoprime_of_dvd_left hd).symm)

private theorem pos1 {X Y : ℤ} {m : ℕ}
    (h : (m:ℤ)=X^2+2*Y^2) (hc : IsCoprime X Y) (hm : m%8=1) :
    ∀ k : ℕ, 0 < k → (k:ℤ) ∣ Y → J(k | m)=1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hd
    by_cases he : k%2=1
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr he) (by omega)]
      exact symbol_on_divisor h hc hd
    · have heq : (k:ℤ)=2*((k/2:ℕ):ℤ) := by omega
      have sub : ((k/2:ℕ):ℤ) ∣ Y := by
        rw [heq] at hd
        exact dvd_trans (dvd_mul_left _ _) hd
      rw [heq,jacobiSym.mul_left,two1 hm,ih (k/2) (by omega) (by omega) sub,one_mul]

theorem norm1 {X Y : ℤ} {m : ℕ}
    (h : (m:ℤ)=X^2+2*Y^2) (hc : IsCoprime X Y) (hm : m%8=1) :
    J(Y | m)=1 := by
  by_cases hy : Y=0
  · subst Y
    have dvd : X ∣ 1 := (Int.gcd_eq_one_iff.mp (Int.isCoprime_iff_gcd_eq_one.mp hc)) X
      (dvd_refl _) (dvd_zero _)
    have dv := Int.natCast_dvd.mp (Int.natAbs_dvd.mpr dvd)
    have hx' : X.natAbs = 1 := Nat.eq_one_of_dvd_one dv
    have hx : X=1 ∨ X= -1 := by have := Int.natAbs_eq X;omega
    have : m=1 := by rcases hx with rfl|rfl <;> norm_num at h <;> omega
    rw [this,jacobiSym.one_right]
  have v := pos1 h hc hm Y.natAbs (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hy))
    (Int.natAbs_dvd.mpr (dvd_refl _))
  rcases Int.natAbs_eq Y with e|e
  · exact (congrArg (fun a => jacobiSym a m) e).trans v
  · have e' : Y = -1*(Y.natAbs:ℤ) := by omega
    exact (congrArg (fun a => jacobiSym a m) e').trans (by
      rw [jacobiSym.mul_left,neg1 (by omega : m%4=1),v,one_mul])

theorem norm3 {X Y : ℤ} {m : ℕ}
    (h : (m:ℤ)=X^2+2*Y^2) (hc : IsCoprime X Y) (hm : m%8=3) (hy : Y%2=1) :
    J(Y | m)=if Y%4=1 then 1 else -1 := by
  rw [signed (by omega : m%2=1) hy,
      symbol_on_divisor h hc (Int.natAbs_dvd.mpr (dvd_refl _))]
  simp [show m%4≠1 by omega]

#print axioms norm3
#print axioms norm1
end JacobiTools
