import NormWitness
set_option autoImplicit false
open scoped NumberTheorySymbols
open JacobiTools

namespace NormFactor

/-- Definition (1.2) and the nonempty product requirement. -/
def member (q u : ℕ) : Prop :=
  1<u ∧ ∀ p : ℕ, p.Prime → p ∣ u → Odd p ∧ J(p | q)=1 ∧ J(-2 | p)=1

theorem sq_mod {a x y : ℤ} {p : ℕ} (ha : IsCoprime a (p:ℤ))
    (hy : IsCoprime y (p:ℤ)) (he : (p:ℤ) ∣ x^2-a*y^2) :
    J(a | p)=1 := by
  have id : J(a*y^2 | p)=J(x^2 | p) :=
    JacobiTools.congr (Int.modEq_iff_dvd.mpr he)
  rw [jacobiSym.mul_left, jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp hy),
      mul_one, jacobiSym.pow_left] at id
  rcases jacobiSym.eq_one_or_neg_one (b:=p) (Int.isCoprime_iff_gcd_eq_one.mp ha) with h|h
  · exact h
  · nlinarith only [sq_nonneg J(x | p),id,h]

theorem membership {a b u : ℕ} {x y E F : ℤ} (hq : (a*b)%8=1)
    (v : valid a b u x y E F) : member (a*b) u := by
  obtain ⟨pos,odd,co,xy,ef,ax,eu⟩ := v
  have aco := co.of_mul_left_left
  have ay : IsCoprime (a:ℤ) y := by
    have w := aco.add_mul_right_right (-x^2)
    rw [ax,show (a:ℤ)*x^2+2*b*y^2+ -x^2*a=2*b*y^2 by ring,sq y] at w
    exact w.of_mul_right_right.of_mul_right_right
  have yu : IsCoprime y (u:ℤ) := by
    rw [ax,show 2*(b:ℤ)*y^2=2*b*y*y by ring]
    exact (ay.symm.mul_right xy.symm.pow_right).add_mul_right_right _
  have fu := y_coprime ef eu.symm
  have htwo := (coprime_two odd).symm.neg_left
  refine ⟨by omega,?_⟩
  intro p _ hp
  have pd : (p:ℤ) ∣ (u:ℤ) := by exact_mod_cast hp
  have po : Odd p := by
    obtain ⟨t,ht⟩ := hp
    have uo : u%2=1 := by omega
    rw [ht,Nat.mul_mod] at uo
    apply Nat.odd_iff.mpr
    by_contra ne
    rw [show p%2=0 by omega] at uo
    norm_num at uo
  have neg : J(-2 | p)=1 := by
    apply sq_mod (x:=E) (y:=F) (htwo.of_isCoprime_of_dvd_right pd)
      (fu.of_isCoprime_of_dvd_right pd)
    rw [show E^2- -2*F^2=(u:ℤ) by rw [eu];ring]
    exact pd
  have both : J(-2*((a*b:ℕ):ℤ) | p)=1 := by
    rw [Nat.cast_mul]
    apply sq_mod (x:=(a:ℤ)*x) (y:=y) ((htwo.mul_left co).of_isCoprime_of_dvd_right pd)
      (yu.of_isCoprime_of_dvd_right pd)
    rw [show ((a:ℤ)*x)^2 - -2*(a*b)*y^2=(a:ℤ)*u by rw [ax];ring]
    exact dvd_mul_of_dvd_right pd _
  rw [jacobiSym.mul_left,neg,one_mul] at both
  exact ⟨po,(jacobiSym.quadratic_reciprocity_one_mod_four' po (by omega : (a*b)%4=1)).trans both,neg⟩

#print axioms membership
end NormFactor
