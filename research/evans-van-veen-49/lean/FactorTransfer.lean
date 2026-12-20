import Transfer
set_option autoImplicit false
open scoped NumberTheorySymbols
open JacobiTools
namespace NormFactor

theorem member_odd {q u : ℕ} (mem : member q u) : u%2=1 := by
  by_contra h
  have d : 2 ∣ u := by omega
  have := Nat.odd_iff.mp (mem.2 2 Nat.prime_two d).1
  omega

theorem member_coprime {q u : ℕ} (hq : q ≠ 0) (mem : member q u) : IsCoprime (q:ℤ) (u:ℤ) := by
  apply coprime_at_primes
  intro p hp dq du
  have pqu : p ∣ u := by exact_mod_cast du
  have j := (mem.2 p hp pqu).2.1
  have gcd : (p:ℤ).gcd (q:ℤ)=1 := by
    by_contra bad
    have z := (jacobiSym.eq_zero_iff (a:=(p:ℤ)) (b:=q)).mpr ⟨hq,bad⟩
    omega
  exact forbid hp (Int.isCoprime_iff_gcd_eq_one.mpr gcd) (dvd_refl _) dq

theorem unit_of_equal {q : ℕ} {x : ℤ} (pos : 1<q) (e : J(x | q)^2=1) :
    IsCoprime x (q:ℤ) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra bad
  have z := (jacobiSym.eq_zero_iff (a:=x) (b:=q)).mpr ⟨by omega,bad⟩
  rw [z] at e
  norm_num at e

theorem odd_sign_unit {a b : ℕ} {A B : ℤ} (ho : (a*b)%8=1)
    (hc : IsCoprime A B) (norm : A^2+2*B^2=(a:ℤ)*b) :
    J(2*A | a)^2=1 := by
  have odd : (a:ℤ)%2=1 := by have := (odds ho).1;omega
  have oa : A%2=1 := by
    have e : ((a*b:ℕ):ℤ)=A^2+2*B^2 := by rw [Nat.cast_mul,norm]
    exact (norm_odd e (by omega)).1
  have aq : IsCoprime A ((a:ℤ)*b) := by
    rw [← norm,add_comm,show A^2=A*A by ring]
    exact ((coprime_two oa).mul_right hc.pow_right).add_mul_right_right _
  exact jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.mp
    ((coprime_two odd).symm.mul_left aq.of_mul_right_left))

/-- Use the factor of the prescribed norm to switch the sign from E+Fs to C+Ds.
The three coprimality hypotheses have explicit arithmetic origins. -/
theorem compare_signs {q : ℕ} {a b C D E F x y u s : ℤ} (pos : 1<q)
    (ho : q%8=1) (hs : (q:ℤ) ∣ s^2+2)
    (eq : (q:ℤ)=a*b) (cd : a=C^2+2*D^2)
    (unit : J(C+D*s | q)^2=1)
    (v : valid a b u x y E F) :
    J(E+F*s | q)=J(C+D*s | q) := by
  obtain ⟨_,_,co,xy,_,ax,ef⟩ := v
  have qu : IsCoprime (q:ℤ) u := by rw [eq];exact co
  let M := C*E-2*D*F
  let N := C*F+D*E
  have norm : M^2+2*N^2=a*u := by unfold M N;rw [ef,cd];ring
  have norm' : M^2+2*N^2=(a*x)^2+2*q*y^2 := by rw [norm,ax,eq];ring
  have div : M^2+2*N^2 ∣ (q:ℤ)*u := by rw [norm,eq];exact ⟨b,by ring⟩
  have ay : IsCoprime a y := by
    have w := co.of_mul_left_left.add_mul_right_right (-x^2)
    rw [ax,show a*x^2+2*b*y^2+ -x^2*a=2*b*y^2 by ring,sq y] at w
    exact w.of_mul_right_right.of_mul_right_right
  have e : (q:ℤ) ∣ M+N*s-(C+D*s)*(E+F*s) := by
    rw [show M+N*s-(C+D*s)*(E+F*s)=(s^2+2)*(-D*F) by unfold M N;ring]
    exact dvd_mul_of_dvd_left hs _
  have efc : IsCoprime (E+F*s) (q:ℤ) := factor_unit hs (by rw [← ef];exact qu.symm)
  have mn := unit_congr ((unit_of_equal pos unit).mul_left efc) e
  have sign := transfer pos ho hs mn qu norm' (ay.mul_left xy) div
  have jc : J((C+D*s)*(E+F*s) | q)=J(M+N*s | q) :=
    JacobiTools.congr (Int.modEq_iff_dvd.mpr e)
  rw [jacobiSym.mul_left,sign] at jc
  linear_combination J(C+D*s | q)*jc-J(E+F*s | q)*unit

#print axioms compare_signs
#print axioms member_coprime
end NormFactor
