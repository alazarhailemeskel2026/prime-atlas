import Axis
set_option autoImplicit false
open scoped NumberTheorySymbols
open JacobiTools
namespace NormFactor

theorem clean_after {q : ℕ} {M N X Y r t : ℤ} (ho : q%8=1)
    (xy : IsCoprime X Y) (pe : IsCoprime (scale r t) (M^2+2*N^2))
    (pt : IsCoprime (scale r t) t) :
    clean q (re M N r t+scale r t*X) (re M N r t-scale r t*X)
      (scale r t*Y) (im M N r t) := by
  let m := re M N r t
  let n := im M N r t
  let T := scale r t
  intro p hp neg lp rp py pn
  have no2 := (bad_prime hp ho neg).2
  have prime := Nat.prime_iff_prime_int.mp hp
  change (p:ℤ)∣m+T*X at lp
  change (p:ℤ)∣m-T*X at rp
  have pm : (p:ℤ) ∣ m := by
    have e := dvd_add lp rp
    rw [show m+T*X+(m-T*X)=2*m by ring] at e
    exact (prime.dvd_mul.mp e).resolve_left no2
  have px : (p:ℤ) ∣ T*X := by
    have e := dvd_sub lp rp
    rw [show m+T*X-(m-T*X)=2*(T*X) by ring] at e
    exact (prime.dvd_mul.mp e).resolve_left no2
  have pT : (p:ℤ)∣T := by
    by_contra h
    exact forbid hp xy ((prime.dvd_mul.mp px).resolve_left h)
      ((prime.dvd_mul.mp py).resolve_left h)
  have key : M*m+2*N*n=(M^2+2*N^2)*(r^2-2*t^2) := by
    unfold m n re im
    ring
  have eq : (p:ℤ)∣(M^2+2*N^2)*(r^2-2*t^2) := by
    rw [← key]
    exact dvd_add (dvd_mul_of_dvd_right pm _) (dvd_mul_of_dvd_right pn _)
  have pp := (prime.dvd_mul.mp eq).resolve_left (forbid hp pe pT)
  have d := dvd_sub pT pp
  rw [show T-(r^2-2*t^2)=2*(2*t^2) by unfold T scale;ring] at d
  have e := (prime.dvd_mul.mp ((prime.dvd_mul.mp d).resolve_left no2)).resolve_left no2
  exact forbid hp pt pT (prime.dvd_of_dvd_pow e)

theorem rational_transfer {q : ℕ} {m n x y s : ℤ} (hq : q%8=1) (pos : 1<q)
    (hs : (q:ℤ)∣s^2+2) (norm : m^2+2*n^2=x^2+2*q*y^2)
    (co : IsCoprime (m+x) (q:ℤ)) (ok : clean q (m+x) (m-x) y n)
    (unit : J(m+n*s | q)^2=1) : J(m+n*s | q)=1 := by
  have eq : (m+x)*(m-x)=2*(q*y^2-n^2) := by linear_combination norm
  have id : (m+n*s+x)^2 ≡ 2*(m+x)*(m+n*s) [ZMOD (q:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    rw [show 2*(m+x)*(m+n*s)-(m+n*s+x)^2=(q:ℤ)*(2*y^2)-(s^2+2)*n^2 by
       linear_combination norm]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hs _)
  have z := JacobiTools.congr id
  rw [jacobiSym.pow_left,jacobiSym.mul_left,jacobiSym.mul_left,two1 hq,
    rational_sign pos hq co eq ok,one_mul,one_mul] at z
  have nn : 0 ≤ J(m+n*s | q) := z ▸ sq_nonneg _
  nlinarith only [nn,unit]

/-- Equality of the two norms, with an invertible reduction and a primitive
second representation, forces the sign. The two rotation parameters can be
chosen via a partition of the prime powers dividing q. -/
theorem transfer {q : ℕ} {M N X Y s u : ℤ}
    (pos : 1<q) (ho : q%8=1) (hs : (q:ℤ)∣s^2+2)
    (co : IsCoprime (M+N*s) (q:ℤ)) (qu : IsCoprime (q:ℤ) u)
    (norm : M^2+2*N^2=X^2+2*q*Y^2) (xy : IsCoprime X Y)
    (dv : M^2+2*N^2 ∣ (q:ℤ)*u) : J(M+N*s | q)=1 := by
  obtain ⟨r,t,pq,pt,good⟩ := choose_axis ho co qu norm
  let m := re M N r t
  let n := im M N r t
  let T := scale r t
  have eq : m^2+2*n^2=(T*X)^2+2*q*(T*Y)^2 := by
    calc
      _ = T^2*(M^2+2*N^2) := by unfold m n T re im scale;ring
      _ = _ := by rw [norm];ring
  have rotated : m+n*s ≡ (M+N*s)*(r+t*s)^2 [ZMOD (q:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    rw [show (M+N*s)*(r+t*s)^2-(m+n*s)=(s^2+2)*(M*t^2+2*N*r*t+N*s*t^2)
      by unfold m n re im;ring]
    exact dvd_mul_of_dvd_left hs _
  have id := JacobiTools.congr rotated
  have rt := factor_unit (x:=r) (y:=t) hs pq.of_mul_right_left
  rw [jacobiSym.mul_left,jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp rt),mul_one] at id
  have square : J(m+n*s | q)^2=1 := by
    rw [id]
    exact jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.mp co)
  have clean' := clean_after ho xy (pq.of_isCoprime_of_dvd_right dv) pt
  exact id.symm.trans (rational_transfer ho pos hs eq good clean' square)

#print axioms clean_after
#print axioms transfer
end NormFactor
