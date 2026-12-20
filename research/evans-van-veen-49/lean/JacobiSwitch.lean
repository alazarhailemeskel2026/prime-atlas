import Numerators
set_option autoImplicit false
open scoped NumberTheorySymbols
open JacobiTools
namespace NormFactor

theorem primitive_product {A B E F q u : ℤ} (ab : IsCoprime A B) (ef : IsCoprime E F)
    (rel : IsCoprime q u) (nq : A^2+2*B^2=q) (nu : E^2+2*F^2=u) :
    IsCoprime (A*E-2*B*F) (A*F+B*E) ∧ IsCoprime (A*F+B*E) (q*u) := by
  let H := A*F+B*E
  let G := A*E-2*B*F
  have b := (y_coprime ab nq).symm
  have f := (y_coprime ef nu).symm
  have key : H*(B*E-A*F)=u*B^2-F^2*q := by unfold H;rw [← nq,← nu];ring
  have a : IsCoprime q H := by
    have aux : IsCoprime q (H*(B*E-A*F)) := by
      rw [key,sub_eq_add_neg,← neg_mul]
      exact (rel.mul_right b.pow_right).add_mul_right_right _
    exact aux.of_mul_right_left
  have c : IsCoprime u H := by
    have aux : IsCoprime u (H*(A*F-B*E)) := by
      rw [show H*(A*F-B*E)=q*F^2+(-B^2)*u by unfold H;rw [← nq,← nu];ring]
      exact (rel.symm.mul_right f.pow_right).add_mul_right_right _
    exact aux.of_mul_right_left
  have both := a.mul_left c
  refine ⟨?_,both.symm⟩
  rw [show q*u=G^2+2*H^2 by unfold G H;rw [← nq,← nu];ring] at both
  have h : IsCoprime (G^2) H := by
    simpa only [show G^2+2*H^2+(-2*H)*H=G^2 by ring] using both.add_mul_right_left (-2*H)
  rw [sq] at h
  exact h.of_mul_left_left

/-- The authors' reciprocity step at coprime primitive norms. -/
theorem interchange {A B E F s z : ℤ} {q u : ℕ}
    (ab : IsCoprime A B) (ef : IsCoprime E F) (rel : IsCoprime (q:ℤ) (u:ℤ))
    (nq : A^2+2*B^2=(q:ℤ)) (nu : E^2+2*F^2=(u:ℤ)) (hq : q%8=1) (hu : u%2=1)
    (hn : (A+B)%4=1) (hs : (q:ℤ) ∣ A-s*B) (hz : (u:ℤ) ∣ E-z*F) :
    J(A+B*z | u) = J(E+F*s | q) := by
  let H := A*F+B*E
  obtain ⟨prod,unit⟩ := primitive_product ab ef rel nq nu
  have nprod : ((q*u:ℕ):ℤ) = (A*E-2*B*F)^2 + 2*H^2 := by
    unfold H
    rw [Nat.cast_mul,← nq,← nu]
    ring
  obtain ⟨_,hb⟩ := norm_odd nq.symm (by omega)
  obtain ⟨ho,par⟩ := norm_odd nu.symm hu
  have aux : J(H | q*u) = J(F | u) := by
    have mod : (q*u)%8=u%8 := by rw [Nat.mul_mod,hq,one_mul,Nat.mod_mod]
    rcases par with ⟨h,_⟩ | ⟨h,k⟩
    · rw [norm1 nprod prod (by omega),norm1 nu.symm ef h]
    · have dif : 4 ∣ H-F := by
        have h1 : 4 ∣ A+B-1 := by omega
        have h2 : 2 ∣ B := by omega
        have h3 : 2 ∣ E-F := by omega
        rw [show H-F=(A+B-1)*F+B*(E-F) by unfold H;ring]
        exact dvd_add (dvd_mul_of_dvd_left h1 _) (show (2:ℤ)*2 ∣ _ from mul_dvd_mul h2 h3)
      rw [norm3 nprod prod (by omega) (by omega),norm3 nu.symm ef h k,
        show H%4=F%4 by omega]
  have j1 : J(H | q)=J(E+F*s | q) := by
    have m : (E+F*s)*B ≡ H [ZMOD (q:ℤ)] := by
      rw [Int.modEq_iff_dvd,show H-(E+F*s)*B=(A-s*B)*F by unfold H;ring]
      exact dvd_mul_of_dvd_left hs _
    rw [← JacobiTools.congr m,jacobiSym.mul_left,norm1 nq.symm ab hq,mul_one]
  have j2 : J(H | u)=J(A+B*z | u)*J(F | u) := by
    have m : (A+B*z)*F ≡ H [ZMOD (u:ℤ)] := by
      rw [Int.modEq_iff_dvd,show H-(A+B*z)*F=(E-z*F)*B by unfold H;ring]
      exact dvd_mul_of_dvd_left hz _
    rw [← JacobiTools.congr m,jacobiSym.mul_left]
  have sf := jacobiSym.sq_one (b:=q) (Int.isCoprime_iff_gcd_eq_one.mp unit.of_mul_right_left)
  have nf := jacobiSym.ne_zero (b:=u) (Int.isCoprime_iff_gcd_eq_one.mp (y_coprime ef nu))
  rw [jacobiSym.mul_right' _ (by omega) (by omega),j2,← mul_assoc] at aux
  have both := mul_right_cancel₀ nf (aux.trans (one_mul _).symm)
  rw [← j1]
  change J(H | q)^2=1 at sf
  linear_combination J(H | q)*both-J(A+B*z | u)*sf

#print axioms interchange
end NormFactor
