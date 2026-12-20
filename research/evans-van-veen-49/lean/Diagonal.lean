import JacobiSwitch
set_option autoImplicit false
open scoped NumberTheorySymbols
open JacobiTools

namespace NormFactor

theorem coprime_two {u : ℤ} (hu : u%2=1) : IsCoprime u 2 := by
  refine ⟨1,-(u/2),?_⟩
  omega

theorem roots {A B q : ℤ} (hc : IsCoprime A B) (nq : A^2+2*B^2=q) :
    ∃ s : ℤ, q ∣ A-s*B ∧ q ∣ s^2+2 := by
  have hb := y_coprime hc nq
  obtain ⟨r,t,e⟩ := y_coprime hc nq
  have dv : q ∣ A-A*r*B := by
    exact ⟨A*t,by linear_combination -A*e⟩
  refine ⟨A*r,dv,?_⟩
  apply (show IsCoprime q (B^2) from hb.symm.pow_right).dvd_of_dvd_mul_left
  obtain ⟨d,hd⟩ := dv
  refine ⟨1-d*(A+A*r*B),?_⟩
  linear_combination nq - (A+A*r*B)*hd

theorem normalize {a b : ℕ} {A B : ℤ} (ha : a%8=1 ∨ a%8=3)
    (hq : (a*b)%8=1) (nq : A^2+2*B^2=(a:ℤ)*b) (hc : IsCoprime A B)
    (hn : (A+B)%4=1) (choice : a%8=3 → B%4=2) :
    J(2*A | a)=J(a | A.natAbs) ∧ J(a | A.natAbs)=J(2*(b:ℤ) | A.natAbs) := by
  have u : ((a*b:ℕ):ℤ)=A^2+2*B^2 := by rw [Nat.cast_mul,nq]
  obtain ⟨oa,_⟩ := norm_odd u (by omega)
  constructor
  · rw [jacobiSym.mul_left,signed (by omega : a%2=1) oa]
    rcases ha with h|h
    · simp [two1 h,show a%4=1 by omega]
    · have v := choice h
      simp [two3 h,show a%4≠1 by omega, show A%4≠1 by omega]
  · have s : IsCoprime (2*B) (A.natAbs:ℤ) :=
      ((coprime_two oa).symm.mul_left hc.symm).of_isCoprime_of_dvd_right
        (Int.natAbs_dvd.mpr (dvd_refl _))
    have e : (2*B)^2 ≡ (a:ℤ)*(2*b) [ZMOD (A.natAbs:ℤ)] := by
      rw [Int.modEq_iff_dvd,Int.natAbs_dvd]
      exact ⟨2*A,by linear_combination -2*nq⟩
    have id := JacobiTools.congr e
    rw [jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.mp s),jacobiSym.mul_left] at id
    rcases jacobiSym.trichotomy a A.natAbs with k|k|k <;> rw [k] at id ⊢ <;> omega

#print axioms normalize
#print axioms roots
end NormFactor
