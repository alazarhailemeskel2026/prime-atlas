import Membership
import NormFactor
set_option autoImplicit false
open scoped NumberTheorySymbols
open JacobiTools
namespace NormFactor

/-- The concrete data for (1.2), (1.3), and the diagonal form in (1.5).
The odd coefficient is first, so the form is [a,0,2b]. -/
def evaluationData (a b u : ℕ) (x y E F z : ℤ) : Prop :=
  member (a*b) u ∧ IsCoprime x y ∧ (u:ℤ)=a*x^2+2*b*y^2 ∧
    IsCoprime E F ∧ (u:ℤ)=E^2+2*F^2 ∧ IsCoprime F (u:ℤ) ∧
      (u:ℤ) ∣ E-z*F ∧ (u:ℤ) ∣ z^2+2

/-- Any value satisfying (1.3) and (1.5) on the diagonal class. -/
def classValue (a b : ℕ) (A B j : ℤ) : Prop :=
  ∀ (u : ℕ) (x y E F z : ℤ), evaluationData a b u x y E F z → j=J(A+B*z | u)

theorem odds {a b : ℕ} (hq : (a*b)%8=1) : a%2=1 ∧ b%2=1 := by
  have hn : (a*b)%2=1 := by omega
  rw [Nat.mul_mod] at hn
  constructor
  · by_contra h
    rw [show a%2=0 by omega] at hn
    norm_num at hn
  · by_contra h
    rw [show b%2=0 by omega] at hn
    norm_num at hn

private theorem initial {a b : ℕ} {A B s : ℤ} (hq : (a*b)%8=1)
    (co : IsCoprime (a:ℤ) (b:ℤ)) (ab : IsCoprime A B)
    (eq : A^2+2*B^2=(a:ℤ)*b) (hn : (A+B)%4=1)
    (hs : (a:ℤ)*b ∣ A-s*B) (hsq : (a:ℤ)*b ∣ s^2+2) :
    ∃ u x y E F : ℤ, valid a b u x y E F ∧ J(E+F*s | a*b)=J(2*A | a) := by
  obtain ⟨ha,hb⟩ := odds hq
  by_cases he : a=1
  · subst a
    obtain ⟨u,x,y,E,F,h,d⟩ := primary b s (by omega)
    refine ⟨u,x,y,E,F,by simpa using h,?_⟩
    rw [one_mul,← JacobiTools.congr (A:=1) (B:=E+F*s) (m:=b)
         (Int.modEq_iff_dvd.mpr d),jacobiSym.one_left,jacobiSym.one_right]
  have h1 : (a:ℤ)∣(a:ℤ)*b := dvd_mul_right _ _
  obtain ⟨C,D,R,S,hu,hv,hA,hB,hd⟩ :=
    factor (a:=(a:ℤ)) (by omega) (dvd_trans h1 hsq) (dvd_trans h1 hs) eq
  obtain ⟨u,x,y,E,F,w,d⟩ := secondary (b:=(b:ℤ)) (by omega) (by omega)
    (by omega) co (part_coprime ab hA hB).1 hu.symm hd
  have t : C+D*s ≡ E+F*s [ZMOD ((a*b:ℕ):ℤ)] := by
    rw [Int.modEq_iff_dvd,Nat.cast_mul]
    exact d
  exact ⟨u,x,y,E,F,w,(JacobiTools.congr t.symm).trans
    (numerator ha hb hq ab hn eq hs hu.symm hv.symm hA hB)⟩

/-- An unconditional explicit witness to the stronger, unnormalized formula. -/
theorem witness {a b : ℕ} {A B : ℤ} (hq : (a*b)%8=1)
    (co : IsCoprime (a:ℤ) (b:ℤ)) (ab : IsCoprime A B)
    (eq : A^2+2*B^2=(a:ℤ)*b) (hn : (A+B)%4=1) :
    ∃ (u : ℕ) (x y E F z : ℤ),
      evaluationData a b u x y E F z ∧ J(A+B*z | u)=J(2*A | a) := by
  obtain ⟨s,hs,hsq⟩ := roots ab eq
  obtain ⟨w,x,y,E,F,hw,he⟩ := initial hq co ab eq hn hs hsq
  let u := w.toNat
  have uw : (u:ℤ)=w := by have h := hw.1;unfold u;omega
  have good : valid a b u x y E F := by rw [uw];exact hw
  have mem := membership hq good
  obtain ⟨_,odd,cp,xy,ef,ax,eu⟩ := good
  obtain ⟨z,hz,hz2⟩ := roots ef eu.symm
  refine ⟨u,x,y,E,F,z,⟨mem,xy,ax,ef,eu,y_coprime ef eu.symm,hz,hz2⟩,?_⟩
  have le : IsCoprime ((a*b:ℕ):ℤ) (u:ℤ) := by rw [Nat.cast_mul];exact cp
  exact (interchange ab ef le (by rw [Nat.cast_mul,eq]) eu.symm hq
    (by omega) hn (by rw [Nat.cast_mul];exact hs) hz).trans he

/-- Every value agreeing with the authors' definition equals (2A/a).
The theorem witness also supplies an actual input to that definition. -/
theorem value {a b : ℕ} {A B j : ℤ} (hq : (a*b)%8=1)
    (co : IsCoprime (a:ℤ) (b:ℤ)) (ab : IsCoprime A B)
    (eq : A^2+2*B^2=(a:ℤ)*b) (hn : (A+B)%4=1)
    (hj : classValue a b A B j) : j=J(2*A | a) := by
  obtain ⟨u,x,y,E,F,z,hw,he⟩ := witness hq co ab eq hn
  exact (hj u x y E F z hw).trans he

theorem odd_factor {a b : ℕ} {A B : ℤ} (hq : (a*b)%8=1)
    (ab : IsCoprime A B) (eq : A^2+2*B^2=(a:ℤ)*b) :
    a%8=1 ∨ a%8=3 := by
  obtain ⟨ha,_⟩ := odds hq
  obtain ⟨s,hs,hsq⟩ := roots ab eq
  have h1 : (a:ℤ)∣(a:ℤ)*b := dvd_mul_right _ _
  obtain ⟨C,D,_,_,hu,_,_,_,_⟩ :=
    factor (a:=(a:ℤ)) (by omega) (dvd_trans h1 hsq) (dvd_trans h1 hs) eq
  have := norm_odd hu.symm ha
  omega

/-- The normalized conclusion, requiring the extra condition only when the
odd coefficient is 3 modulo 8. This follows from the paper's stipulation. -/
theorem conjecture49 {a b : ℕ} {A B j : ℤ} (hq : (a*b)%8=1)
    (co : IsCoprime (a:ℤ) (b:ℤ)) (ab : IsCoprime A B)
    (eq : A^2+2*B^2=(a:ℤ)*b) (hn : (A+B)%4=1)
    (choice : a%8=3 → B%4=2) (hj : classValue a b A B j) :
    j=J(a | A.natAbs) ∧ j=J(2*(b:ℤ) | A.natAbs) := by
  obtain ⟨first,second⟩ := normalize (odd_factor hq ab eq) hq eq ab hn choice
  have e := (value hq co ab eq hn hj).trans first
  exact ⟨e,e.trans second⟩

#print axioms witness
#print axioms value
#print axioms conjecture49
end NormFactor
