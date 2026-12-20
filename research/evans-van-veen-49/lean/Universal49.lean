import FactorTransfer
set_option autoImplicit false
open scoped NumberTheorySymbols
open JacobiTools
namespace NormFactor

/-- Unnormalized sign for EVERY admissible input, without a class invariance hypothesis. -/
theorem every_odd {a b u : ℕ} {A B x y E F z : ℤ} (pos : 1 < a*b)
    (ho : (a*b)%8=1) (ab : IsCoprime A B)
    (eq : A^2+2*B^2=(a:ℤ)*b) (hn : (A+B)%4=1)
    (data : input a (2*b) (a*b) u x y E F z) : J(A+B*z | u)=J(2*A | a) := by
  obtain ⟨ha,hb⟩ := odds ho
  obtain ⟨mem,xy,ax,ef,eu,_,hz,_⟩ := data
  have qu := member_coprime (by omega : a*b≠0) mem
  have hu := member_odd mem
  obtain ⟨s,hs,hsq⟩ := roots ab eq
  have h1 : (a:ℤ) ∣ (a:ℤ)*b := dvd_mul_right _ _
  obtain ⟨C,D,R,S,hu',hv,hA,hB,_⟩ :=
    factor (a:=(a:ℤ)) (by omega) (dvd_trans h1 hsq) (dvd_trans h1 hs) eq
  have sign := numerator ha hb ho ab hn eq hs hu'.symm hv.symm hA hB
  have v : valid a b u x y E F := by
    rw [Nat.cast_mul] at qu
    rw [Nat.cast_mul,Nat.cast_ofNat] at ax
    exact ⟨by exact_mod_cast mem.1,by omega,qu,xy,ef,ax,eu⟩
  have unit : J(C+D*s | a*b)^2=1 := by rw [sign];exact odd_sign_unit ho ab eq
  rw [← Nat.cast_mul] at hs hsq eq
  calc
    _ = J(E+F*s | a*b) := interchange ab ef qu eq eu.symm ho hu hn hs hz
    _ = J(C+D*s | a*b) := compare_signs pos ho hsq (Nat.cast_mul a b) hu'.symm unit v
    _ = _ := sign

private theorem first {a b u : ℕ} {A B x y E F z : ℤ}
    (h : Source (a*b) A B) (data : input a (2*b) (a*b) u x y E F z) :
    J(A+B*z | u)=J(a | A.natAbs) ∧ J(A+B*z | u)=J(((2*b:ℕ):ℤ) | A.natAbs) := by
  have ab : IsCoprime A B := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_eq_one_iff]
    intro k kA kB
    apply square_divisor h.sqfree
    rw [← h.norm]
    exact dvd_add (pow_dvd_pow_of_dvd kA _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd kB _) _)
  have eq : A^2+2*B^2=(a:ℤ)*b := by rw [h.norm,Nat.cast_mul]
  have sign := every_odd h.positive h.mod8 ab eq h.sign data
  obtain ⟨l,r⟩ := normalize (odd_factor h.mod8 ab eq) h.mod8 eq ab h.sign (stipulation h)
  refine ⟨sign.trans l,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (sign.trans l).trans r

/-- The sign asserted in Conjecture 4.9, on every primitive representation
allowed in the definitions. No assigned value or well-definedness theorem
is assumed. Both orders of the diagonal coefficients are allowed. -/
theorem every_input {q r c u : ℕ} {A B x y E F z : ℤ}
    (h : Source q A B) (form : r*c=2*q) (data : input r c q u x y E F z) :
    J(A+B*z | u)=J(r | A.natAbs) ∧ J(A+B*z | u)=J(c | A.natAbs) := by
  have ev : 2 ∣ r ∨ 2 ∣ c := Nat.prime_two.dvd_mul.mp (by rw [form];exact dvd_mul_right _ _)
  rcases ev with ⟨b,rfl⟩|⟨b,rfl⟩
  · have eq : q=c*b := by rw [show 2*b*c=2*(c*b) by ring] at form;omega
    subst q
    obtain ⟨p,xy,rep,t⟩ := data
    have sw : input c (2*b) (c*b) u y x E F z :=
      ⟨p,xy.symm,rep.trans (add_comm _ _),t⟩
    exact (first h sw).symm
  · have eq : q=r*b := by rw [show r*(2*b)=2*(r*b) by ring] at form;omega
    subst q
    exact first h data

/-- There is an actual admissible input, the value is unique over all inputs,
and it equals BOTH predicted symbols. -/
theorem universal49 {q r c : ℕ} {A B : ℤ} (h : Source q A B) (form : r*c=2*q) :
    (∃ (u : ℕ) (x y E F z : ℤ), input r c q u x y E F z) ∧
    (∃! j : ℤ, assigned r c q A B j) ∧
    assigned r c q A B J(r | A.natAbs) ∧ assigned r c q A B J(c | A.natAbs) := by
  obtain ⟨u,x,y,E,F,z,v,e,_⟩ := printedWitness h form
  have rsign : assigned r c q A B J(r | A.natAbs) := by
    intro m i j a b w ok
    exact (every_input h form ok).1.symm
  have csign : assigned r c q A B J(c | A.natAbs) := by
    intro m i j a b w ok
    exact (every_input h form ok).2.symm
  exact ⟨⟨u,x,y,E,F,z,v⟩,⟨_,rsign,fun _ hj => (hj u x y E F z v).trans e⟩,rsign,csign⟩

#print axioms every_odd
#print axioms every_input
#print axioms universal49
end NormFactor
