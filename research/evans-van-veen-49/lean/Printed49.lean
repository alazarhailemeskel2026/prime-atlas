import Conjecture49
import Mathlib.Data.Nat.Squarefree
set_option autoImplicit false
open scoped NumberTheorySymbols
open JacobiTools

/-!
Arithmetic formulation of Evans and Van Veen, Conjecture 4.9 (both orders).
The theorem printedWitness asserts the existence of a valid input under the
source hypotheses with both of the desired Jacobi symbol evaluations.
The theorem printedConclusion applies this to any class function satisfying
the evaluation rule (1.3), (1.5) on that one form. It does not assume either
of the equalities in Conjecture 4.9.
-/
namespace NormFactor

structure Source (q : ℕ) (A B : ℤ) : Prop where
  positive : 1 < q
  sqfree : Squarefree q
  mod8 : q%8=1
  primes : ∀ p : ℕ, p.Prime → p ∣ q → p%8=1 ∨ p%8=3
  norm : A^2+2*B^2=(q:ℤ)
  sign : (A+B)%4=1
  choice : (∃ p : ℕ, p.Prime ∧ p ∣ q ∧ p%8=3) → B%4=2

def input (r c q u : ℕ) (x y E F z : ℤ) : Prop :=
  member q u ∧ IsCoprime x y ∧ (u:ℤ)=r*x^2+c*y^2 ∧
    IsCoprime E F ∧ (u:ℤ)=E^2+2*F^2 ∧ IsCoprime F (u:ℤ) ∧
      (u:ℤ) ∣ E-z*F ∧ (u:ℤ) ∣ z^2+2

def assigned (r c q : ℕ) (A B j : ℤ) : Prop :=
  ∀ (u : ℕ) (x y E F z : ℤ), input r c q u x y E F z → j=J(A+B*z | u)

theorem square_divisor {q : ℕ} (hq : Squarefree q) (z : ℤ)
    (d : z^2 ∣ (q:ℤ)) : z ∣ 1 := by
  have hd : z.natAbs*z.natAbs ∣ q := by
    simpa [sq,Int.natAbs_mul] using Int.natCast_dvd.mp (Int.natAbs_dvd.mpr d)
  have h := Nat.isUnit_iff.mp (hq _ hd)
  rw [← Int.natAbs_dvd,h]
  simp

private theorem primitive {q : ℕ} {A B : ℤ} (h : Source q A B) : IsCoprime A B := by
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_eq_one_iff]
  intro z ha hb
  apply square_divisor h.sqfree
  rw [← h.norm]
  exact dvd_add (pow_dvd_pow_of_dvd ha _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hb _) _)

private theorem all_one (n : ℕ) (pos : 0<n)
    (pr : ∀ p : ℕ, p.Prime → p ∣ n → p%8=1) : n%8=1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n=1
    · rw [e]
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd e
    obtain ⟨k,rfl⟩ := d
    have pk : 0<k := Nat.pos_of_ne_zero (by intro hk;rw [hk,mul_zero] at pos;omega)
    have lt : k<p*k := by
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pk
    have hh := ih k lt pk (fun r hr hd => pr r hr (dvd_trans hd (dvd_mul_left _ _)))
    rw [Nat.mul_mod,pr p hp (dvd_mul_right _ _),hh]

theorem stipulation {a b : ℕ} {A B : ℤ} (h : Source (a*b) A B)
    (m : a%8=3) : B%4=2 := by
  apply h.choice
  by_contra! hn
  have one : a%8=1 := by
    refine all_one a (by omega) ?_
    intro p hp hd
    have d : p ∣ a*b := dvd_trans hd (dvd_mul_right _ _)
    exact (h.primes p hp d).resolve_right (hn p hp d)
  omega

private theorem odd_case {a b : ℕ} {A B : ℤ} (h : Source (a*b) A B) :
    ∃ (u : ℕ) (x y E F z : ℤ), input a (2*b) (a*b) u x y E F z ∧
      J(A+B*z | u)=J(a | A.natAbs) ∧ J(A+B*z | u)=J(((2*b:ℕ):ℤ) | A.natAbs) := by
  have co : IsCoprime (a:ℤ) (b:ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_eq_one_iff]
    intro z l r
    apply square_divisor h.sqfree
    rw [sq,Nat.cast_mul]
    exact mul_dvd_mul l r
  have ab := primitive h
  have eq : A^2+2*B^2=(a:ℤ)*b := by rw [h.norm,Nat.cast_mul]
  obtain ⟨u,x,y,E,F,z,hw,he⟩ := witness h.mod8 co ab eq h.sign
  obtain ⟨a1,a2⟩ := normalize (odd_factor h.mod8 ab eq) h.mod8 eq ab h.sign (stipulation h)
  refine ⟨u,x,y,E,F,z,?_,he.trans a1,?_⟩
  · simpa only [evaluationData,input,Nat.cast_mul,Nat.cast_ofNat] using hw
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (he.trans a1).trans a2

/-- No assumption about the existence of a class function is needed here. -/
theorem printedWitness {q r c : ℕ} {A B : ℤ} (h : Source q A B) (form : r*c=2*q) :
    ∃ (u : ℕ) (x y E F z : ℤ), input r c q u x y E F z ∧
      J(A+B*z | u)=J(r | A.natAbs) ∧ J(A+B*z | u)=J(c | A.natAbs) := by
  have ev : 2 ∣ r ∨ 2 ∣ c := Nat.prime_two.dvd_mul.mp (by rw [form];exact dvd_mul_right _ _)
  rcases ev with ⟨b,rfl⟩|⟨b,rfl⟩
  · have eq : q=c*b := by rw [show 2*b*c=2*(c*b) by ring] at form;omega
    subst q
    obtain ⟨u,x,y,E,F,z,v,k,l⟩ := odd_case h
    obtain ⟨p,xy,rep,t⟩ := v
    exact ⟨u,y,x,E,F,z,⟨p,xy.symm,rep.trans (add_comm _ _),t⟩,l,k⟩
  · have eq : q=r*b := by rw [show r*(2*b)=2*(r*b) by ring] at form;omega
    subst q
    exact odd_case h

/-- A single admissible input determines the value by (1.3), (1.5).
The authors' well-definedness theorem is used only to supply assignment hj. -/
theorem printedConclusion {q r c : ℕ} {A B j : ℤ} (h : Source q A B)
    (form : r*c=2*q) (hj : assigned r c q A B j) :
    j=J(r | A.natAbs) ∧ j=J(c | A.natAbs) := by
  obtain ⟨u,x,y,E,F,z,w,e,f⟩ := printedWitness h form
  have t := hj u x y E F z w
  exact ⟨t.trans e,t.trans f⟩

#print axioms printedWitness
#print axioms printedConclusion
end NormFactor
