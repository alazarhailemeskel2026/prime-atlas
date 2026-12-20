import SignCriterion
set_option autoImplicit false
open scoped NumberTheorySymbols
open JacobiTools
namespace NormFactor

/-- Sharp hypotheses for a single diagonal form, with no squarefreeness assumption.
The sign in the conjecture holds for every input if and only if both local
normalizations are satisfied. -/
theorem local_iff {a b : ℕ} {A B : ℤ} (pos : 1<a*b) (ho : (a*b)%8=1)
    (co : IsCoprime (a:ℤ) (b:ℤ)) (ab : IsCoprime A B)
    (eq : A^2+2*B^2=(a:ℤ)*b) :
    (assigned a (2*b) (a*b) A B J(a | A.natAbs) ∧
     assigned a (2*b) (a*b) A B J(((2*b:ℕ):ℤ) | A.natAbs)) ↔
    (A+B)%4=1 ∧ (a%8=3 → B%4=2) := by
  constructor
  · rintro ⟨h,_⟩
    have hn := (sign_criterion pos ho co ab eq).mp ⟨_,h⟩
    refine ⟨hn,?_⟩
    intro ha
    by_contra k
    have ne : ((a*b:ℕ):ℤ)=A^2+2*B^2 := by rw [eq,Nat.cast_mul]
    obtain ⟨oa,_⟩ := norm_odd ne (by omega)
    have oa4 : A%4=1 := by omega
    obtain ⟨u,x,y,E,F,z,v,_⟩ := parity_input ho co ab eq 0
    have same := (h _ _ _ _ _ _ v).trans (every_odd pos ho ab eq hn v)
    have opp : J(2*A | a) = -J(a | A.natAbs) := by
      rw [jacobiSym.mul_left,two3 ha,signed (by omega : a%2=1) oa,if_pos (Or.inr oa4),neg_one_mul]
    have zero : J(2*A | a)=0 := by omega
    have unit := odd_sign_unit ho ab eq
    rw [zero] at unit
    norm_num at unit
  · rintro ⟨hn,choice⟩
    obtain ⟨p,r⟩ := normalize (odd_factor ho ab eq) ho eq ab hn choice
    constructor
    · exact fun _ _ _ _ _ _ v => ((every_odd pos ho ab eq hn v).trans p).symm
    · intro _ _ _ _ _ _ v
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact (((every_odd pos ho ab eq hn v).trans p).trans r).symm

private theorem first_required {a b : ℕ} {A B : ℤ}
    (pos : 1<a*b) (sf : Squarefree (a*b)) (ho : (a*b)%8=1)
    (eq : A^2+2*B^2=((a*b:ℕ):ℤ))
    (hp : assigned a (2*b) (a*b) A B J(a | A.natAbs) ∧
     assigned a (2*b) (a*b) A B J(((2*b:ℕ):ℤ) | A.natAbs)) :
    (A+B)%4=1 ∧ (a%8=3 → B%4=2) := by
  have co : IsCoprime (a:ℤ) (b:ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs,← Nat.coprime_iff_gcd_eq_one]
    simpa using Nat.coprime_of_squarefree_mul sf
  have ab : IsCoprime A B := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_eq_one_iff]
    intro k kA kB
    apply square_divisor sf
    rw [← eq]
    exact dvd_add (pow_dvd_pow_of_dvd kA _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd kB _) _)
  rw [Nat.cast_mul] at eq
  exact (local_iff pos ho co ab eq).mp hp

/-- Converse to the conjecture: for a fixed signed norm representation the
paper's two conventions are necessary and sufficient for the conclusion to
hold on all diagonal forms. -/
theorem sharp49 {q : ℕ} {A B : ℤ}
    (pos : 1<q) (sf : Squarefree q) (ho : q%8=1)
    (primes : ∀ p : ℕ, p.Prime → p ∣ q → p%8=1 ∨ p%8=3)
    (eq : A^2+2*B^2=(q:ℤ)) :
    (∀ r c : ℕ, r*c=2*q →
      assigned r c q A B J(r | A.natAbs) ∧ assigned r c q A B J(c | A.natAbs)) ↔
    (A+B)%4=1 ∧ ((∃ p : ℕ, p.Prime ∧ p ∣ q ∧ p%8=3) → B%4=2) := by
  constructor
  · intro h
    have for_factor : ∀ a b : ℕ, q=a*b → (A+B)%4=1 ∧ (a%8=3 → B%4=2) := by
      rintro a b rfl
      apply first_required pos sf ho eq
      exact h a (2*b) (by ring)
    refine ⟨(for_factor 1 q (one_mul _).symm).1,?_⟩
    rintro ⟨p,_,⟨b,e⟩,p3⟩
    exact (for_factor p b e).2 p3
  · rintro ⟨hn,choice⟩ r c form
    exact (universal49 ⟨pos,sf,ho,primes,eq,hn,choice⟩ form).2.2

#print axioms local_iff
#print axioms sharp49
end NormFactor
