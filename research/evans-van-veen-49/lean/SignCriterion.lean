import ParityWitness
set_option autoImplicit false
open scoped NumberTheorySymbols
open JacobiTools
namespace NormFactor

theorem symbol_parity {u a b : ℕ} {x y E F z : ℤ} (ho : (a*b)%8=1)
    (data : input a (2*b) (a*b) u x y E F z) :
    J(-1 | u)*J(-1 | a) = if y%2=0 then (1:ℤ) else -1 := by
  obtain ⟨ha,hb⟩ := odds ho
  have hu := member_odd data.1
  have ax := data.2.2.1
  rw [Nat.cast_mul,Nat.cast_ofNat] at ax
  have xo : x%2=1 := by
    have q := Int.mul_emod (a:ℤ) (x^2) 2
    rw [show (a:ℤ)%2=1 by omega,one_mul] at q
    rw [show 2*(b:ℤ)*y^2=2*(b*y^2) by ring] at ax
    have := sq8 x
    omega
  have hx : x^2%4=1 := by have := sq8 x;omega
  have l := Int.mul_emod (a:ℤ) (x^2) 4
  have r := Int.mul_emod (b:ℤ) (y^2) 2
  rw [hx,mul_one] at l
  rw [show (b:ℤ)%2=1 by omega,one_mul] at r
  rw [show 2*(b:ℤ)*y^2=2*(b*y^2) by ring] at ax
  have y2 := sq8 y
  split
  · rcases (show a%4=1 ∨ a%4=3 by omega) with ea|ea
    · rw [neg1 ea,neg1 (by omega : u%4=1),one_mul]
    · rw [neg3 ea,neg3 (by omega : u%4=3)];norm_num
  · rcases (show a%4=1 ∨ a%4=3 by omega) with ea|ea
    · rw [neg1 ea,neg3 (by omega : u%4=3),mul_one]
    · rw [neg3 ea,neg1 (by omega : u%4=1),one_mul]

/-- When A+B is 3 modulo 4 the formula has a parity correction. -/
theorem opposite_sign {a b u : ℕ} {A B x y E F z : ℤ} (pos : 1<a*b)
    (ho : (a*b)%8=1) (ab : IsCoprime A B)
    (eq : A^2+2*B^2=(a:ℤ)*b) (hn : (A+B)%4=3)
    (data : input a (2*b) (a*b) u x y E F z) :
    J(A+B*z | u)=(if y%2=0 then (1:ℤ) else -1)*J(2*A | a) := by
  have nab : IsCoprime (-A) (-B) := ab.neg_left.neg_right
  have ne : (-A)^2+2*(-B)^2=(a:ℤ)*b := by rw [neg_sq,neg_sq,eq]
  have j := every_odd pos ho nab ne (by omega) data
  rw [show -A+-B*z=(-1)*(A+B*z) by ring,show 2*(-A)=(-1)*(2*A) by ring,
    jacobiSym.mul_left,jacobiSym.mul_left] at j
  have sqneg : J(-1 | u)^2=1 := by
    have hu := member_odd data.1
    rcases (show u%4=1 ∨ u%4=3 by omega) with h|h
    · rw [neg1 h,one_pow]
    · rw [neg3 h];norm_num
  rw [← symbol_parity ho data]
  linear_combination J(-1 | u)*j-J(A+B*z | u)*sqneg

/-- For fixed primitive data and a coprime factorization, a single sign
exists on all admissible inputs exactly for the prescribed normalization. -/
theorem sign_criterion {a b : ℕ} {A B : ℤ} (pos : 1<a*b) (ho : (a*b)%8=1)
    (co : IsCoprime (a:ℤ) (b:ℤ)) (ab : IsCoprime A B)
    (eq : A^2+2*B^2=(a:ℤ)*b) :
    (∃ j : ℤ, assigned a (2*b) (a*b) A B j) ↔ (A+B)%4=1 := by
  constructor
  · rintro ⟨j,hj⟩
    by_contra h
    have k : ((a*b:ℕ):ℤ)=A^2+2*B^2 := by rw [eq,Nat.cast_mul]
    obtain ⟨_,_⟩ := norm_odd k (by omega)
    have bad : (A+B)%4=3 := by omega
    obtain ⟨u,x,y,E,F,z,d,even⟩ := parity_input ho co ab eq 0
    obtain ⟨u',x',y',E',F',z',d',odd⟩ := parity_input ho co ab eq 1
    have i := (hj _ _ _ _ _ _ d).trans (opposite_sign pos ho ab eq bad d)
    have l := (hj _ _ _ _ _ _ d').trans (opposite_sign pos ho ab eq bad d')
    rw [if_pos (by omega : y%2=0),one_mul] at i
    rw [if_neg (by omega : y'%2≠0),neg_one_mul] at l
    have zero : J(2*A | a)=0 := by omega
    have unit := odd_sign_unit ho ab eq
    rw [zero] at unit
    norm_num at unit
  · intro hn
    exact ⟨J(2*A | a),fun _ _ _ _ _ _ d => (every_odd pos ho ab eq hn d).symm⟩

#print axioms opposite_sign
#print axioms sign_criterion
end NormFactor
