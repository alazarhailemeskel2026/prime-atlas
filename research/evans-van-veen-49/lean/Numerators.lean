import JacobiTools
import Mathlib.Tactic.IntervalCases
set_option autoImplicit false
open scoped NumberTheorySymbols
open JacobiTools
namespace NormFactor

theorem part_coprime {A B C D R S : ℤ} (hc : IsCoprime A B)
    (e : A=C*R-2*D*S) (f : B=D*R+C*S) :
    IsCoprime C D ∧ IsCoprime R S := by
  obtain ⟨u,v,h⟩ := hc
  rw [e,f] at h
  exact ⟨⟨u*R+v*S, v*R-2*u*S,by linear_combination h⟩,
    ⟨u*C+v*D,v*C-2*u*D,by linear_combination h⟩⟩

theorem y_coprime {X Y q : ℤ} (hc : IsCoprime X Y) (h : X^2+2*Y^2=q) :
    IsCoprime Y q := by
  rw [← h,show 2*Y^2=2*Y*Y by ring]
  exact hc.symm.pow_right.add_mul_right_right _

theorem sq8 (x : ℤ) : (x%2=1 ∧ x^2%8=1) ∨ (x%2=0 ∧ (x^2%8=0 ∨ x^2%8=4)) := by
  have e : x^2%8=(x%8)^2%8 := Int.ModEq.pow 2
    (show x ≡ x%8 [ZMOD 8] by show x%8=x%8%8;simp)
  have lo : 0 ≤ x%8 := Int.emod_nonneg _ (by decide)
  have hi : x%8 < 8 := Int.emod_lt_of_pos _ (by decide)
  interval_cases h : x%8 <;> norm_num [h] at e <;> omega

theorem norm_odd {X Y : ℤ} {m : ℕ} (h : (m:ℤ)=X^2+2*Y^2) (ho : m%2=1) :
    X%2=1 ∧ ((m%8=1 ∧ Y%2=0) ∨ (m%8=3 ∧ Y%2=1)) := by
  have := sq8 X
  have := sq8 Y
  omega

theorem same_parities {a b : ℕ} (h : a%8=1 ∨ a%8=3) (k : b%8=1 ∨ b%8=3)
    (t : (a*b)%8=1) : (a%8=1 ∧ b%8=1) ∨ (a%8=3 ∧ b%8=3) := by
  rw [Nat.mul_mod a b 8] at t
  rcases h with h|h <;> rcases k with k|k <;> simp [h,k] at t ⊢

/-- The two signed auxiliary symbols agree and both have square one. -/
theorem matched {A B C D R S : ℤ} {a b : ℕ} (ha : a%2=1) (hb : b%2=1)
    (hq : (a*b)%8=1) (hc : IsCoprime A B) (hn : (A+B)%4=1)
    (u : (a:ℤ)=C^2+2*D^2) (v : (b:ℤ)=R^2+2*S^2)
    (e : A=C*R-2*D*S) (f : B=D*R+C*S) :
    J(D | a)=J(S | b) ∧ J(S | b)^2=1 := by
  obtain ⟨c,d⟩ := part_coprime hc e f
  obtain ⟨x,y⟩ := norm_odd u ha
  obtain ⟨z,w⟩ := norm_odd v hb
  refine ⟨?_,jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.mp (y_coprime d v.symm))⟩
  rcases same_parities (a:=a) (b:=b) (by omega) (by omega) hq with ⟨p,q⟩|⟨p,q⟩
  · rw [norm1 u c p, norm1 v d q]
  have hd : D%2=1 := by omega
  have hs : S%2=1 := by omega
  have aux : 4 ∣ A+B-D*S := by
    have h1 : 2 ∣ C+D := by omega
    have h2 : 2 ∣ R+S := by omega
    rw [show A+B-D*S=(C+D)*(R+S)-4*(D*S) by rw [e,f];ring]
    exact dvd_sub (show (2:ℤ)*2 ∣ _ from mul_dvd_mul h1 h2) (dvd_mul_right _ _)
  have prod : (D*S)%4=1 := by omega
  rw [Int.mul_emod D S 4] at prod
  have same : D%4=S%4 := by
    rcases (show D%4=1 ∨ D%4=3 by omega) with i|i <;>
      rcases (show S%4=1 ∨ S%4=3 by omega) with j|j <;>
        first | omega | (rw [i,j] at prod; norm_num at prod)
  rw [norm3 u c p hd,norm3 v d q hs,same]

theorem congr_factors {A B C D R S s : ℤ} {a b : ℕ}
    (hc : IsCoprime A B) (hAB : A^2+2*B^2=(a:ℤ)*b)
    (hs : (a:ℤ)*b ∣ A-s*B) (u : (a:ℤ)=C^2+2*D^2) (v : (b:ℤ)=R^2+2*S^2)
    (e : A=C*R-2*D*S) (f : B=D*R+C*S) :
    (a:ℤ) ∣ C-s*D ∧ (b:ℤ) ∣ R-s*S ∧ (a:ℤ) ∣ C*B-A*D := by
  have c := y_coprime hc hAB
  have ad : C*B-A*D=(a:ℤ)*S := by rw [e,f,u];ring
  have bd : R*B-A*S=(b:ℤ)*D := by rw [e,f,v];ring
  refine ⟨c.of_mul_right_left.symm.dvd_of_dvd_mul_left ?_,
          c.of_mul_right_right.symm.dvd_of_dvd_mul_left ?_,⟨S,ad⟩⟩
  · rw [show B*(C-s*D)=(a:ℤ)*S+(A-s*B)*D by rw [← ad];ring]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_trans (dvd_mul_right _ _) hs) _)
  · rw [show B*(R-s*S)=(b:ℤ)*D+(A-s*B)*S by rw [← bd];ring]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_trans (dvd_mul_left _ _) hs) _)

/-- The arithmetic evaluation before the additional normalization in the paper. -/
theorem numerator {A B C D R S s : ℤ} {a b : ℕ}
    (ha : a%2=1) (hb : b%2=1) (hq : (a*b)%8=1) (hc : IsCoprime A B)
    (hn : (A+B)%4=1) (hAB : A^2+2*B^2=(a:ℤ)*b)
    (hs : (a:ℤ)*b ∣ A-s*B) (u : (a:ℤ)=C^2+2*D^2) (v : (b:ℤ)=R^2+2*S^2)
    (e : A=C*R-2*D*S) (f : B=D*R+C*S) :
    J(C+D*s | a*b)=J(2*A | a) := by
  obtain ⟨h1,h2,h3⟩ := congr_factors hc hAB hs u v e f
  obtain ⟨sgn,unit⟩ := matched ha hb hq hc hn u v e f
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have cp := (y_coprime hc hAB).of_mul_right_left
  have one := norm1 (m:=a*b) (by rw [Nat.cast_mul,hAB]) hc hq
  rw [jacobiSym.mul_right' _ ha0 hb0] at one
  have ab : J(B | b)=J(B | a) := by
    have sq := jacobiSym.sq_one (b:=a) (Int.isCoprime_iff_gcd_eq_one.mp cp)
    linear_combination J(B | a)*one-J(B | b)*sq
  have z1 : J(C+D*s | a) = J(2*C | a) := by
    apply JacobiTools.congr
    rw [Int.modEq_iff_dvd,show 2*C-(C+D*s)=C-s*D by ring]
    exact h1
  have z2 : J(C+D*s | b)*J(S | b)=J(B | b) := by
    rw [← jacobiSym.mul_left]
    apply JacobiTools.congr
    rw [Int.modEq_iff_dvd,show B-(C+D*s)*S=(R-s*S)*D by rw [f];ring]
    exact dvd_mul_of_dvd_left h2 _
  have z3 : J(2*A | a)*J(D | a) = J(2*C | a)*J(B | a) := by
    rw [← jacobiSym.mul_left,← jacobiSym.mul_left]
    apply JacobiTools.congr
    rw [Int.modEq_iff_dvd,show 2*C*B-2*A*D=2*(C*B-A*D) by ring]
    exact dvd_mul_of_dvd_right h3 _
  rw [jacobiSym.mul_right' _ ha0 hb0,z1]
  apply mul_right_cancel₀ (show J(S | b)≠0 by intro h;rw [h] at unit;norm_num at unit)
  rw [mul_assoc,z2,ab,← z3,sgn]

#print axioms numerator
end NormFactor
