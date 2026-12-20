import Printed49
set_option autoImplicit false
open scoped NumberTheorySymbols
open JacobiTools
namespace NormFactor

/-- No prime with negative symbol divides all four entries. -/
def clean (q : ℕ) (R D y n : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → J(p | q) = -1 →
    (p:ℤ) ∣ R → (p:ℤ) ∣ D → (p:ℤ) ∣ y → (p:ℤ) ∣ n → False

theorem bad_prime {p q : ℕ} (hp : p.Prime) (hq : q%8=1)
    (neg : J(p | q) = -1) : Odd p ∧ ¬ (p:ℤ) ∣ 2 := by
  have ne : p≠2 := by
    rintro rfl
    have e : J((2:ℕ) | q) = 1 := by simpa using two1 hq
    omega
  refine ⟨Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left ne),?_⟩
  intro d
  have : p ∣ 2 := Int.natCast_dvd.mp d
  exact ne ((Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left hp.ne_one)

theorem abs_reduction {R p x : ℤ} (h : R=p*x) (nz : R≠0) (big : 1<p) :
    x.natAbs < R.natAbs := by
  have lo : 0 < x.natAbs := Int.natAbs_pos.mpr (by intro e;rw [e,mul_zero] at h;omega)
  have pp : 1 < p.natAbs := by omega
  rw [h,Int.natAbs_mul]
  simpa using Nat.mul_lt_mul_of_pos_right pp lo

private theorem by_size {q : ℕ} (h1 : 1<q) (hq : q%8=1) (k : ℕ) :
    ∀ R D y n : ℤ, R.natAbs=k → IsCoprime R (q:ℤ) →
      R*D=2*(q*y^2-n^2) → clean q R D y n → J(R | q)=1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro R D y n size co norm prim
    have nz : R≠0 := by
      intro t
      have ne := jacobiSym.ne_zero (b:=q) (Int.isCoprime_iff_gcd_eq_one.mp co)
      rw [t,jacobiSym.zero_left h1] at ne
      exact ne rfl
    by_cases small : R.natAbs=1
    · have h : R=1 ∨ R= -1 := by have := Int.natAbs_eq R;omega
      rcases h with rfl|rfl
      · exact jacobiSym.one_left _
      · exact neg1 (by omega)
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd small
    have pR : (p:ℤ) ∣ R := Int.natCast_dvd.mpr dv
    have hi : 1 < (p:ℤ) := by exact_mod_cast hp.one_lt
    have cp := co.of_isCoprime_of_dvd_left pR
    have dp := dvd_trans pR (dvd_mul_right R D)
    rcases jacobiSym.eq_one_or_neg_one (b:=q) (Int.isCoprime_iff_gcd_eq_one.mp cp)
        with good | bad
    · obtain ⟨r,e⟩ := pR
      have lt : r.natAbs<k := (abs_reduction e nz hi).trans_eq size
      have m : clean q r (p*D) y n := by
        intro l hl neg dr dd
        have nlp : ¬(l:ℤ) ∣ (p:ℤ) := by
          intro lp
          have v : l ∣ p := by exact_mod_cast lp
          obtain rfl := ((Nat.dvd_prime hp).mp v).resolve_left hl.ne_one
          omega
        exact prim l hl neg (by rw [e];exact dvd_mul_of_dvd_right dr _)
          (((Nat.prime_iff_prime_int.mp hl).dvd_mul.mp dd).resolve_left nlp)
      have eq : r*(p*D)=2*(q*y^2-n^2) := by rw [← norm,e];ring
      rw [e,jacobiSym.mul_left,good,
        ih r.natAbs lt r (p*D) y n rfl
          (co.of_isCoprime_of_dvd_left (show r ∣ R by rw [e];exact dvd_mul_left _ _)) eq m,one_mul]
    · haveI : Fact p.Prime := ⟨hp⟩
      have prime := Nat.prime_iff_prime_int.mp hp
      obtain ⟨odd,no2⟩ := bad_prime hp hq bad
      have nh : J(q | p) = -1 := (jacobiSym.quadratic_reciprocity_one_mod_four
        (by omega : q%4=1) odd).trans bad
      rw [norm] at dp
      have dvn := (prime.dvd_mul.mp dp).resolve_left no2
      have rev : (p:ℤ) ∣ n^2-q*y^2 := by
        rw [← neg_sub]; exact dvd_neg.mpr dvn
      obtain ⟨dn,dy⟩ := jacobiSym.prime_dvd_of_eq_neg_one nh rev
      have noD : ¬ (p:ℤ) ∣ D := fun hd => prim p hp bad pR hd dy dn
      have rel := prime.coprime_iff_not_dvd.mpr noD
      obtain ⟨z,ez⟩ := dy
      obtain ⟨w,ew⟩ := dn
      have d2 : (p:ℤ)^2 ∣ R*D := by
        refine ⟨2*(q*z^2-w^2),?_⟩
        rw [norm,ez,ew]
        ring
      obtain ⟨r,e⟩ := (show IsCoprime ((p:ℤ)^2) D from rel.pow_left).dvd_of_dvd_mul_right d2
      have lt : r.natAbs<k := (abs_reduction e nz (by nlinarith)).trans_eq size
      have m : clean q r D z w := by
        intro l hl neg dr dd dz dw
        exact prim l hl neg (by rw [e];exact dvd_mul_of_dvd_right dr _) dd
          (by rw [ez];exact dvd_mul_of_dvd_right dz _)
          (by rw [ew];exact dvd_mul_of_dvd_right dw _)
      have eq : r*D=2*(q*z^2-w^2) := by
        apply mul_left_cancel₀ (pow_ne_zero 2 prime.ne_zero)
        rw [e,ez,ew] at norm
        linear_combination norm
      rw [e,jacobiSym.mul_left,jacobiSym.pow_left,bad,
        ih r.natAbs lt r D z w rfl
          (co.of_isCoprime_of_dvd_left (show r ∣ R by rw [e];exact dvd_mul_left _ _)) eq m]
      norm_num

theorem rational_sign {q : ℕ} {R D y n : ℤ} (h1 : 1<q) (hq : q%8=1)
    (co : IsCoprime R (q:ℤ)) (norm : R*D=2*(q*y^2-n^2)) (prim : clean q R D y n) :
    J(R | q)=1 :=
  by_size h1 hq R.natAbs R D y n rfl co norm prim

#print axioms rational_sign
end NormFactor
