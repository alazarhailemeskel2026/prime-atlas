import RationalSign
set_option autoImplicit false
open scoped NumberTheorySymbols
open JacobiTools
namespace NormFactor

theorem coprime_at_primes {x y : ℤ}
    (h : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ x → (p:ℤ) ∣ y → False) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs,← Nat.coprime_iff_gcd_eq_one]
  by_contra hn
  obtain ⟨p,hp,d,e⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact h p hp (Int.natCast_dvd.mpr d) (Int.natCast_dvd.mpr e)

theorem forbid {p : ℕ} {x y : ℤ} (hp : p.Prime) (co : IsCoprime x y)
    (l : (p:ℤ) ∣ x) (r : (p:ℤ) ∣ y) : False :=
  (Nat.prime_iff_prime_int.mp hp).not_dvd_one
   ((Int.gcd_eq_one_iff.mp (Int.isCoprime_iff_gcd_eq_one.mp co)) _ l r)

theorem unit_congr {x y n : ℤ} (h : IsCoprime x n) (d : n ∣ y-x) : IsCoprime y n := by
  obtain ⟨k,e⟩ := d
  rw [show y=x+n*k by linear_combination e]
  exact h.add_mul_left_left _

theorem factor_unit {x y n s : ℤ} (hs : n ∣ s^2+2)
    (co : IsCoprime (x^2+2*y^2) n) : IsCoprime (x+y*s) n := by
  have e : n ∣ (x+y*s)*(x-y*s)-(x^2+2*y^2) := by
    rw [show (x+y*s)*(x-y*s)-(x^2+2*y^2)=(s^2+2)*(-y^2) by ring]
    exact dvd_mul_of_dvd_left hs _
  exact (unit_congr co e).of_mul_left_left

/-- At a prime dividing q the two signs of X cannot both be bad. -/
theorem at_most_one {p : ℕ} {q M N X Y s : ℤ} (hp : p.Prime)
    (odd : IsCoprime q 2) (pq : (p:ℤ) ∣ q)
    (co : IsCoprime (M+N*s) q) (norm : M^2+2*N^2=X^2+2*q*Y^2)
    (pl : (p:ℤ) ∣ M+X) (pr : (p:ℤ) ∣ M-X) : False := by
  have prime := Nat.prime_iff_prime_int.mp hp
  have no2 : ¬ (p:ℤ) ∣ 2 := forbid hp odd pq
  have pm : (p:ℤ) ∣ M := by
    have e := dvd_add pl pr
    rw [show M+X+(M-X)=2*M by ring] at e
    exact (prime.dvd_mul.mp e).resolve_left no2
  have pn : (p:ℤ) ∣ N := by
    have e : (p:ℤ) ∣ 2*N^2 := by
      rw [show 2*N^2=q*(2*Y^2)-(M+X)*(M-X) by linear_combination norm]
      exact dvd_sub (dvd_mul_of_dvd_left pq _) (dvd_mul_of_dvd_left pl _)
    exact prime.dvd_of_dvd_pow ((prime.dvd_mul.mp e).resolve_left no2)
  exact forbid hp co (dvd_add pm (dvd_mul_of_dvd_left pn _)) pq

def re (M N r t : ℤ) : ℤ := M*(r^2-2*t^2)-4*N*r*t
def im (M N r t : ℤ) : ℤ := N*(r^2-2*t^2)+2*M*r*t
def scale (r t : ℤ) : ℤ := r^2+2*t^2

/-- Collect the full prime powers of q whose primes divide X.
When q is squarefree the first component is gcd(q,X). -/
theorem partition (q : ℕ) (X : ℤ) (pos : 0<q) :
    ∃ a b : ℕ, q=a*b ∧
      (∀ p : ℕ, p.Prime → p ∣ a → (p:ℤ) ∣ X) ∧
      (∀ p : ℕ, p.Prime → p ∣ b → ¬(p:ℤ) ∣ X) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases e : q=1
    · exact ⟨1,1,by omega,fun p hp d => (hp.not_dvd_one d).elim,
          fun p hp d => (hp.not_dvd_one d).elim⟩
    obtain ⟨l,hl,d⟩ := Nat.exists_prime_and_dvd e
    obtain ⟨k,rfl⟩ := d
    have pk : 0<k := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at pos;omega)
    have lt : k<l*k := by simpa using Nat.mul_lt_mul_of_pos_right hl.one_lt pk
    obtain ⟨a,b,eq,yes,no⟩ := ih k lt pk
    by_cases h : (l:ℤ) ∣ X
    · refine ⟨l*a,b,by rw [eq,mul_assoc],?_,no⟩
      intro p hp hd
      rcases hp.dvd_mul.mp hd with d|d
      · exact dvd_trans (by exact_mod_cast d : (p:ℤ) ∣ (l:ℤ)) h
      · exact yes p hp d
    · refine ⟨a,l*b,by rw [eq,mul_left_comm],yes,?_⟩
      intro p hp hd
      rcases hp.dvd_mul.mp hd with d|d
      · have t : p=l := (Nat.dvd_prime hl).mp d |>.resolve_left hp.ne_one
        rw [t]; exact h
      · exact no p hp d

theorem choose_axis {q : ℕ} {M N X Y s u : ℤ} (ho : q%8=1)
    (co : IsCoprime (M+N*s) (q:ℤ)) (qu : IsCoprime (q:ℤ) u)
    (norm : M^2+2*N^2=X^2+2*q*Y^2) :
    ∃ r t : ℤ, IsCoprime (scale r t) ((q:ℤ)*u) ∧ IsCoprime (scale r t) t ∧
      IsCoprime (re M N r t+scale r t*X) (q:ℤ) := by
  obtain ⟨a,b,eq,yes,no⟩ := partition q (M+X) (by omega)
  have aq : (a:ℤ) ∣ (q:ℤ) := by rw [eq,Nat.cast_mul];exact dvd_mul_right _ _
  have ab : IsCoprime (a:ℤ) (b:ℤ) := by
    apply coprime_at_primes
    intro p hp pa pb
    exact no p hp (by exact_mod_cast pb) (yes p hp (by exact_mod_cast pa))
  let r : ℤ := a
  let t : ℤ := b*u
  have rt : r*t=(q:ℤ)*u := by unfold r t; rw [← mul_assoc,← Nat.cast_mul,← eq]
  have qunit := coprime_two (show (q:ℤ)%2=1 by omega)
  have odd : IsCoprime r 2 := qunit.of_isCoprime_of_dvd_left aq
  have cr : IsCoprime r t := ab.mul_right (qu.of_isCoprime_of_dvd_left aq)
  have ts : IsCoprime (scale r t) t := by
    unfold scale
    rw [show 2*t^2=2*t*t by ring]
    exact cr.pow_left.add_mul_right_left _
  have rs : IsCoprime (scale r t) r := by
    unfold scale
    rw [add_comm,show r^2=r*r by ring]
    exact (odd.symm.mul_left cr.symm.pow_left).add_mul_right_left _
  refine ⟨r,t,by rw [← rt];exact rs.mul_right ts,ts,coprime_at_primes ?_⟩
  intro p hp bad pq
  have prime := Nat.prime_iff_prime_int.mp hp
  have no2 : ¬(p:ℤ) ∣ 2 := forbid hp qunit pq
  have di : (p:ℤ) ∣ 4*N*r*t := by
    rw [show 4*N*r*t=4*N*(r*t) by ring,rt]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left pq _) _
  unfold re scale at bad
  rw [show M*(r^2-2*t^2)-4*N*r*t+(r^2+2*t^2)*X=
        r^2*(M+X)-2*t^2*(M-X)-4*N*r*t by ring] at bad
  have core := dvd_add bad di
  rw [sub_add_cancel] at core
  by_cases pr : (p:ℤ) ∣ r
  · have noT : ¬(p:ℤ) ∣ t := forbid hp cr pr
    have noT2 : ¬(p:ℤ) ∣ t^2 := fun h => noT (prime.dvd_of_dvd_pow h)
    have minus := dvd_sub (dvd_mul_of_dvd_left (dvd_pow pr (by decide : 2≠0)) (M+X)) core
    rw [sub_sub_cancel] at minus
    have pm := (prime.dvd_mul.mp minus).resolve_left
      (fun h => (prime.dvd_mul.mp h).elim no2 noT2)
    exact at_most_one hp qunit pq co norm (yes p hp (by unfold r at pr;exact_mod_cast pr)) pm
  · have pt : (p:ℤ) ∣ t := (prime.dvd_mul.mp (by rw [rt];exact dvd_mul_of_dvd_left pq _ : (p:ℤ) ∣ r*t)).resolve_left pr
    have plus := dvd_add core (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow pt (by decide : 2≠0)) 2) (M-X))
    rw [sub_add_cancel] at plus
    have pm := (prime.dvd_mul.mp plus).resolve_left (fun h => pr (prime.dvd_of_dvd_pow h))
    have pd : p ∣ q := by exact_mod_cast pq
    rw [eq] at pd
    exact no p hp ((hp.dvd_mul.mp pd).resolve_left (fun h => pr (by unfold r;exact_mod_cast h))) pm

#print axioms choose_axis
end NormFactor
