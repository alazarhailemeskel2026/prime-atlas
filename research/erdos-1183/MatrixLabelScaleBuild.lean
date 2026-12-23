import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import MatrixLabelScales

/-!
# Prime supply for the scales of Section 11

We use a coarse elementary form of the central binomial argument for
Bertrand's postulate. The square of the product of primes through n is
at most 2^(5n), by a single split at the upper integer half. For
n ≥ 2^20 an integer power comparison absorbs the factors from primes
at most √(2n). The resulting interval [n+1,2n] suffices at all retained
scales after choosing the first exponent.
-/

set_option autoImplicit false

namespace MatrixLabel
open Finset

namespace PrimeSupply
variable {p n k : ℕ}

private theorem not_factorial (hp : p.Prime) (hk : k < p) : ¬ p ∣ k.factorial := by
  induction k with
  | zero => exact hp.not_dvd_one
  | succ k ih =>
    rw [Nat.factorial_succ,hp.dvd_mul]
    exact not_or.mpr ⟨fun h => hk.not_ge (Nat.le_of_dvd (by omega) h),ih (by omega)⟩

private theorem prime_choose (hp : p.Prime) (hk : k ≤ n) (hn : p ≤ n)
    (h₁ : k < p) (h₂ : n-k < p) : p ∣ n.choose k := by
  have hd := Nat.dvd_factorial hp.pos hn
  rw [← Nat.choose_mul_factorial_mul_factorial hk,hp.dvd_mul,hp.dvd_mul] at hd
  exact (hd.resolve_right (not_factorial hp h₂)).resolve_right (not_factorial hp h₁)

def smallPrimes (n : ℕ) : Finset ℕ := (range (n+1)).filter Nat.Prime
def smallProd (n : ℕ) : ℕ := ∏ p ∈ smallPrimes n, p

private theorem smallPrimes_iff : p ∈ smallPrimes n ↔ p ≤ n ∧ p.Prime := by
  simp only [smallPrimes,mem_filter,mem_range,Nat.lt_succ_iff]

private theorem split_primes (hk : k ≤ n) (hb : n-k ≤ k) :
    smallProd n ≤ smallProd k * 2^n := by
  have hs : smallPrimes k ⊆ smallPrimes n := fun p hp =>
    smallPrimes_iff.mpr ⟨(smallPrimes_iff.mp hp).1.trans hk,(smallPrimes_iff.mp hp).2⟩
  have hd : (∏ p ∈ smallPrimes n \ smallPrimes k, p) ∣ n.choose k := by
    refine prod_primes_dvd _ (fun _ hp =>
      (smallPrimes_iff.mp (mem_sdiff.mp hp).1).2.prime) ?_
    intro p hp
    obtain ⟨hn,hk'⟩ := mem_sdiff.mp hp
    obtain ⟨hpn,hp'⟩ := smallPrimes_iff.mp hn
    have hkp : k < p := lt_of_not_ge fun h => hk' (smallPrimes_iff.mpr ⟨h,hp'⟩)
    exact prime_choose hp' hk hpn hkp (hb.trans_lt hkp)
  have hu := (Nat.le_of_dvd (Nat.choose_pos hk) hd).trans (Nat.choose_le_two_pow n k)
  unfold smallProd
  rw [← prod_sdiff hs,mul_comm]
  exact Nat.mul_le_mul_left _ hu

theorem small_bound (n : ℕ) : (smallProd n)^2 ≤ 2^(5*n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 5
    · have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
    let k := (n+1)/2
    have hkn : k < n := by unfold k; omega
    have hb : n-k ≤ k := by unfold k; omega
    apply (Nat.pow_le_pow_left (split_primes hkn.le hb) 2).trans
    rw [mul_pow,← pow_mul]
    apply (Nat.mul_le_mul_right _ (ih k hkn)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)

private theorem central_bound (hn : 2 < n)
    (hmiss : ¬ ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n) :
    Nat.centralBinom n ≤ (2*n)^(Nat.sqrt (2*n)+1) * smallProd (2*n/3) := by
  let I := range (2*n+1)
  let A := range (Nat.sqrt (2*n)+1)
  let B := smallPrimes (2*n/3)
  have hA : A ⊆ I := range_mono (Nat.succ_le_succ (Nat.sqrt_le_self _))
  have hB : B ⊆ I := by
    intro p hp
    exact mem_range.mpr (by have := (smallPrimes_iff.mp hp).1; omega)
  have he₁ : (2*n)^(Nat.sqrt (2*n)+1) =
      ∏ p ∈ I, if p ∈ A then 2*n else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hA,prod_const,card_range]
  have he₂ : smallProd (2*n/3) = ∏ p ∈ I, if p ∈ B then p else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hB]
    rfl
  rw [← Nat.prod_pow_factorization_centralBinom,he₁,he₂,← prod_mul_distrib]
  refine prod_le_prod' fun p hp => ?_
  have hu : 1 ≤ if p ∈ B then p else 1 := by
    split
    · exact (smallPrimes_iff.mp ‹p ∈ B›).2.pos
    · exact le_rfl

  by_cases ha : p ∈ A
  · rw [if_pos ha]
    exact (Nat.pow_factorization_choose_le (p := p) (k := n) (by omega : 0 < 2*n)).trans
      (Nat.le_mul_of_pos_right _ hu)
  rw [if_neg ha,one_mul]
  by_cases hb : p ∈ B
  · rw [if_pos hb]
    have hs : Nat.sqrt (2*n) < p := by
      simp only [A,mem_range,Nat.lt_succ_iff,not_le] at ha
      exact ha
    have hm : (Nat.centralBinom n).factorization p ≤ 1 :=
      Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hs)
    exact (Nat.pow_le_pow_right (smallPrimes_iff.mp hb).2.pos hm).trans_eq (pow_one p)
  rw [if_neg hb]
  have hz : (Nat.centralBinom n).factorization p = 0 := by
    by_cases hpp : p.Prime
    · have hpn : p ≤ n := le_of_not_gt fun h =>
        hmiss ⟨p,hpp,h,Nat.lt_succ_iff.mp (mem_range.mp hp)⟩
      have hk : 2*n/3 < p := lt_of_not_ge fun h => hb (smallPrimes_iff.mpr ⟨h,hpp⟩)
      exact Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn (by omega)
    exact Nat.factorization_eq_zero_of_non_prime _ hpp
  rw [hz,pow_zero]

private theorem power64 (k : ℕ) (hk : 1024 ≤ k) : k^64 ≤ 2^k := by
  have h (x : ℕ) (hx : 16 ≤ x) : 64*(x+1) ≤ 2^x := by
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ y _ ih =>
      rw [pow_succ]
      omega
  apply (Nat.pow_le_pow_left
    ((show k ≤ 64*(k/64+1) by omega).trans (h (k/64) (by omega))) 64).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem small_factors (hn : 1048576 ≤ n) :
    (n*(2*n)^(Nat.sqrt (2*n)+1))^64 ≤ 2^(16*n) := by
  let t := Nat.sqrt (2*n)
  have ht : 1024 ≤ t := Nat.le_sqrt'.mpr (by omega)
  have hu : 2*n ≤ (t+1)^2 := (Nat.lt_succ_sqrt' _).le
  have hb : n*(2*n)^(t+1) ≤ (t+1)^(2*(t+2)) := by
    rw [pow_mul,pow_succ' _ (t+1)]
    exact Nat.mul_le_mul ((show n ≤ 2*n by omega).trans hu) (Nat.pow_le_pow_left hu _)
  apply (Nat.pow_le_pow_left hb 64).trans
  rw [← pow_mul,mul_comm _ 64,pow_mul]
  apply (Nat.pow_le_pow_left (power64 (t+1) (by omega)) _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have h₁ : (t+1)*(t+2) ≤ (2*t)*(2*t) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₂ : t^2 ≤ 2*n := Nat.sqrt_le' _
  linarith

theorem bertrand (hn : 1048576 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n := by
  by_contra hmiss
  have hp : (smallProd (2*n/3))^64 ≤ 2^(5*(2*n/3)*32) := by
    rw [show 64 = 2*32 by rfl,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (small_bound _) 32
  have hc : (n*Nat.centralBinom n)^64 ≤ (4^n)^64 := by
    apply (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left n (central_bound (by omega : 2 < n) hmiss)) 64).trans
    rw [← mul_assoc,mul_pow]
    apply (Nat.mul_le_mul (small_factors hn) hp).trans
    rw [← pow_add,show (4:ℕ) = 2^2 by rfl,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.pow_lt_pow_left (Nat.four_pow_lt_mul_centralBinom n (by omega))
    (by decide : 64 ≠ 0)).not_ge hc

#print axioms small_bound
#print axioms bertrand

end PrimeSupply
end MatrixLabel

/-!
# Construction of a common scale schedule

At every retained fourth power the prime interval contains a prime by
the integer version of Bertrand's postulate. The two floor resolutions
are positive and have product at most the chosen prime.
-/

set_option autoImplicit false

namespace MatrixLabel
open Real
noncomputable section

theorem floor_root (Q k : ℕ) (hQ : 0 < Q) (hk : 0 < k) :
    let a := ⌊(Q:ℝ)^(1/(k:ℝ))⌋₊
    0 < a ∧ a^k ≤ Q ∧ Q < (a+1)^k := by
  let x := (Q:ℝ)^(1/(k:ℝ))
  let a := ⌊x⌋₊
  have hq : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hx : 1 ≤ x := Real.one_le_rpow hq (by positivity)
  have he : x^k = (Q:ℝ) := by
    unfold x
    rw [← rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),rpow_one]
  have ha : 1 ≤ a := (Nat.le_floor_iff (zero_le_one.trans hx)).mpr (by simpa using hx)

  have hl := (pow_le_pow_left₀ (by positivity : 0 ≤ (a:ℝ))
    (Nat.floor_le (zero_le_one.trans hx)) k).trans_eq he
  have hu := pow_lt_pow_left₀ (Nat.lt_floor_add_one x) (zero_le_one.trans hx) hk.ne'
  rw [he] at hu
  exact ⟨ha,by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem resolution_of_prime (Q : ℕ) (hQ : Q.Prime) :
    ∃ S : Scale, S.Q = Q ∧ S.Regular := by
  let P := ⌊(Q:ℝ)^(1/4:ℝ)⌋₊
  let F := ⌊(Q:ℝ)^(1/100:ℝ)⌋₊
  have hP : 0 < P ∧ P^4 ≤ Q ∧ Q < (P+1)^4 := by
    simpa only [Nat.cast_ofNat] using floor_root Q 4 hQ.pos (by decide)
  have hF : 0 < F ∧ F^100 ≤ Q ∧ Q < (F+1)^100 := by
    simpa only [Nat.cast_ofNat] using floor_root Q 100 hQ.pos (by decide)
  have h₁ : F^4 ≤ Q := (Nat.pow_le_pow_right hF.1 (by decide)).trans hF.2.1
  have h₂ : (P*F)^4 ≤ Q^4 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul hP.2.1 h₁).trans
      (by rw [← sq]; exact Nat.pow_le_pow_right hQ.pos (by decide))
  have h₃ : P*F ≤ Q := le_of_not_gt fun hb =>
    (Nat.pow_lt_pow_left hb (by decide : 4 ≠ 0)).not_ge h₂
  exact ⟨⟨Q,P,F,hQ.pos,hP.1,hF.1,h₃⟩,rfl,⟨hQ,hP.2.1,hP.2.2,hF.2.1,hF.2.2⟩⟩

theorem prime_interval {x : ℝ} (hx : 20 ≤ x) :
    ∃ S : Scale, S.Regular ∧ (2:ℝ)^x ≤ S.Q ∧ (S.Q:ℝ) ≤ (2:ℝ)^(1+x) := by
  let y := (2:ℝ)^x
  have hy : 1048576 ≤ y := by
    have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hx
    norm_num at h
    exact h
  have ht : 0 ≤ y := by linarith
  have hn : 1048576 ≤ ⌊y⌋₊ := (Nat.le_floor_iff ht).mpr (by exact_mod_cast hy)
  obtain ⟨p,hp,hl,hu⟩ := PrimeSupply.bertrand hn
  obtain ⟨S,he,hr⟩ := resolution_of_prime p hp
  refine ⟨S,hr,?_⟩
  rw [he,rpow_add (by norm_num : (0:ℝ) < 2),rpow_one]
  have h₁ : (⌊y⌋₊:ℝ)+1 ≤ p := by exact_mod_cast hl
  have h₂ : (p:ℝ) ≤ 2*⌊y⌋₊ := by exact_mod_cast hu
  exact ⟨(Nat.lt_floor_add_one y).le.trans h₁,
    h₂.trans (mul_le_mul_of_nonneg_left (Nat.floor_le ht) (by norm_num))⟩

theorem schedule_exists {s : ℕ} {c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    Nonempty (Schedule s c) := by
  let b := 20*(s:ℝ)/(4*c)
  let first := ⌈b⌉₊+1
  let x (j : ℕ) := 4*c*(j:ℝ)^3/s
  have h (j : ℕ) (hj : first ≤ j) : 20 ≤ x j := by
    have hj₁ : 1 ≤ j := le_trans (Nat.succ_pos _) hj
    have hj₂ : 1 ≤ (j:ℝ) := by exact_mod_cast hj₁
    have hb : b ≤ (j:ℝ)^3 :=
      (Nat.le_ceil b).trans ((Nat.cast_le.mpr (show ⌈b⌉₊ ≤ j from
        (Nat.le_succ _).trans hj)).trans (le_self_pow₀ hj₂ (by decide)))
    rw [show b = 20*(s:ℝ)/(4*c) by rfl,div_le_iff₀ (by positivity),mul_comm _ (4*c)] at hb
    exact (le_div_iff₀ (by positivity : 0 < (s:ℝ))).mpr hb
  have hex (j : ℕ) : ∃ S : Scale, S.Regular ∧
      (2:ℝ)^(x (max first j)) ≤ S.Q ∧
        (S.Q:ℝ) ≤ (2:ℝ)^(1+x (max first j)) :=
    prime_interval (h _ (le_max_left _ _))
  choose scale hr hq using hex
  refine ⟨⟨first,Nat.succ_pos _,scale,hr,?_⟩⟩
  intro j hj
  simpa only [max_eq_right hj,x] using hq j

#print axioms floor_root
#print axioms schedule_exists

end
end MatrixLabel
