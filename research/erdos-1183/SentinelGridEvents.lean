import SentinelGridInteger
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite auxiliary events for sets of slow labels

Each input has a finite dyadic alphabet. A test names a set of distinct
inputs from one scale, independently of the order in which they occur.
For a fixed difference the admissible draws form a Cartesian product,
giving the product probability estimate directly by counting. A first
moment bound over differences gives a simultaneous test for every
origin, step, list of prescribed bins and choice of positions.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelGrid
open Finset
open scoped Classical

abbrev Draw {V : Type} (q : V → ℕ) := ∀ v : V, Fin (2 ^ q v)

structure Test (V : Type) where
  m : ℕ
  ell : ℕ
  h : ℕ
  sites : Finset V

namespace Test
variable {V : Type} (T : Test V)

def H := 2^T.ell
def P := 2^T.h
def cap := 2^(T.m - T.m/16)

structure Valid (q : V → ℕ) : Prop where
  large : 4096 ≤ T.m
  bins : 1 ≤ T.h
  reach : ∀ v ∈ T.sites, T.m ≤ T.ell + q v
  enough : T.m ≤ 8 * (T.h * T.sites.card)
  few : 1000 * T.sites.card ≤ T.m

variable {T} {q : V → ℕ}

theorem Valid.nonempty (h : T.Valid q) : T.sites.Nonempty := by
  have he := h.enough
  have hl := h.large
  apply card_pos.mp
  by_contra hn
  rw [show T.sites.card = 0 by omega,mul_zero,mul_zero] at he
  omega

theorem Valid.bins_le (h : T.Valid q) : 2 ≤ T.P :=
  (pow_one (2 : ℕ)).ge.trans (Nat.pow_le_pow_right (by decide) h.bins)

theorem Valid.cover (h : T.Valid q) {v : V} (hv : v ∈ T.sites) :
    2 ^ T.m ≤ T.H * 2 ^ q v := by
  rw [H,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (h.reach v hv)

variable (T) (q)
def testsAt (r : ℕ) (v : V) : Finset (Fin (2 ^ q v)) :=
  if v ∈ T.sites then
    univ.filter (fun j => Near T.H T.P (2 ^ q v) r j.val)
  else univ

def interval := (range (2^T.m)).filter (fun r => T.H * T.P ≤ r)

theorem mem_interval {r : ℕ} :
    r ∈ T.interval ↔ r < 2^T.m ∧ T.H * T.P ≤ r := by
  rw [interval,mem_filter,mem_range]

variable [Fintype V] [DecidableEq V]

def hit (r : ℕ) := Fintype.piFinset (T.testsAt q r)

def differences (X : Draw q) := T.interval.filter (fun r => X ∈ T.hit q r)

def bad : Finset (Draw q) := univ.filter (fun X => T.cap < (T.differences q X).card)

variable {T q} {r : ℕ} {X Y : Draw q}

theorem mem_hit : X ∈ T.hit q r ↔
    ∀ v ∈ T.sites, Near T.H T.P (2 ^ q v) r (X v).val := by
  rw [hit,Fintype.mem_piFinset]
  constructor
  · intro h v hv
    have hh := h v
    rw [testsAt,if_pos hv] at hh
    exact (mem_filter.mp hh).2
  · intro h v
    rw [testsAt]
    split
    · exact mem_filter.mpr ⟨mem_univ _,h v (by assumption)⟩
    · exact mem_univ _

theorem mem_differences : r ∈ T.differences q X ↔
    r < 2^T.m ∧ T.H*T.P ≤ r ∧
    ∀ v ∈ T.sites, Near T.H T.P (2 ^ q v) r (X v).val := by
  rw [differences,mem_filter,mem_interval,mem_hit,and_assoc]

theorem mem_bad : X ∈ T.bad q ↔ T.cap < (T.differences q X).card := by
  rw [bad,mem_filter,and_iff_right (mem_univ _)]

theorem differences_eq (h : ∀ v ∈ T.sites, X v = Y v) :
    T.differences q X = T.differences q Y := by
  ext r
  rw [mem_differences,mem_differences]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact forall_congr' (fun v => forall_congr' (fun hv => by rw [h v hv]))

theorem localized (F : Finset (Test V)) (q : V → ℕ) :
    PredictableSigns.Localized (fun T => T.bad q) F Test.sites := by
  intro T _ X Y he hx
  apply mem_bad.mpr
  rw [← differences_eq he]
  exact mem_bad.mp hx

private theorem support_power (S : Finset V) (a : ℕ) :
    (∏ v, if v ∈ S then a else 1) = a^S.card := by
  rw [← prod_filter,show univ.filter (fun x => x ∈ S) = S by ext; simp, prod_const]

theorem hit_count (h : T.Valid q) (hr : r ∈ T.interval) :
    (T.hit q r).card * T.P^T.sites.card ≤ Fintype.card (Draw q) * 16^T.sites.card := by
  obtain ⟨hr,hl⟩ := (mem_interval _).mp hr
  rw [hit,Fintype.card_piFinset,← support_power T.sites T.P,← support_power T.sites 16]
  unfold Draw
  rw [Fintype.card_pi,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod'
  intro v _
  rw [Fintype.card_fin, testsAt]
  by_cases hv : v ∈ T.sites
  · rw [if_pos hv,if_pos hv,if_pos hv,mul_comm (2 ^ q v)]
    exact fin_numerator_count (Nat.two_pow_pos _) h.bins_le hl (hr.le.trans (h.cover hv))
  · simp [hv]

theorem count_eq (T : Test V) (q : V → ℕ) :
    (∑ X : Draw q, (T.differences q X).card) = ∑ r ∈ T.interval, (T.hit q r).card := by
  simp_rw [differences,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [← card_filter,show univ.filter (fun X => X ∈ T.hit q r) = T.hit q r by ext; simp]

theorem markov (h : T.Valid q) :
    (T.bad q).card * T.cap * T.P^T.sites.card ≤
      2^T.m * (Fintype.card (Draw q) * 16^T.sites.card) := by
  have hc : (T.bad q).card * T.cap ≤ ∑ X : Draw q, (T.differences q X).card := by
    calc
      _ = ∑ _X ∈ T.bad q, T.cap := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ X ∈ T.bad q, (T.differences q X).card := sum_le_sum (fun _ hx => (mem_bad.mp hx).le)
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [count_eq,sum_mul]
  calc
    _ ≤ ∑ _r ∈ T.interval, Fintype.card (Draw q) * 16^T.sites.card :=
      sum_le_sum (fun _ hr => hit_count h hr)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_range _).le)

/-- Failure probability at most two to the negative integer part of m/20. -/
theorem bad_count (h : T.Valid q) :
    (T.bad q).card * 2^(T.m/20) ≤ Fintype.card (Draw q) := by
  have he : T.m/20 + (T.m + 4 * T.sites.card) ≤
      T.m - T.m/16 + T.h*T.sites.card := by
    have ht := h.enough
    have hf := h.few
    omega
  have he' : 2^(T.m/20) * 2^(T.m + 4 * T.sites.card) ≤ T.cap * T.P^T.sites.card := by
    rw [cap,P,← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) he
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (T.m + 4 * T.sites.card))
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ he').trans ?_
  rw [← mul_assoc]
  refine (markov h).trans_eq ?_
  rw [pow_add,pow_mul,show (2:ℕ)^4 = 16 by decide]
  ring

end Test

#print axioms Test.localized
#print axioms Test.hit_count
#print axioms Test.count_eq
#print axioms Test.markov
#print axioms Test.bad_count

end SentinelGrid
