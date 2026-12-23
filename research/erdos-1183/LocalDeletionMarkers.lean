import LocalDeletionBatch
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Lower tail of successful proposals

A sharp enough lower-tail bound for the first marker witness is obtained
by weighting a success by exp(-1/2). Probabilities can differ across the
chosen sites. A tilted failure has charge at most exp(-μ/9) where μ is
the sum of their success probabilities.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Event

variable {V : Type} [Fintype V] [DecidableEq V]

def wins (S : Finset V) (x : V → Bool) : ℕ :=
  (S.filter fun v => x v = true).card

def low (S : Finset V) (μ : ℝ) : Event V where
  support := S
  bad := univ.filter fun x => (wins S x : ℝ) < μ / 2
  reads := by
    intro x y h hx
    have he : wins S x = wins S y := by
      unfold wins
      congr 1
      exact filter_congr fun v hv => by rw [h v hv]
    exact mem_filter.mpr ⟨mem_univ _, he ▸ (mem_filter.mp hx).2⟩

theorem low_iff (S : Finset V) (μ : ℝ) (x : V → Bool) :
    x ∈ (low S μ).bad ↔ (wins S x : ℝ) < μ / 2 := by simp [low]

/-- The fourth power of 9/8 exceeds 8/5. -/
private theorem exp_weight : Real.exp (-(1 / 2 : ℝ)) ≤ 5 / 8 := by
  have h : (8 / 5 : ℝ) ≤ Real.exp (1 / 2) := by
    calc
      _ ≤ (1/8 + 1 : ℝ) ^ 4 := by norm_num
      _ ≤ Real.exp (1 / 8) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- Average of the product of weights on a prescribed set of sites. -/
theorem exp_wins (T : Trial V) (S : Finset V) :
    (∑ x, T.law.weight x * Real.exp (-(wins S x : ℝ) / 2)) ≤
      Real.exp (-(3 / 8) * ∑ v ∈ S, T.r v) := by
  let p := fun u : V => Law.proposal (T.r u) (T.valid u)
  let f : V → Bool → ℝ := fun v b =>
    if v ∈ S then if b then Real.exp (-(1 / 2)) else 1 else 1
  have hp (x : V → Bool) :
      (∏ v, f v (x v)) = Real.exp (-(wins S x : ℝ) / 2) := by
    dsimp only [f]
    rw [← prod_filter, filter_mem_eq_inter, univ_inter, ← prod_filter, prod_const]
    rw [← Real.exp_nat_mul]
    unfold wins
    congr 1
    ring
  have he := Law.tensor_expect (α := fun _ : V => Bool) p f
  simp_rw [hp] at he
  have hpoint (v : V) :
      (∑ b, (p v).weight b * f v b) ≤
        if v ∈ S then Real.exp (-(3 / 8) * T.r v) else 1 := by
    by_cases h : v ∈ S
    · rw [if_pos h, Fintype.sum_bool]
      simp only [f, h, if_true, Bool.false_eq_true, if_false, p, Law.proposal, mul_one]
      refine le_trans ?_ (Real.add_one_le_exp _)
      linarith [mul_le_mul_of_nonneg_left exp_weight (T.valid v).1]
    · simp only [f, if_neg h, mul_one, Law.total, le_refl]
  have hn (v : V) : 0 ≤ ∑ b, (p v).weight b * f v b := by
    apply sum_nonneg
    intro b _
    apply mul_nonneg ((p v).nonneg _)
    dsimp only [f]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact zero_le_one
    · exact zero_le_one
  refine he.le.trans ?_
  refine (prod_le_prod (fun v _ => hn v) (fun v _ => hpoint v)).trans_eq ?_
  rw [← prod_filter, filter_mem_eq_inter, univ_inter, mul_sum, Real.exp_sum]

/-- Exponential Markov bound for fewer than half the mean. -/
theorem low_prob (T : Trial V) (S : Finset V) {μ : ℝ} (hμ : μ = ∑ v ∈ S, T.r v) :
    T.law.prob (low S μ).bad ≤ Real.exp (-μ / 8) := by
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (-μ/4))).mp
  calc
    _ = ∑ x ∈ (low S μ).bad, T.law.weight x * Real.exp (-μ / 4) := by
      rw [mul_comm, Law.prob, sum_mul]
    _ ≤ ∑ x ∈ (low S μ).bad, T.law.weight x * Real.exp (-(wins S x : ℝ) / 2) := by
      apply sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left
        (Real.exp_monotone (by linarith [(low_iff S μ x).mp hx])) (T.law.nonneg x)
    _ ≤ ∑ x, T.law.weight x * Real.exp (-(wins S x : ℝ) / 2) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _ => mul_nonneg (T.law.nonneg x) (Real.exp_pos _).le)
    _ ≤ _ := by
      refine (exp_wins T S).trans_eq ?_
      rw [← hμ, ← Real.exp_add]
      congr 1
      ring

/-- The same bound with the support penalty absorbed. -/
theorem low_charge (T : Trial V) (S : Finset V) {μ : ℝ} (hμ : μ = ∑ v ∈ S, T.r v) :
    (low S μ).charge T ≤ Real.exp (-μ / 9) := by
  have hm : 0 ≤ μ := hμ.symm ▸ (sum_nonneg fun v _ => (T.valid v).1 : 0 ≤ ∑ v ∈ S, T.r v)
  rw [charge]
  refine (mul_le_mul_of_nonneg_right (low_prob T S hμ) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_monotone
  change -μ / 8 + 2 * T.τ * (∑ v ∈ S, T.r v) ≤ _
  rw [← hμ]
  linarith [mul_le_mul_of_nonneg_right T.small hm]

#print axioms exp_wins
#print axioms low_prob
#print axioms low_charge

end Event
end LocalDeletion
end

/-!
# Binomial estimates for witness counts

The term at t in the expansion of (1+z)^N is at most exp(Nz).
Increasing z by an exponential factor gives the tail estimate used for
positive markers, superseded proposals and simultaneous deficient words.
This avoids separate factorial estimates and also applies when t > N.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion

theorem binomial_term (N t : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (N.choose t : ℝ) * z ^ t ≤ Real.exp (N * z) := by
  by_cases ht : t ≤ N
  · have hp : (N.choose t : ℝ) * z ^ t ≤ (z + 1) ^ N := by
      rw [add_pow]
      have hn (k) (_ : k ∈ range (N+1)) :
          0 ≤ z ^ k * (1:ℝ) ^ (N-k) * (N.choose k : ℝ) :=
        mul_nonneg (mul_nonneg (pow_nonneg hz _) (by simp)) (Nat.cast_nonneg _)
      simpa only [one_pow,mul_one,mul_comm (N.choose t : ℝ)] using
        single_le_sum hn (mem_range.mpr (Nat.lt_succ_of_le ht))
    rw [Real.exp_nat_mul]
    exact hp.trans (pow_le_pow_left₀ (add_nonneg hz zero_le_one) (Real.add_one_le_exp z) _)
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge ht), Nat.cast_zero, zero_mul]
    exact (Real.exp_pos _).le

theorem binomial_tail {N t : ℕ} {A y : ℝ} (hA : 0 ≤ A)
    (h : N * (A * Real.exp (y+1)) ≤ t) :
    (N.choose t : ℝ) * A ^ t ≤ Real.exp (-(t * y)) := by
  have hp := (binomial_term N t (mul_nonneg hA (Real.exp_pos (y + 1)).le)).trans
    (Real.exp_monotone h)
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (t * (y + 1)))).mp
  rw [← Real.exp_add, show -(t * y) + t * (y+1) = (t : ℝ) by ring]
  rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc] at hp
  exact hp

/-- A row with u sites, at most a fraction β of which may be positive. -/
theorem positive_tail {u h : ℕ} {β A y : ℝ} (hA : 0 ≤ A)
    (hy : 0 ≤ y) (hsize : u * β ≤ h) (hsmall : A * Real.exp (y+1) ≤ β) :
    (u.choose h : ℝ) * A ^ h ≤ Real.exp (-(u * (β * y))) := by
  have ht := (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg u)).trans hsize
  refine (binomial_tail hA ht).trans (Real.exp_monotone (neg_le_neg ?_))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsize hy

/-- If h ≥ μ/4, a sufficiently small tail of higher proposal rates
covers the two-success witnesses on the row. -/
theorem superseded_tail {u h : ℕ} {p A μ : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A)
    (hμ : μ = u * p) (hsize : μ / 4 ≤ h) (hsmall : A * Real.exp 2 ≤ 1 / 4) :
    (u.choose h : ℝ) * (p * A) ^ h ≤ Real.exp (-μ / 9) := by
  have h0 : 0 ≤ μ := hμ.symm ▸ mul_nonneg (Nat.cast_nonneg u) hp
  have hs : u * (p * A * Real.exp (1+1)) ≤ h := by
    rw [show (1:ℝ)+1 = 2 by norm_num, mul_assoc p A, ← mul_assoc, ← hμ]
    exact (mul_le_mul_of_nonneg_left hsmall h0).trans (by linarith)
  exact (binomial_tail (mul_nonneg hp hA) hs).trans (Real.exp_monotone (by linarith))

/-- The simultaneous deficient-record estimate. The hypothesis hcount
comes from the second summand in the threshold t. -/
theorem deficient_tail {N t : ℕ} {μ D y : ℝ} (hcount : N ≤ (t:ℝ) * Real.exp D)
    (hgap : D + y + 2 ≤ μ / 9) :
    (N.choose t : ℝ) * (2 * Real.exp (-μ / 9)) ^ t ≤ Real.exp (-(t * y)) := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  apply binomial_tail (mul_nonneg (by norm_num) (Real.exp_pos _).le)
  calc
    _ ≤ t * Real.exp D * (Real.exp 1 * Real.exp (-μ / 9) * Real.exp (y + 1)) := by
      refine mul_le_mul hcount ?_ ?_ (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (Real.exp_pos _).le
      · exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc (t:ℝ), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))

#print axioms binomial_tail
#print axioms deficient_tail

end LocalDeletion
end

/-!
# Marker assignments and their two witnesses

Proposals are indexed by a letter and a stage. The assigned marker is the
greatest successful stage for the letter, or the bottom stage if none
succeeded. On a record of distinct letters a shortage of markers at a
specified stage is witnessed by a shortage of successes there or by many
of those successes being superseded. The record can exclude its anchor.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker

variable {L J : Type} [Fintype L] [DecidableEq L] [Fintype J] [LinearOrder J] [OrderBot J]

/-- Every marker is chosen from the finite stage alphabet. -/
def initial (x : L × J → Bool) (u : L) : J :=
  (univ.filter fun i => x (u,i) = true).sup id

/-- The proposals on a letter strictly above the specified stage. -/
def higher (u : L) (i : J) : Finset (L × J) :=
  univ.filter fun v => v.1 = u ∧ i < v.2

omit [OrderBot J] in
theorem mem_higher {u : L} {i : J} {v : L × J} :
    v ∈ higher u i ↔ v.1 = u ∧ i < v.2 := by simp [higher]

theorem later_iff (x : L × J → Bool) (u : L) (i : J) :
    i < initial x u ↔ ∃ v ∈ higher u i, x v = true := by
  rw [initial, Finset.lt_sup_iff]
  constructor
  · rintro ⟨j,hj,hi⟩
    exact ⟨(u,j),mem_higher.mpr ⟨rfl,hi⟩,(mem_filter.mp hj).2⟩
  · rintro ⟨⟨w,j⟩,hv,hx⟩
    obtain ⟨hw,hi⟩ := mem_higher.mp hv
    change w = u at hw
    subst w
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hx⟩,hi⟩

/-- Proposals at stage i on all letters of record A. -/
def base (A : Finset L) (i : J) : Finset (L × J) := A.image fun u => (u,i)

omit [Fintype L] [Fintype J] [OrderBot J] in
theorem mem_base {A : Finset L} {i : J} {v : L × J} :
    v ∈ base A i ↔ v.1 ∈ A ∧ v.2 = i := by
  obtain ⟨u,j⟩ := v
  simp [base, eq_comm]

theorem count_filter_eq {K : Type} [Fintype K] (P : K → Prop) [DecidablePred P] :
    Family.count P = (univ.filter P).card := by
  unfold Family.count
  congr 1
  exact filter_congr_decidable univ P _

omit [Fintype L] [Fintype J] [OrderBot J] in
/-- All counted letters have distinct proposals at the common stage. -/
theorem wins_base (A : Finset L) (i : J) (x : L × J → Bool) :
    Event.wins (base A i) x = Family.count (fun a : ↥A => x (a.val,i) = true) := by
  rw [Event.wins, count_filter_eq]
  apply Eq.symm
  refine card_bij (fun a _ => (a.val,i)) ?_ ?_ ?_
  · intro a ha
    exact mem_filter.mpr ⟨mem_base.mpr ⟨a.property,rfl⟩, (mem_filter.mp ha).2⟩
  · intro a _ b _ h
    exact Subtype.ext (congrArg Prod.fst h)
  · rintro ⟨u,j⟩ hv
    obtain ⟨hv,hx⟩ := mem_filter.mp hv
    obtain ⟨hu,hj⟩ := mem_base.mp hv
    change j = i at hj
    subst j
    exact ⟨⟨u,hu⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

/-- A success superseded by some later success. -/
def superseded (u : L) (i : J) (x : L × J → Bool) : Prop :=
  x (u,i) = true ∧ i < initial x u

/-- The number of letters assigned stage i in the given record. -/
def atStage (A : Finset L) (i : J) (x : L × J → Bool) : ℕ :=
  Family.count fun a : ↥A => initial x a.val = i

omit [Fintype L] in
theorem wins_le (A : Finset L) (i : J) (x : L × J → Bool) :
    Event.wins (base A i) x ≤ atStage A i x +
      Family.count (fun a : ↥A => superseded a.val i x) := by
  rw [wins_base, atStage, count_filter_eq, count_filter_eq, count_filter_eq]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro a ha
  have hs := (mem_filter.mp ha).2
  have hle : i ≤ initial x a.val :=
    Finset.le_sup (f := id) (mem_filter.mpr ⟨mem_univ _,hs⟩)
  rcases hle.eq_or_lt with he | hl
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he.symm⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hs,hl⟩)

/-- If h is the ceiling of μ/4, this implication works even when μ/4
is integral. The first witness uses a strict lower tail. -/
theorem deficient {μ δ : ℝ} {h : ℕ} (hh : (h:ℝ) < μ / 4 + 1) (hδ : δ ≤ μ / 4)
    (A : Finset L) (i : J) (x : L × J → Bool) (hx : (atStage A i x : ℝ) < δ) :
    x ∈ (Event.low (base A i) μ).bad ∨
      h ≤ Family.count (fun a : ↥A => superseded a.val i x) := by
  rw [Event.low_iff]
  by_contra hc
  have h1 := le_of_not_gt (fun h => hc (Or.inl h))
  have h2 := Nat.lt_of_not_ge (fun h => hc (Or.inr h))
  have h3 : (Family.count (fun a : ↥A => superseded a.val i x) : ℝ) + 1 ≤ h := by
    exact_mod_cast Nat.succ_le_of_lt h2
  have h4 := Nat.cast_le (α := ℝ) |>.mpr (wins_le A i x)
  rw [Nat.cast_add] at h4
  linarith

/-- Proposal indices used by a whole record. -/
def pool (A : Finset L) (v : L × J) : Prop := v.1 ∈ A

variable {T : Trial (L × J)} {i : J} {A : Finset L} {R p : ℝ}
  {d : L × J → ℝ}

/-- Too many positive markers are certified by h distinct letters and
one successful positive proposal on each. -/
def excess (A : Finset L) (J : Type) [Fintype J] [LinearOrder J] [OrderBot J]
    (h : ℕ) : Family (L × J) :=
  Family.select (fun a : ↥A => Family.any (higher a.val (⊥ : J))) h

def active (A : Finset L) (x : L × J → Bool) : ℕ :=
  Family.count fun a : ↥A => ⊥ < initial x a.val

theorem excess_cover {h : ℕ} (hh : 0 < h)
    (hs : ∀ u ∈ A, (∑ v ∈ higher u ⊥, T.r v) ≤ R)
    (hd : ∀ v, 0 ≤ d v) (hr : ∀ v, T.r v ≤ d v * R) :
    (excess A J h).Covers T (pool A) (fun x => h ≤ active A x)
      ((A.card.choose h : ℝ) * (Real.exp (2 * T.τ) * R) ^ h) d := by
  have hf (a : ↥A) := Family.covers_any (hs a.val a.property) hd (fun v _ => hr v)
  have hu : Family.Separate (fun a : ↥A => fun v => v ∈ higher a.val (⊥:J)) := by
    intro a b v ha hb
    exact Subtype.ext ((mem_higher.mp ha).1.symm.trans (mem_higher.mp hb).1)
  have hlo := Family.covers_select hh hf hu hd
  rw [Fintype.card_coe] at hlo
  apply hlo.enlarge _ _ le_rfl hd
  · rintro v ⟨a,ha⟩
    change v.1 ∈ A
    rw [(mem_higher.mp ha).1]
    exact a.property
  · intro x hx
    exact hx.trans (Family.count_mono fun a ha => (later_iff x a.val ⊥).mp ha)

/-- At one letter require the designated success and a higher success. -/
def pair (u : L) (i : J) : Family (L × J) :=
  (Family.any (higher u i)).pin (u,i)

theorem pair_cover {u : L} (he : T.r (u,i) = p) (h1 : 1 ≤ d (u,i))
    (hs : (∑ v ∈ higher u i, T.r v) ≤ R)
    (hd : ∀ v, 0 ≤ d v) (hr : ∀ v ∈ higher u i, T.r v ≤ d v * R) :
    (pair u i).Covers T (fun v => v.1 = u) (superseded u i)
      (p * (Real.exp (4 * T.τ) * R)) d := by
  have hno : (u,i) ∉ higher u i := by simp [mem_higher]
  have hp := Family.covers_pin (Family.covers_any hs hd hr) hno h1
  apply hp.enlarge _ _ _ hd
  · rintro v (rfl|hv)
    · exact rfl
    · exact (mem_higher.mp hv).1
  · exact fun x hx => ⟨hx.1, (later_iff x u i).mp hx.2⟩
  · rw [he,show 4 * T.τ = 2 * T.τ + 2 * T.τ by ring, Real.exp_add]
    exact le_of_eq (by ring)

/-- Many supersessions can be witnessed using just two proposals
per selected letter. -/
def pairs (A : Finset L) (i : J) (h : ℕ) : Family (L × J) :=
  Family.select (fun a : ↥A => pair a.val i) h

theorem pairs_cover {h : ℕ} (hh : 0 < h)
    (he : ∀ u ∈ A, T.r (u,i) = p) (h1 : ∀ u ∈ A, 1 ≤ d (u,i))
    (hs : ∀ u ∈ A, (∑ v ∈ higher u i, T.r v) ≤ R)
    (hd : ∀ v, 0 ≤ d v) (hr : ∀ u ∈ A, ∀ v ∈ higher u i, T.r v ≤ d v * R) :
    (pairs A i h).Covers T (pool A)
      (fun x => h ≤ Family.count (fun a : ↥A => superseded a.val i x))
      ((A.card.choose h : ℝ) * (p * (Real.exp (4 * T.τ) * R)) ^ h) d := by
  have hf (a : ↥A) := pair_cover (he a.val a.property) (h1 a.val a.property)
    (hs a.val a.property) hd (hr a.val a.property)
  have hu : Family.Separate (fun a : ↥A => fun v : L × J => v.1 = a.val) :=
    fun a b _ ha hb => Subtype.ext (ha.symm.trans hb)
  have hlo := Family.covers_select hh hf hu hd
  rw [Fintype.card_coe] at hlo
  apply hlo.enlarge _ (fun x hx => hx) le_rfl hd
  rintro v ⟨a,ha⟩
  change v.1 ∈ A
  rw [ha]
  exact a.property

/-- The two kinds of witness for one deficient record. -/
def witnesses (A : Finset L) (i : J) (μ : ℝ) (h : ℕ) : Family (L × J) :=
  (Family.single (Event.low (base A i) μ)).add (pairs A i h)

omit [Fintype L] [Fintype J] [OrderBot J] in
theorem mean_base (he : ∀ u ∈ A, T.r (u,i) = p) :
    (∑ v ∈ base A i, T.r v) = A.card * p := by
  rw [base, sum_image]
  · exact (sum_congr rfl (fun u hu => he u hu)).trans (by rw [sum_const,nsmul_eq_mul])
  · exact fun _ _ _ _ h => congrArg Prod.fst h

/-- The record-wise estimate used before grouping several records.
The bounds on d include the loss from requiring a particular proposal.
For rates r_j, one can take d(u,j) = K r_j with K p ≥ 1 and K R ≥ 1. -/
theorem witness_cover {h : ℕ} {μ δ : ℝ} (hne : A.Nonempty)
    (he : ∀ u ∈ A, T.r (u,i) = p) (h1 : ∀ u ∈ A, 1 ≤ d (u,i))
    (hs : ∀ u ∈ A, (∑ v ∈ higher u i, T.r v) ≤ R)
    (hd : ∀ v, 0 ≤ d v) (hr : ∀ u ∈ A, ∀ v ∈ higher u i, T.r v ≤ d v * R)
    (hμ : μ = A.card * p) (hδ : δ ≤ μ / 4)
    (hh : 0 < h) (hlo : μ / 4 ≤ h) (hhi : (h:ℝ) < μ / 4 + 1)
    (hsmall : Real.exp (4 * T.τ) * R * Real.exp 2 ≤ 1 / 4) :
    (witnesses A i μ h).Covers T (pool A) (fun x => (atStage A i x : ℝ) < δ)
      (2 * Real.exp (-μ / 9)) d := by
  have hb : μ = ∑ v ∈ base A i, T.r v := hμ.trans (mean_base he).symm
  obtain ⟨u,hu⟩ := hne
  have hr0 : 0 ≤ R := (sum_nonneg fun v _ => (T.valid v).1).trans (hs u hu)
  have hp0 : 0 ≤ p := (T.valid (u,i)).1.trans_eq (he u hu)
  have hbudget := superseded_tail hp0 (mul_nonneg (Real.exp_pos _).le hr0) hμ hlo hsmall
  have hpair := (pairs_cover hh he h1 hs hd hr).enlarge (fun _ h => h)
    (fun _ h => h) hbudget hd
  have hlow : (Family.single (Event.low (base A i) μ)).Covers T (pool A)
      (fun x => x ∈ (Event.low (base A i) μ).bad) (Real.exp (-μ / 9)) d := by
    refine Family.single_covers _ ?_ ?_ (fun x hx => hx) (Event.low_charge T _ hb) hd ?_
    · exact ⟨(u,i), mem_base.mpr ⟨hu,rfl⟩⟩
    · exact fun v hv => (mem_base.mp hv).1
    · rintro ⟨w,j⟩ hv
      obtain ⟨hw,hj⟩ := mem_base.mp hv
      change j = i at hj
      subst j
      exact h1 w hw
  exact (hlow.add hpair).enlarge (fun _ h => h) (deficient hhi hδ A i)
    (by linarith) hd

#print axioms excess_cover
#print axioms deficient
#print axioms witness_cover

end Marker
end LocalDeletion
end
