import LocalDeletionInputs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometric rates for the initial markers

On a finite stage alphabet 0,...,k use independent proposals with
rates ηq^i, q = 2^(-1/1000). Stage zero never affects the maximum
successful index, so a dummy proposal there is harmless. All rate and
tail estimates are independent of the last available stage.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker

/-- Common ratio of the proposal rates. -/
def q : ℝ := Real.exp (-(Real.log 2 / 1000))

theorem q_pos : 0 < q := Real.exp_pos _

theorem q_lt : q < 1 := Real.exp_lt_one_iff.mpr (by
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  linarith)

/-- Parameters chosen before the finite experiment. -/
structure Parameters where
  β : ℝ
  y : ℝ
  τ : ℝ
  R : ℝ
  beta_pos : 0 < β
  rate_pos : 0 < y
  tau_pos : 0 < τ
  tau_small : τ ≤ 1/144
  R_pos : 0 < R
  R_le : R ≤ 1
  cap : (Real.exp (2 * τ) * R) * Real.exp (y + 1) ≤ β
  sup : Real.exp (4 * τ) * R * Real.exp 2 ≤ 1 / 4

namespace Parameters

/-- Both constraints on the total rate can be met for arbitrary positive
β and y, even if the requested decay βy is very large. -/
theorem exists_params {β y τ : ℝ} (hb : 0 < β) (hy : 0 < y)
    (ht : 0 < τ) (ht' : τ ≤ 1 / 144) :
    ∃ P : Parameters, P.β = β ∧ P.y = y ∧ P.τ = τ := by
  let A := Real.exp (2 * τ) * Real.exp (y + 1)
  let B := Real.exp (4 * τ) * Real.exp 2
  have ha : 0 < A := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hb' : 0 < B := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  let R := min 1 (min (β / A) ((1/4) / B))
  have hR : 0 < R := lt_min zero_lt_one (lt_min (div_pos hb ha) (div_pos (by norm_num) hb'))
  have h1 : R * A ≤ β := (le_div_iff₀ ha).mp ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : R * B ≤ 1 / 4 := (le_div_iff₀ hb').mp ((min_le_right _ _).trans (min_le_right _ _))
  have hc : (Real.exp (2 * τ) * R) * Real.exp (y+1) ≤ β := by
    rw [mul_comm _ R, mul_assoc]; exact h1
  have hs : Real.exp (4 * τ) * R * Real.exp 2 ≤ 1/4 := by
    rw [mul_comm _ R, mul_assoc]; exact h2
  exact ⟨⟨β,y,τ,R,hb,hy,ht,ht',hR,min_le_left _ _,hc,hs⟩,rfl,rfl,rfl⟩

variable (P : Parameters)

def η : ℝ := P.R * (1 - q)

def rate (i : ℕ) : ℝ := P.η * q ^ i

def tail (i : ℕ) : ℝ := P.R * q ^ i

theorem eta_pos : 0 < P.η := mul_pos P.R_pos (sub_pos.mpr q_lt)

theorem rate_pos' (i : ℕ) : 0 < P.rate i := mul_pos P.eta_pos (pow_pos q_pos _)

theorem rate_le_tail (i : ℕ) : P.rate i ≤ P.tail i :=
  mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right P.R_pos.le (sub_le_self _ q_pos.le)) (pow_nonneg q_pos.le _)

theorem tail_le (i : ℕ) : P.tail i ≤ P.R :=
  mul_le_of_le_one_right P.R_pos.le (pow_le_one₀ q_pos.le q_lt.le)

theorem rate_le_one (i : ℕ) : P.rate i ≤ 1 :=
  (P.rate_le_tail i).trans ((P.tail_le i).trans P.R_le)

theorem tail_small (i : ℕ) : Real.exp (4 * P.τ) * P.tail i * Real.exp 2 ≤ 1/4 :=
  le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (P.tail_le i) (Real.exp_pos _).le) (Real.exp_pos _).le) P.sup

/-- Finite geometric sum, by telescoping the tail bound. -/
theorem sum_tail (i n : ℕ) :
    (∑ j ∈ range n, P.rate (i+j)) ≤ P.tail i := by
  have he : ∀ m : ℕ, (∑ j ∈ range m, P.rate (i+j)) + P.tail (i+m) = P.tail i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,add_assoc,← ih]
      congr 1
      rw [Nat.add_succ,tail,tail,pow_succ,rate,η]
      ring
  exact le_trans (le_add_of_nonneg_right (mul_nonneg P.R_pos.le
    (pow_nonneg q_pos.le (i+n)))) (he n).le

variable {L : Type} [Fintype L] [DecidableEq L]

def trial (L : Type) (k : ℕ) : Trial (L × Fin (k+1)) where
  r v := P.rate v.2.val
  valid _ := ⟨(P.rate_pos' _).le, P.rate_le_one _⟩
  τ := P.τ
  nonneg := P.tau_pos.le
  small := P.tau_small

/-- The upper bound includes the base rate and remains valid if no
higher stage is present. -/
theorem higher_bound {k : ℕ} (u : L) (i : Fin (k+1)) :
    (∑ v ∈ higher u i, (P.trial L k).r v) ≤ P.tail i.val := by
  let j := fun v : L × Fin (k+1) => v.2.val - i.val
  have hj (v) (hv : v ∈ higher u i) : i.val + j v = v.2.val :=
    Nat.add_sub_of_le (Fin.le_def.mp (mem_higher.mp hv).2.le)
  have hin : Set.InjOn j (higher u i) := by
    intro v hv w hw h
    apply Prod.ext
    · exact (mem_higher.mp hv).1.trans (mem_higher.mp hw).1.symm
    · exact Fin.ext ((hj v hv).symm.trans ((congrArg (i.val + ·) h).trans (hj w hw)))
  have hsub : (higher u i).image j ⊆ range (k+1) := by
    intro n hn
    obtain ⟨v,_,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) v.2.isLt)
  calc
    _ = ∑ n ∈ (higher u i).image j, P.rate (i.val + n) := by
      rw [sum_image hin]
      exact sum_congr rfl fun v hv => by simp only [trial, hj v hv]
    _ ≤ ∑ n ∈ range (k+1), P.rate (i.val+n) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => (P.rate_pos' _).le)
    _ ≤ _ := P.sum_tail _ _

/-- A uniform lower bound on the proposal rate at or before the
designated marker stage. The scale m is measured in base two. -/
theorem marker_rate {m : ℝ} (hm : 1 ≤ m) {i : ℕ}
    (hi : (i:ℝ) ≤ (994 / 1000) * Real.logb 2 m) :
    P.η * m ^ (-(994 / 1000000) : ℝ) ≤ P.rate i := by
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  rw [Real.logb,← mul_div_assoc] at hi
  have hh := (le_div_iff₀ hl).mp hi
  unfold rate
  apply mul_le_mul_of_nonneg_left _ P.eta_pos.le
  rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hm),q,← Real.exp_nat_mul]
  exact Real.exp_monotone (by linarith)

/-- The off-anchor supply on a row of length u is at least a constant
times m^0.999006 when u ≥ c m. -/
theorem mean_lower {m c : ℝ} (hm : 1 ≤ m) (hc : 0 ≤ c) {i u : ℕ}
    (hi : (i:ℝ) ≤ (994 / 1000) * Real.logb 2 m) (hu : c * m ≤ u) :
    (c * P.η) * m ^ (999006 / 1000000 : ℝ) ≤ u * P.rate i := by
  have hm0 := lt_of_lt_of_le zero_lt_one hm
  have h0 := mul_nonneg P.eta_pos.le (Real.rpow_nonneg hm0.le (-(994/1000000):ℝ))
  have he : m ^ (999006 / 1000000 : ℝ) = m * m ^ (-(994/1000000):ℝ) := by
    rw [show (999006 / 1000000 : ℝ) = 1 + -(994/1000000) by norm_num,
      Real.rpow_add hm0,Real.rpow_one]
  rw [he]
  refine le_trans ?_ (mul_le_mul hu (P.marker_rate hm hi) h0 ((mul_nonneg hc hm0.le).trans hu))
  exact le_of_eq (by ring)

/-- A deliberately coarse bound on the price of naming a proposal. -/
theorem inverse_rate {m : ℝ} (hm : 1 ≤ m) {i : ℕ}
    (hi : (i:ℝ) ≤ (994 / 1000) * Real.logb 2 m) :
    (P.rate i)⁻¹ ≤ m / P.η := by
  have hm0 := lt_of_lt_of_le zero_lt_one hm
  have hpow : m⁻¹ ≤ m ^ (-(994/1000000):ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
  have hlow : P.η / m ≤ P.rate i := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hpow P.eta_pos.le).trans (P.marker_rate hm hi)
  have hn := div_pos P.eta_pos hm0
  exact ((inv_le_inv₀ (P.rate_pos' i) hn).mpr hlow).trans_eq (inv_div _ _)

#print axioms exists_params
#print axioms higher_bound
#print axioms mean_lower
#print axioms inverse_rate

end Parameters
end Marker
end LocalDeletion
end

/-!
# Actual thresholds and the two geometric-rate inputs

For a row use floor(βu)+1 positive markers. For a record at stage i use
ceil(μ/4) supersessions. The simultaneous class threshold is a sum of two
ceilings. All formulas are finite, including when there is no higher
proposal or when the threshold exceeds the number of records.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker

variable {L : Type} [Fintype L] [DecidableEq L] {k : ℕ}

/-- Data for one class of off-anchor disjoint records. The first ceiling
has argument exp(a), the second n exp(-D). -/
structure Block (L : Type) (k : ℕ) where
  I : Type
  [finite : Fintype I]
  row : I → Finset L
  stage : Fin (k+1)
  δ : ℝ
  μ₀ : ℝ
  a : ℝ
  D : ℝ
  y : ℝ
attribute [instance] Block.finite

namespace Parameters

variable (P : Parameters)

def upper (A : Finset L) : Upper L :=
  ⟨A, P.β, ⌊(A.card:ℝ) * P.β⌋₊ + 1, P.R, P.y⟩

theorem upper_valid (A : Finset L) (k : ℕ) :
    (P.upper A).Valid (P.trial L k) := by
  let z := (A.card:ℝ) * P.β
  have hz : 0 ≤ z := mul_nonneg (Nat.cast_nonneg _) P.beta_pos.le
  refine ⟨P.R_pos, fun u _ => (P.higher_bound u ⊥).trans (P.tail_le _),
    Nat.succ_pos _, ?_, ?_, P.rate_pos.le, P.cap⟩
  · change z ≤ ((⌊z⌋₊ + 1 : ℕ) : ℝ)
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one z).le
  · change ((⌊z⌋₊ + 1 : ℕ) : ℝ) ≤ z + 1
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le hz) le_rfl

end Parameters

namespace Block

variable (B : Block L k) (P : Parameters)

def threshold : ℕ := ⌈Real.exp B.a⌉₊ + ⌈(Fintype.card B.I : ℝ) * Real.exp (-B.D)⌉₊

omit [Fintype L] [DecidableEq L] in
theorem threshold_lower : Real.exp B.a ≤ B.threshold := by
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))

omit [Fintype L] [DecidableEq L] in
theorem threshold_upper :
    (B.threshold:ℝ) ≤ ⌈Real.exp B.a⌉₊ + (Fintype.card B.I : ℝ) * Real.exp (-B.D) + 1 := by
  rw [threshold,Nat.cast_add,add_assoc]
  exact add_le_add le_rfl (Nat.ceil_lt_add_one
    (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)).le

omit [Fintype L] [DecidableEq L] in
theorem threshold_ratio :
    (Fintype.card B.I : ℝ) ≤ B.threshold * Real.exp B.D := by
  have h : (Fintype.card B.I : ℝ) * Real.exp (-B.D) ≤ B.threshold :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h

def group : Supply L (Fin (k+1)) where
  I := B.I
  row := B.row
  stage := B.stage
  δ := B.δ
  p := P.rate B.stage.val
  R := P.tail B.stage.val
  K := (P.rate B.stage.val)⁻¹
  μ₀ := B.μ₀
  h j := ⌈((B.row j).card:ℝ) * P.rate B.stage.val / 4⌉₊
  t := B.threshold
  D := B.D
  y := B.y

/-- Data before inserting the geometric rate and the three thresholds. -/
structure Ready : Prop where
  separate : ∀ a b u, u ∈ B.row a → u ∈ B.row b → a = b
  mean_min : ∀ a, B.μ₀ ≤ (B.row a).card * P.rate B.stage.val
  mean_pos : 0 < B.μ₀
  good : B.δ ≤ B.μ₀ / 4
  gap : B.D + B.y + 2 ≤ B.μ₀ / 9

variable {B P}

theorem Ready.valid (h : B.Ready P) : (B.group P).Valid (P.trial L k) := by
  have hp := P.rate_pos' B.stage.val
  have hrow (j : B.I) : 0 < ((B.row j).card:ℝ) * P.rate B.stage.val :=
    h.mean_pos.trans_le (h.mean_min j)
  refine ⟨?_, h.separate, h.mean_min, ?_, fun _ _ _ => rfl, fun _ u _ => P.higher_bound u _,
    P.tail_small _, (inv_pos.mpr hp).le, (inv_mul_cancel₀ hp.ne').symm.le,
    ?_, ?_, fun _ => Nat.le_ceil _, ?_, ?_, B.threshold_ratio, h.gap⟩
  · intro j
    exact card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_left (hrow j) hp.le))
  · intro j
    exact h.good.trans (div_le_div_of_nonneg_right (h.mean_min j) (by norm_num))
  · exact (inv_mul_cancel₀ hp.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (P.rate_le_tail _) (inv_pos.mpr hp).le)
  · exact fun j => Nat.ceil_pos.mpr (div_pos (hrow j) (by norm_num))
  · exact fun j => Nat.ceil_lt_add_one (div_nonneg (hrow j).le (by norm_num))
  · exact Nat.cast_pos.mp ((Real.exp_pos _).trans_le B.threshold_lower)

omit [Fintype L] [DecidableEq L] in
theorem price (B : Block L k) (P : Parameters) {m : ℝ} (hm : 1 ≤ m)
    (hi : (B.stage.val:ℝ) ≤ (994/1000) * Real.logb 2 m) (hy : 0 ≤ B.y) :
    (B.group P).price ≤ (m / P.η) * Real.exp (-(Real.exp B.a * B.y)) := by
  exact mul_le_mul (P.inverse_rate hm hi)
    (Real.exp_monotone (neg_le_neg (mul_le_mul_of_nonneg_right B.threshold_lower hy)))
    (Real.exp_pos _).le (div_nonneg (zero_le_one.trans hm) P.eta_pos.le)

#print axioms Ready.valid
#print axioms price

end Block
end Marker
end LocalDeletion
end
