import StageLawSigns
import StageRawDefs
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import LocalDeletionCalibration

/-!
# From the raw-plan estimates to stage factors

A family of single-stage product laws on admissible histories supplies
an actual finite experiment. Its projected products obey the ordered
stage estimates even after adjoining a sentinel. A price can be paid
by the unrestricted estimate or waived by exact block separation. The
labels used for one particular word need only enforce separation on
the tested set, not on every site of the experiment.
-/

set_option autoImplicit false
open Finset WindowMoment PredictableSigns
open scoped Classical
noncomputable section

namespace StageLaw.Signing

variable {J V I B Q R Y : Type} [LinearOrder J] [LinearOrder V]
  {block : J → V → B} {τ : J → ℝ} {j : J} {n : ℕ}
  {z : R → I} {U : Finset R} {μ : Law (History J V)}

/-- Coefficients in this statement can be set after all earlier stages. -/
structure Laws (S : Signing J V I) (block : J → V → B) (τ : J → ℝ) : Prop where
  raw : ∀ j ∈ S.stages, ∀ u, S.Valid j u →
    StageRaw.ProductLaw (S.allowed j u) (S.decision j u) (block j) (τ j)

variable {S : Signing J V I} {r : S.Ready}
  {a : History J V → V → ℝ} {d : ℝ}

theorem Laws.ready (h : S.Laws block τ) : S.Ready :=
  fun j hj u hu => (h.raw j hj u hu).positive

theorem Laws.experiment (h : S.Laws block τ) : ∃ μ, S.Runs h.ready μ :=
  S.toScheme.realize h.ready

/-- If d is too small to pay for unrestricted distinct sites, the
specified labels must separate the requested reversal blocks. -/
def Covers (q : V → Q) (b : V → B) (τ d : ℝ) : Prop :=
  2 * τ ≤ d ∨ ∀ T : Finset V, Set.InjOn q T → Set.InjOn b T

omit [LinearOrder J] [LinearOrder V] in
theorem covers_of_coarse (q : V → Q) (b : V → B) (τ d : ℝ)
    (hb : ∀ v w, b v = b w → q v = q w) : Covers q b τ d :=
  Or.inr fun _ hq v hv w hw he => hq hv hw (hb v w he)

theorem Laws.priced (h : S.Laws block τ) (hr : S.Runs r μ) (ν : Law Y) (hj : j ∈ S.stages)
    (ha : ∀ u v, -1 ≤ a u v ∧ a u v ≤ 1)
    {q : V → Q} (hd : 0 ≤ d) (hc : Covers q (block j) (τ j) d)
    (hU : U.card ≤ n) (hi : Set.InjOn (fun l => q (S.index j (z l))) U) :
    (ForcedWord.joint μ ν).GivenLE (S.message j)
      (fun w => ∏ l ∈ U, S.factor a j (z l) w) (fun _ => Real.exp (d * n)) := by
  have hD := Real.one_le_exp (mul_nonneg hd (Nat.cast_nonneg n))
  refine S.stage hr ν hj q a hD ?_ z U hU hi
  intro u hu T ht hb
  have H := h.raw j hj u hu
  rcases hc with hs|hs
  · refine (H.unrestricted T (a u) (fun v _ => ha u v)).trans (Real.exp_le_exp.mpr ?_)
    exact (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hd)
  · rw [H.separated T (a u) (hs T hb)]
    exact hD

theorem Laws.distinct (h : S.Laws block τ) (hr : S.Runs r μ) (ν : Law Y) (hj : j ∈ S.stages)
    (ha : ∀ u v, -1 ≤ a u v ∧ a u v ≤ 1)
    (hd : 0 ≤ τ j) (hU : U.card ≤ n) (hi : Set.InjOn (fun l => S.index j (z l)) U) :
    (ForcedWord.joint μ ν).GivenLE (S.message j)
      (fun w => ∏ l ∈ U, S.factor a j (z l) w) (fun _ => Real.exp (2 * τ j * n)) :=
  h.priced hr ν hj ha (q := id) (z := z) (by positivity) (Or.inl le_rfl) hU hi

theorem Laws.separated (h : S.Laws block τ) (hr : S.Runs r μ) (ν : Law Y) (hj : j ∈ S.stages)
    (a : History J V → V → ℝ) (hi : Set.InjOn (fun l => block j (S.index j (z l))) U) :
    (ForcedWord.joint μ ν).GivenLE (S.message j)
      (fun w => ∏ l ∈ U, S.factor a j (z l) w) (fun _ => 1) := by
  refine S.stage hr ν hj (block j) a le_rfl ?_ z U le_rfl hi
  intro u hu T _ hq
  exact le_of_eq ((h.raw j hj u hu).separated T (a u) hq)

#print axioms Laws.experiment
#print axioms Laws.priced
#print axioms Laws.distinct
#print axioms Laws.separated
end StageLaw.Signing

end

/-!
# One position through all of the eligible stages

A first stage and a strictly increasing promotion after each deferral
define the path of a site. Origin and continuation suffice to show that
the last active stage locks, that no other stage locks, and that the
site locks by a given cutoff whenever it starts by then and no
promotion crosses the cutoff. These claims are pointwise in a raw history.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace StageLaw

/-- Stages in use in this particular history, those kept, and the next
stage following a deferral. The next-stage values off deferrals are free. -/
structure Path where
  active : Finset ℕ
  first : ℕ
  keep : ℕ → Bool
  next : ℕ → ℕ
  start : first ∈ active
  source : ∀ k ∈ active, k = first ∨
    ∃ j ∈ active, j < k ∧ keep j = false ∧ next j = k
  later : ∀ j ∈ active, keep j = false → j < next j ∧ next j ∈ active

namespace Path
variable (p : Path)

theorem initial {i : ℕ} (hi : i ∈ p.active) : p.first ≤ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases p.source i hi with h|⟨j,hj,lt,_,_⟩
    · exact h.ge
    · exact (ih j lt hj).trans lt.le

/-- Every later activation requires a deferral now. The first jump
cannot land past that later activation. -/
theorem earlier {i j : ℕ} (hi : i ∈ p.active)
    (hj : j ∈ p.active) (h : i < j) : p.keep i = false ∧ p.next i ≤ j := by
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    rcases p.source j hj with he|⟨k,hk,lt,hn,he⟩
    · exact ((not_le_of_gt h) (he.symm ▸ p.initial hi)).elim
    · rcases lt_trichotomy i k with hl|rfl|hg
      · obtain ⟨hd,hnx⟩ := ih k lt hi hk hl
        exact ⟨hd,hnx.trans lt.le⟩
      · exact ⟨hn,he.le⟩
      · obtain ⟨_,hk'⟩ := ih i h hk hi hg
        exact ((not_le_of_gt h) (he ▸ hk')).elim

def last : ℕ := p.active.max' ⟨p.first,p.start⟩

theorem mem : p.last ∈ p.active := max'_mem _ _

theorem last_ge {j : ℕ} (hj : j ∈ p.active) : j ≤ p.last :=
  le_max' _ j hj

theorem locks : p.keep p.last = true := by
  cases h : p.keep p.last with
  | true => rfl
  | false =>
    obtain ⟨hn,ha⟩ := p.later p.last p.mem h
    exact ((not_le_of_gt hn) (p.last_ge ha)).elim

theorem unique {i : ℕ} (hi : i ∈ p.active) (hk : p.keep i = true) : i = p.last := by
  rcases (p.last_ge hi).eq_or_lt with e|lt
  · exact e
  · exact Bool.noConfusion (hk.symm.trans (p.earlier hi p.mem lt).1)

def Crosses (t : ℕ) : Prop :=
  ∃ i ∈ p.active, i ≤ t ∧ p.keep i = false ∧ t < p.next i

theorem stays {t : ℕ} (hs : p.first ≤ t) (hn : ¬p.Crosses t) : p.last ≤ t := by
  let A := p.active.filter fun i => i ≤ t
  have hne : A.Nonempty := ⟨p.first, mem_filter.mpr ⟨p.start,hs⟩⟩
  let i := A.max' hne
  obtain ⟨hi,hit⟩ := mem_filter.mp (show i ∈ A from max'_mem A hne)
  cases h : p.keep i with
  | true => exact (p.unique hi h).symm.trans_le hit
  | false =>
    obtain ⟨hl,ha⟩ := p.later i hi h
    have hlt : t < p.next i := lt_of_not_ge fun he =>
      (not_le_of_gt hl) (le_max' A _ (mem_filter.mpr ⟨ha,he⟩))
    exact (hn ⟨i,hi,hit,h,hlt⟩).elim

theorem crosses_iff (t : ℕ) : p.Crosses t ↔ p.first ≤ t ∧ t < p.last := by
  constructor
  · rintro ⟨i,hi,hit,hk,ht⟩
    exact ⟨(p.initial hi).trans hit, ht.trans_le (p.last_ge (p.later i hi hk).2)⟩
  · rintro ⟨hs,ht⟩
    exact Classical.byContradiction fun hn => (not_le_of_gt ht) (p.stays hs hn)

#print axioms earlier
#print axioms unique
#print axioms crosses_iff
end Path
end StageLaw

end

/-!
# Numerical room for a fixed-array failure bound

At and after the balance cutoff the stage count n=2^j already forces
a superlinear exponent in the scale m. At any strictly earlier stage
a promotion past that cutoff must use a row of scale s with
0.69 log₂ s > 0.90 log₂ m. We reserve part of the resulting exponential
saving to sum over all s, with a telescoping weight. The final bound
absorbs the number of opportunities and the entire prescribed array.
-/

set_option autoImplicit false
open Finset Filter Real
open LocalDeletion.Marker.Data (balance target)
open LocalDeletion.Marker.Scale (dominate damp step)
open scoped Classical
noncomputable section

namespace StageLaw

/-- Stage to which a deferring site is promoted at scale s. -/
def promote (j s : ℕ) : ℕ := max (j + 1) ⌊(69/100:ℝ) * logb 2 s⌋₊

/-- Uniform envelope per position and source stage. -/
def envelope (m : ℕ) := exp (-2 * (m:ℝ) ^ (106/100:ℝ))

/-- The stage and scale probabilities have different natural bases. -/
def latePrice (a : ℝ) (j : ℕ) := exp (-a * ((2:ℝ) ^ j) ^ (12/10:ℝ))
def scalePrice (s : ℕ) := (2:ℝ) ^ (-((s:ℝ) ^ (89/100:ℝ)))

theorem bal_target {m : ℕ} (hm : 1 ≤ (m:ℝ)) : balance m ≤ target m := by
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_right (by norm_num) (logb_nonneg (by norm_num) hm)

theorem bal_le {m : ℕ} (hm : 1 ≤ (m:ℝ)) : balance m ≤ m := by
  have hl : logb 2 (m:ℝ) ≤ m := by
    rw [logb_le_iff_le_rpow (by norm_num) (by linarith), rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self : m<2^m).le
  have hn := logb_nonneg (by norm_num : (1:ℝ)<2) hm
  apply (Nat.cast_le (α := ℝ)).mp
  exact (Nat.floor_le (mul_nonneg (by norm_num) hn)).trans (by linarith)

theorem late_size {m j : ℕ} (hm : 1 ≤ (m:ℝ)) (hj : balance m ≤ j) :
    (1/2:ℝ) * (m:ℝ) ^ (90/100:ℝ) ≤ (2:ℝ)^j := by
  have hp : (0:ℝ) < m := by linarith
  have hh : (90/100:ℝ) * logb 2 m ≤ (j:ℝ) + 1 := by
    have hcast : (balance m : ℝ) ≤ j := Nat.cast_le.mpr hj
    have h0 : (90/100:ℝ) * logb 2 m < (balance m : ℝ) + 1 := Nat.lt_floor_add_one _
    exact h0.le.trans (by linarith)
  have h : (m:ℝ) ^ (90/100:ℝ) ≤ (2:ℝ) ^ ((j:ℝ) + 1) := by
    rw [← logb_le_iff_le_rpow (by norm_num) (by positivity),
      logb_rpow_eq_mul_logb_of_pos hp]
    exact hh
  rw [rpow_add (by norm_num), rpow_natCast, rpow_one] at h
  linarith

theorem early_size {m j s : ℕ} (hm : 1 ≤ (m:ℝ))
    (hj : j < balance m) (hp : balance m < promote j s) :
    (m:ℝ) ^ ((90/100:ℝ) / (69/100)) ≤ s := by
  have hc : balance m < ⌊(69/100:ℝ) * logb 2 s⌋₊ :=
    (lt_max_iff.mp hp).resolve_left (Nat.not_lt.mpr hj)
  have he : (90/100:ℝ) * logb 2 m < (69/100:ℝ) * logb 2 s :=
    lt_of_not_ge fun h => (not_le_of_gt hc) (Nat.floor_mono h)
  have hs : (0:ℝ) < s := by
    have hsn : s ≠ 0 := by
      intro e
      rw [e, Nat.cast_zero, logb_zero, mul_zero] at he
      exact (not_lt_of_ge (mul_nonneg (by norm_num) (logb_nonneg (by norm_num) hm))) he
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsn)
  have hm' : (0:ℝ) < m := by linarith
  rw [← logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) hs,
    logb_rpow_eq_mul_logb_of_pos hm']
  linarith

theorem jump_cost :
    ∀ᶠ s : ℕ in atTop, exp (-(log 2/2) * (s:ℝ) ^ (89/100:ℝ)) ≤ step s := by
  have hc : 0 < log 2 / 2 := half_pos (log_pos (by norm_num))
  have hd := dominate (by norm_num : (88/100:ℝ) < 89/100) 1 hc
  have he := damp (by norm_num : (0:ℝ)<88/100) (by norm_num : (0:ℝ)≤1) zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hd,
    tendsto_natCast_atTop_atTop.eventually he,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))] with s hs ht hu
  simp only [one_mul] at hs ht
  refine le_trans ?_ ht
  refine (exp_le_exp.mpr ?_).trans (le_mul_of_one_le_left (exp_pos _).le hu)
  linarith

theorem jump_envelope :
    ∀ᶠ m : ℕ in atTop, ∀ j s, j < balance m → balance m < promote j s →
      scalePrice s ≤ envelope m * step s := by
  have hc : 0 < log 2 / 2 := half_pos (log_pos (by norm_num))
  have hd := dominate (by norm_num :
    (106/100:ℝ) < (90/100)/(69/100)*(89/100)) 2 hc
  obtain ⟨M,hM⟩ := eventually_atTop.mp jump_cost
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hd, eventually_ge_atTop M,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))] with m h hm hm1
  intro j s hj hp
  have hs := early_size hm1 hj hp
  have hms : m ≤ s := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine le_trans ?_ hs
    exact (rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le hm1 (by norm_num))
  have ht := mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) hs (by norm_num : (0:ℝ) ≤ 89/100)) hc.le
  rw [← rpow_mul (Nat.cast_nonneg m)] at ht
  have he : exp (-(log 2/2) * (s:ℝ) ^ (89/100:ℝ)) ≤ envelope m :=
    exp_le_exp.mpr (by linarith)
  rw [scalePrice,rpow_def_of_pos (by norm_num),
    show log 2 * -((s:ℝ) ^ (89/100:ℝ)) =
      -(log 2/2) * (s:ℝ) ^ (89/100:ℝ) + -(log 2/2) * (s:ℝ) ^ (89/100:ℝ) by ring,
    exp_add]
  exact mul_le_mul he (hM s (hm.trans hms)) (exp_pos _).le (exp_pos _).le

theorem late_envelope {a : ℝ} (ha : 0 < a) (K : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ j ≥ balance m, K ≤ j ∧ latePrice a j ≤ envelope m := by
  have hb : 0 < a * (1/2:ℝ) ^ (12/10:ℝ) := by positivity
  have hd := dominate (by norm_num : (106/100:ℝ) < 90/100*(12/10)) 2 hb
  have hk := LocalDeletion.Marker.Scale.dominate_const
    (by norm_num : (0:ℝ)<90/100) ((2:ℝ)^K) (by norm_num : (0:ℝ)<1/2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hd,
    tendsto_natCast_atTop_atTop.eventually hk,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))] with m h hK hm
  intro j hj
  have hs := late_size hm hj
  refine ⟨?_,?_⟩
  · by_contra! hn
    exact not_lt_of_ge (hK.trans hs) (pow_lt_pow_right₀ (by norm_num) hn)
  · have ht := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) hs (by norm_num : (0:ℝ) ≤ 12/10)) ha.le
    rw [mul_rpow (by norm_num) (by positivity), ← rpow_mul (Nat.cast_nonneg m), ← mul_assoc] at ht
    unfold latePrice envelope
    rw [exp_le_exp]
    linarith

/-- Polynomially many opportunities per site, then all positions
in an array of at most 2^(Cm) sites. -/
theorem room (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (n : ℕ), n ≤ 2^(C*m) → (n:ℝ) * ((↑(balance m) + 2) * envelope m) ≤
      exp (-(1:ℝ) * (m:ℝ) ^ (105/100:ℝ)) := by
  have hd := dominate (by norm_num : (1:ℝ)<106/100)
    (log 2 * (C + (2:ℝ))) zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hd,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))] with m h hm
  intro n hn
  have hm' : 1 ≤ m := by exact_mod_cast hm
  have hbal : balance m + 2 ≤ 2^(2*m) := by
    have := bal_le hm
    calc
      _ ≤ m+2 := by omega
      _ ≤ 2^(m+1) := Nat.lt_two_pow_self
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : (n:ℝ) * (↑(balance m)+2) ≤ (2:ℝ)^((C+2)*m) := by
    rw [Nat.add_mul,pow_add]
    exact_mod_cast Nat.mul_le_mul hn hbal
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans ?_
  rw [← rpow_natCast, rpow_def_of_pos (by norm_num), ← exp_add,
    exp_le_exp, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  rw [rpow_one,one_mul] at h
  have hm2 := rpow_le_rpow_of_exponent_le hm (by norm_num : (105/100:ℝ) ≤ 106/100)
  linarith

#print axioms jump_envelope
#print axioms late_envelope
#print axioms room
end StageLaw

end

/-!
# Error bound for the two balance conditions on a deterministic array

Each position and source stage is tested using the raw configuration
at that stage and its incoming message alone. The error event is the
union of deferrals at the late stage and promotions crossing the balance
cutoff. At earlier source stages the price sums over the actual scale
of the responsible row. The finite law need not give independent events.
-/

set_option autoImplicit false
open Finset Filter WindowMoment PredictableSigns
open LocalDeletion.Marker.Data (balance target)
open LocalDeletion.Marker.Scale (sum_budget step_nonneg)
open scoped Classical
noncomputable section

namespace StageLaw

variable {V : Type}

/-- All three estimates use a cutoff independent of the size of the
array and the environment determining the raw sampling rules. -/
structure Cut (a : ℝ) (C K m : ℕ) : Prop where
  order : balance m ≤ target m
  late : ∀ j ≥ balance m, K ≤ j ∧ latePrice a j ≤ envelope m
  early : ∀ j s, j < balance m → balance m < promote j s →
    scalePrice s ≤ envelope m * LocalDeletion.Marker.Scale.step s
  array : ∀ n : ℕ, n ≤ 2^(C*m) →
    (n:ℝ) * ((↑(balance m) + 2) * envelope m) ≤
      Real.exp (-(1:ℝ) * (m:ℝ) ^ (105/100:ℝ))

theorem cutoff {a : ℝ} (ha : 0 < a) (C K : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, Cut a C K m := by
  apply eventually_atTop.mp
  filter_upwards [late_envelope ha K, jump_envelope, room C,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with m h₁ h₂ h₃ hm
  exact ⟨bal_target hm,h₁,h₂,h₃⟩

theorem union_price {Ω I : Type} (μ : Law Ω) (A : Finset I)
    {Q : Ω → Prop} {B : I → Ω → Prop} {u : ℝ}
    (h : ∀ w ∈ μ.support, Q w → ∃ i ∈ A, B i w)
    (b : ∀ i ∈ A, μ.prob (B i) ≤ u) :
    μ.prob Q ≤ (A.card : ℝ) * u := by
  calc
    _ ≤ μ.expect (fun w => ∑ i ∈ A, ind (B i) w) := by
      apply Law.mono
      intro w hw
      by_cases e : Q w
      · obtain ⟨i,hi,hb⟩ := h w hw e
        exact le_trans (le_of_eq (show ind Q w = ind (B i) w by simp [ind,e,hb]))
          (single_le_sum (fun k _ => ind_nonneg (B k) w) hi)
      · simpa only [ind,if_neg e] using
          (sum_nonneg (s := A) (fun i _ => ind_nonneg (B i) w))
    _ = ∑ i ∈ A, μ.prob (B i) := μ.sum_expect A fun i => ind (B i)
    _ ≤ ∑ _i ∈ A, u := sum_le_sum b
    _ = _ := by rw [sum_const,nsmul_eq_mul]

def watch (m : ℕ) := insert (target m) (range (balance m+1))

theorem watch_count (m : ℕ) : (watch m).card ≤ balance m + 2 :=
  (card_insert_le _ _).trans (by rw [card_range])

/-- One row scale for an actual deferral, arbitrary otherwise. -/
structure Program (V : Type) extends Signing ℕ V ℕ where
  charge : ℕ → History ℕ V → Config V → ℕ → ℕ
  first : ℕ → ℕ

namespace Program
variable (P : Program V)

def defer (n j : ℕ) (u : History ℕ V) (x : Config V) : Prop :=
  P.active j u n ∧ P.decision j u (P.index j n) x = false

def trouble (m n j : ℕ) (u : History ℕ V) (x : Config V) : Prop :=
  P.defer n j u x ∧
    (j = target m ∨ (j ≤ balance m ∧ balance m < promote j (P.charge j u x n)))

def miss (m n j : ℕ) (w : History ℕ V) : Prop :=
  j ∈ P.stages ∧ P.trouble m n j (before P.base j w) (w j)

def Clear (m : ℕ) (S : Finset ℕ) (w : History ℕ V) : Prop :=
  ∀ n ∈ S, ∀ j ∈ watch m, ¬P.miss m n j w

/-- Both probabilities are local counts in the conditional set of
admissible raw assignments. The scale estimate counts the event
at a prescribed integer scale. -/
structure Bounds (a : ℝ) (K : ℕ) : Prop where
  late : ∀ n j, j ∈ P.stages → K ≤ j → ∀ u, P.Valid j u →
    (((P.allowed j u).filter (P.defer n j u)).card : ℝ) ≤
      latePrice a j * (P.allowed j u).card
  early : ∀ n j, j ∈ P.stages → ∀ u, P.Valid j u → ∀ s : ℕ,
    (((P.allowed j u).filter fun x => P.defer n j u x ∧ P.charge j u x n = s).card : ℝ) ≤
      scalePrice s * (P.allowed j u).card

variable {a : ℝ} {K C m : ℕ}

/-- Sum the jump estimate over the different possible charges. The sum
is taken over the configurations themselves, regrouped by the scale. -/
theorem costs (b : P.Bounds a K) (c : Cut a C K m) (n j : ℕ) (hj : j ∈ P.stages)
    (u : History ℕ V) (hu : P.Valid j u) :
    (((P.allowed j u).filter (P.trouble m n j u)).card : ℝ) ≤
      envelope m * (P.allowed j u).card := by
  let A := P.allowed j u
  let T := A.filter (P.trouble m n j u)
  rcases lt_or_ge j (balance m) with he|hl
  · let f := fun x => P.charge j u x n
    have h0 : 0 ≤ envelope m := (Real.exp_pos _).le
    have hb : 0 ≤ envelope m * A.card := mul_nonneg h0 (Nat.cast_nonneg _)
    have hs : (∑ _ ∈ T, (1:ℝ)) ≤ envelope m * A.card := by
      apply sum_budget T f _ hb
      intro s
      rw [sum_const,nsmul_eq_mul,mul_one]
      by_cases hcost : balance m < promote j s
      · have sub : T.filter (fun x => f x = s) ⊆
            A.filter (fun x => P.defer n j u x ∧ P.charge j u x n = s) := by
          intro x hx
          obtain ⟨hT,hf⟩ := mem_filter.mp hx
          obtain ⟨hA,hd,_⟩ := mem_filter.mp hT
          exact mem_filter.mpr ⟨hA,hd,hf⟩
        refine (Nat.cast_le.mpr (card_le_card sub)).trans ((b.early n j hj u hu s).trans ?_)
        have ht := mul_le_mul_of_nonneg_right (c.early j s he hcost) (Nat.cast_nonneg (α := ℝ) A.card)
        exact ht.trans_eq (mul_right_comm _ _ _)
      · have hz : T.filter (fun x => f x = s) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hT,hf⟩ := mem_filter.mp hx
          obtain ⟨_,_,hxs⟩ := mem_filter.mp hT
          have hv : balance m < promote j (f x) :=
            (hxs.resolve_left (he.trans_le c.order).ne).2
          exact hcost (hf ▸ hv)
        rw [hz, card_empty, Nat.cast_zero]
        exact mul_nonneg hb (step_nonneg (Nat.cast_nonneg _))
    rw [sum_const,nsmul_eq_mul,mul_one] at hs
    exact hs
  · have sub : T ⊆ A.filter (P.defer n j u) := by
      intro x hx
      obtain ⟨h,h'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h,h'.1⟩
    obtain ⟨hk,hlate⟩ := c.late j hl
    exact (Nat.cast_le.mpr (card_le_card sub)).trans ((b.late n j hj hk u hu).trans
      (mul_le_mul_of_nonneg_right hlate (Nat.cast_nonneg _)))

variable {μ : Law (History ℕ V)} {r : P.Ready}

theorem single (h : P.Runs r μ) (b : P.Bounds a K) (c : Cut a C K m) (n j : ℕ) :
    μ.prob (P.miss m n j) ≤ envelope m := by
  change μ.prob (fun w => P.miss m n j w) ≤ envelope m
  by_cases hj : j ∈ P.stages
  · simpa only [miss, hj, true_and] using
      P.toSigning.toScheme.probability h hj (P.trouble m n j) (P.costs b c n j hj)
  · rw [Law.prob, show ind (P.miss m n j) = fun _ => 0 from
      funext fun w => if_neg (fun h => hj h.1), Law.const]
    exact (Real.exp_pos _).le

theorem array (h : P.Runs r μ) (b : P.Bounds a K) (c : Cut a C K m)
    (S : Finset ℕ) (hs : S.card ≤ 2^(C*m)) :
    μ.prob (fun w => ¬P.Clear m S w) ≤
      Real.exp (-(1:ℝ) * (m:ℝ) ^ (105/100:ℝ)) := by
  refine le_trans ?_ (c.array S.card hs)
  let B := fun n w => ∃ j ∈ watch m, P.miss m n j w
  apply union_price μ S (B := B)
  · intro w _ hbad
    unfold Clear at hbad
    push_neg at hbad
    exact hbad
  · intro n _
    have hv : ((watch m).card:ℝ) ≤ ↑(balance m) + 2 := by exact_mod_cast watch_count m
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le)
    exact union_price μ (watch m) (B := P.miss m n)
      (fun _ _ hb => hb) (fun j _ => P.single h b c n j)

#print axioms costs
#print axioms array
end Program
end StageLaw

end

/-!
# The unique locking stage and the two deterministic consequences

A raw history fixes a path at each position. The last visit has the only
nonzero sign on that path. An array with no charged failures has no
deferral at the designated late stage and no crossing of the balance
cutoff. Every earlier marker in the array therefore locks in time.
-/

set_option autoImplicit false
open Finset WindowMoment PredictableSigns
open LocalDeletion.Marker.Data (balance target)
open scoped Classical
noncomputable section

namespace StageLaw.Program

variable {V : Type} (P : Program V)

def visits (w : History ℕ V) (n : ℕ) : Finset ℕ :=
  P.stages.filter fun j => P.active j (before P.base j w) n

def keepAt (w : History ℕ V) (n j : ℕ) :=
  P.decision j (before P.base j w) (P.index j n) (w j)

def nextAt (w : History ℕ V) (n j : ℕ) :=
  promote j (P.charge j (before P.base j w) (w j) n)

/-- An activation starts at its marker or follows a previous deferral.
Each deferral has a later active stage in the experiment. -/
structure Route (w : History ℕ V) (n : ℕ) : Prop where
  start : P.first n ∈ P.visits w n
  source : ∀ k ∈ P.visits w n, k = P.first n ∨
    ∃ j ∈ P.visits w n, j < k ∧ P.keepAt w n j = false ∧ P.nextAt w n j = k
  later : ∀ j ∈ P.visits w n, P.keepAt w n j = false →
    P.nextAt w n j ∈ P.visits w n

def path {w : History ℕ V} {n : ℕ} (h : P.Route w n) : Path where
  active := P.visits w n
  first := P.first n
  keep := P.keepAt w n
  next := P.nextAt w n
  start := h.start
  source := h.source
  later j hj hk :=
    ⟨(Nat.lt_succ_self j).trans_le (le_max_left _ _), h.later j hj hk⟩

/-- The sign function is total even off the support. -/
def finish (w : History ℕ V) (n : ℕ) := (P.visits w n).sup id

def signs (w : History ℕ V) (n : ℕ) : Bool :=
  w (P.finish w n) (P.index (P.finish w n) n)

variable {w : History ℕ V} {n j m : ℕ}

theorem finish_eq (h : P.Route w n) : P.finish w n = (P.path h).last := by
  apply le_antisymm
  · exact Finset.sup_le (f := id) (fun i hi => (P.path h).last_ge hi)
  · exact Finset.le_sup (f := id) (P.path h).mem

theorem finish_mem (h : P.Route w n) : P.finish w n ∈ P.visits w n := by
  rw [P.finish_eq h]
  exact (P.path h).mem

theorem finish_stage (h : P.Route w n) : P.finish w n ∈ P.stages :=
  (mem_filter.mp (P.finish_mem h)).1

theorem finish_lock (h : P.Route w n) :
    P.locked (P.finish w n) (before P.base (P.finish w n) w) (w (P.finish w n)) n := by
  refine ⟨(mem_filter.mp (P.finish_mem h)).2,?_⟩
  rw [P.finish_eq h]
  exact (P.path h).locks

theorem locked_iff (h : P.Route w n) (hj : j ∈ P.stages) :
    P.locked j (before P.base j w) (w j) n ↔ j = P.finish w n := by
  constructor
  · rintro ⟨ha,hk⟩
    rw [P.finish_eq h]
    exact (P.path h).unique (mem_filter.mpr ⟨hj,ha⟩) hk
  · rintro rfl
    exact P.finish_lock h

theorem read_eq (h : P.Route w n) (hj : j ∈ P.stages) :
    P.read j n w = if j = P.finish w n then some (P.signs w n) else none := by
  unfold Signing.read
  by_cases he : j = P.finish w n <;> simp [P.locked_iff h hj,he,signs,P.finish_lock h]

theorem early (h : P.Route w n) {A : Finset ℕ} (he : P.Clear m A w) (hn : n ∈ A)
    (hstart : P.first n ≤ balance m) : P.finish w n ≤ balance m := by
  rw [P.finish_eq h]
  apply (P.path h).stays hstart
  rintro ⟨i,hi,hcut,hk,hnext⟩
  obtain ⟨hs,ha⟩ := mem_filter.mp (show i ∈ P.visits w n from hi)
  have hw : i ∈ watch m := mem_insert_of_mem (mem_range.mpr (Nat.lt_succ.mpr hcut))
  exact he n hn i hw ⟨hs,⟨ha,hk⟩,Or.inr ⟨hcut,hnext⟩⟩

theorem late (h : P.Route w n) {A : Finset ℕ} (he : P.Clear m A w) (hn : n ∈ A)
    (ha : target m ∈ P.visits w n) : P.finish w n = target m := by
  obtain ⟨hs,hv⟩ := mem_filter.mp ha
  apply Eq.symm
  apply (P.locked_iff h hs).mp
  refine ⟨hv,?_⟩
  cases hk : P.decision (target m) (before P.base (target m) w)
      (P.index (target m) n) (w (target m)) with
  | true => rfl
  | false => exact (he n hn (target m) (mem_insert_self _ _)
      ⟨hs,⟨hv,hk⟩,Or.inl rfl⟩).elim

#print axioms read_eq
#print axioms early
#print axioms late
end StageLaw.Program

end
