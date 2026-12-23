import ForcedWordStage
import MonitorListsStage
import StageRawRates
import LocalDeletionCalibration
import StageLawRoute

/-!
# From multiplicative monitor caps to the two bit budgets

The unit factor for a deferral corresponds to zero bit gain. A
missing position is charged one bit over the entire sequence, because
it can lock at most once. The light case pools unrestricted rows,
charging m^0.94 once per row and maintaining the exact stage weight
for the cardinality term. These statements are deterministic.
-/

set_option autoImplicit false
open Finset Real
open ForcedWord (gain)
open MonitorLists (factor)
open StageRaw (gamma)
open LocalDeletion.Marker.Scale (sum_budget step step_nonneg)
open scoped Classical
noncomputable section

namespace StageLaw.Balance

variable {I J L : Type} {S : Finset I} {T : Finset J} {B : ℝ}
  {b : Bool} {m : ℕ}

theorem gain_eq (b : Bool) (z : Option Bool) :
    (2:ℝ) ^ gain b z = factor (1/2) b z := by
  cases z with
  | none => simp [gain,factor]
  | some c =>
    rw [gain,factor]
    split <;> rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)] <;> norm_num

theorem gain_le (b : Bool) (z : Option Bool) : gain b z ≤ 1 := by
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp
  rw [gain_eq,rpow_one]
  exact (MonitorLists.factor_bounds (by norm_num) b z).2.le

theorem row (z : I → Option Bool)
    (h : (∏ i ∈ S, factor (1/2) b (z i)) ≤ (2:ℝ)^B) :
    (∑ i ∈ S, gain b (z i)) ≤ B := by
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp
  simpa only [rpow_sum_of_pos (by norm_num : (0:ℝ)<2),gain_eq] using h

theorem rows (z : J → I → Option Bool)
    (h : (∏ j ∈ T, ∏ i ∈ S, factor (1/2) b (z j i)) ≤ (2:ℝ)^B) :
    (∑ j ∈ T, ∑ i ∈ S, gain b (z j i)) ≤ B := by
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp
  simpa only [rpow_sum_of_pos (by norm_num : (0:ℝ)<2),gain_eq] using h

/-- The same omitted positions are ignored at every stage. Their
true total gain is charged once over the complete stage set. -/
theorem ordinary [DecidableEq I] (z : J → I → Option Bool) (O : Finset I)
    (hcap : (∏ j ∈ T, ∏ i ∈ S \ O, factor (1/2) b (z j i)) ≤ (2:ℝ)^B)
    (honce : ∀ i ∈ S, (∑ j ∈ T, gain b (z j i)) ≤ 1) :
    (∑ j ∈ T, ∑ i ∈ S, gain b (z j i)) ≤ B + O.card := by
  have ho := rows z hcap
  rw [sum_comm] at ho ⊢
  have hu := sum_sdiff (s₁ := S ∩ O) (s₂ := S) inter_subset_left
    (f := fun i => ∑ j ∈ T, gain b (z j i))
  have he : S \ (S ∩ O) = S \ O := by ext i; simp
  rw [he] at hu
  rw [← hu]
  apply add_le_add ho
  calc
    _ ≤ ∑ _i ∈ S ∩ O, (1:ℝ) :=
      sum_le_sum (fun i hi => honce i (mem_inter.mp hi).1)
    _ ≤ (O.card:ℝ) := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr (card_le_card inter_subset_right)

/-- Keep the factor two in the summable gamma estimate explicit. -/
theorem weights (T : Finset ℕ) : (∑ j ∈ T, gamma j) ≤ 2/10^8 := by
  have h (j : ℕ) : gamma j ≤ 2/10^8 * step j := by
    unfold gamma step
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  apply sum_budget T id _ (by norm_num : (0:ℝ) ≤ 2/10^8)
  intro j
  rw [sum_filter]
  simp only [id_eq,sum_ite_eq']
  split
  · exact h j
  · exact mul_nonneg (by norm_num) (step_nonneg (Nat.cast_nonneg _))

theorem light_row [DecidableEq L] (z : I → Option Bool) {R : Finset L} {f : I → L}
    (hf : Set.MapsTo f S R) (j : ℕ)
    (hcap : ∀ u ∈ R, (∏ i ∈ S with f i = u, factor (1/2) b (z i)) ≤
      (2:ℝ) ^ ((m:ℝ)^(0.94:ℝ) + gamma j * (S.filter (fun i => f i = u)).card)) :
    (∑ i ∈ S, gain b (z i)) ≤ R.card * (m:ℝ)^(0.94:ℝ) + gamma j * S.card := by
  have hc : (∑ u ∈ R, ((S.filter fun i => f i = u).card : ℝ)) = S.card := by
    simpa using sum_fiberwise_of_maps_to hf (fun _ => (1:ℝ))
  rw [← sum_fiberwise_of_maps_to hf]
  refine (sum_le_sum (s := R) (fun u hu => row z (hcap u hu))).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,hc]

theorem light [DecidableEq L] (z : ℕ → I → Option Bool) {T : Finset ℕ} {R : Finset L} {f : I → L}
    (hf : Set.MapsTo f S R)
    (hcap : ∀ j ∈ T, ∀ u ∈ R,
      (∏ i ∈ S with f i = u, factor (1/2) b (z j i)) ≤
      (2:ℝ) ^ ((m:ℝ)^(0.94:ℝ) + gamma j * (S.filter (fun i => f i = u)).card)) :
    (∑ j ∈ T, ∑ i ∈ S, gain b (z j i)) ≤
      T.card * (R.card * (m:ℝ)^(0.94:ℝ)) + (2/10^8) * S.card := by
  refine (sum_le_sum (s := T) (fun j hj => light_row (z j) hf j (hcap j hj))).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (weights T) (Nat.cast_nonneg _))

#print axioms ordinary
#print axioms weights
#print axioms light
end StageLaw.Balance

end

/-!
# Room in the two balance budgets

The word length is at least l*m and the number of light sites in
its chosen segment is at least k/4. The stage count up to the balance
index grows at most as m^0.01 with a fixed constant. All extra costs
can thus be absorbed into m^0.99 with another fixed constant. The
ordinary input B is the initial exponent of the class before adding
the recurrence costs or the bit price D of the current record.
-/

set_option autoImplicit false
open Finset Filter Real
open LocalDeletion.Marker.Data (balance)
open LocalDeletion.Marker.Scale (dominate)
open scoped Classical
noncomputable section

namespace StageLaw.Balance

variable {l C : ℝ} {m k : ℕ}

private def L := (100:ℝ) / log 2 + 1

private theorem L_pos : 0 < L := by
  have h := log_pos (by norm_num : (1:ℝ) < 2)
  unfold L
  positivity

private theorem stages (hm : 1 ≤ (m:ℝ)) :
    (balance m:ℝ) + 1 ≤ L * (m:ℝ)^(0.01:ℝ) := by
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  have hp : 0 < (m:ℝ) := by linarith
  have hz := logb_nonneg (by norm_num : (1:ℝ)<2) hm
  have hb : (balance m:ℝ) ≤ logb 2 m :=
    (Nat.floor_le (mul_nonneg (by norm_num) hz)).trans (by linarith)
  have hl := log_le_sub_one_of_pos (rpow_pos_of_pos hp (0.01:ℝ))
  rw [log_rpow hp] at hl
  have hs := one_le_rpow hm (by norm_num : (0:ℝ) ≤ 0.01)
  refine (add_le_add hb hs).trans ?_
  unfold L
  rw [add_mul, one_mul, logb,div_mul_eq_mul_div]
  exact add_le_add ((div_le_div_iff_of_pos_right ht).mpr (by linarith)) le_rfl

/-- Two numerical inequalities at one scale, uniform in the word,
its omission set, the actual stage count and the light-row split. -/
structure Margin (l C : ℝ) (m : ℕ) : Prop where
  word : ∀ k : ℕ, l * m ≤ k → ∀ B D O : ℝ, B ≤ (k:ℝ)/20 →
    D ≤ C * (m:ℝ)^(0.90:ℝ) → O ≤ 2 * (m:ℝ)^(0.25:ℝ) →
    B + (4 + 8 * (balance m:ℝ)) * (m:ℝ)^(0.975:ℝ) + D + O ≤ (k:ℝ)/10
  rows : ∀ h j u : ℕ, l * m ≤ 4 * (h:ℝ) → j ≤ balance m + 1 →
    (u:ℝ) ≤ (m:ℝ)^(0.04:ℝ) →
    j * (u * (m:ℝ)^(0.94:ℝ)) + 2/10^8 * h ≤ (h:ℝ)/10

theorem margin (hl : 0 < l) (hc : 0 ≤ C) :
    ∃ M : ℕ, ∀ m ≥ M, Margin l C m := by
  have he := dominate (by norm_num : (0.99:ℝ)<1) (8*L+C+2)
    (div_pos hl (by norm_num : (0:ℝ)<100))
  apply eventually_atTop.mp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))] with m h hm
  rw [rpow_one] at h
  have hs := stages hm
  have hp := L_pos
  have hu : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  constructor
  · intro k hk B D O hB hD hO
    have hb : (4 + 8 * (balance m:ℝ)) * (m:ℝ)^(0.975:ℝ) ≤
        8 * L * (m:ℝ)^(0.99:ℝ) := by
      calc
        _ ≤ (8 * L * (m:ℝ)^(0.01:ℝ)) * (m:ℝ)^(0.975:ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := by
          rw [mul_assoc (8*L),← rpow_add (by linarith : (0:ℝ)<m)]
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hm (by norm_num))
            (by positivity)
    have hd := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hm (by norm_num : (0.90:ℝ) ≤ 0.99)) hc
    have ho := rpow_le_rpow_of_exponent_le hm (by norm_num : (0.25:ℝ) ≤ 0.99)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · intro n j u hn hj h₁
    have hj' : (j:ℝ) ≤ (balance m:ℝ)+1 := by exact_mod_cast hj
    have hh := mul_le_mul (hj'.trans hs)
      (mul_le_mul_of_nonneg_right h₁ (by positivity : (0:ℝ)≤(m:ℝ)^(0.94:ℝ)))
      (by positivity) (by positivity)
    rw [mul_assoc L,← rpow_add (by linarith : (0:ℝ)<m),
      ← rpow_add (by linarith : (0:ℝ)<m)] at hh
    norm_num at hh
    have hh' := mul_le_mul_of_nonneg_right
      (by linarith : L ≤ 8*L+C+2) (by positivity : (0:ℝ)≤(m:ℝ)^(0.99:ℝ))
    norm_num at h hh'
    linarith [Nat.cast_nonneg (α := ℝ) n]

#print axioms margin
end StageLaw.Balance

end

/-!
# From deterministic balance rows to the array theorem

On a tested set of positions the two balance products are expressed as
sums of bit gains up to the balance cutoff. Each site contributes at most
one nonzero gain. If no promotion crosses the cutoff, then all unrecorded
positions have an initial marker later than the cutoff. This supplies
the locked and controlled words needed for the long pilot estimate.

The hypotheses consist of marker counts, the two realized gain budgets,
the ordinary or repeated-word alternative, the schedule and the two
single-stage deferral bounds. There is no probability estimate for an
entire array among these hypotheses.
-/

set_option autoImplicit false
open Finset WindowMoment
open LocalDeletion.Marker.Data (balance)
open ForcedWord (AtScale On Inside GoodArray Controlled Locked mark δ light Many)
open scoped Classical
noncomputable section

namespace StageLaw.Program

variable {V L : Type} (P : Program V)

def through (m : ℕ) : Finset ℕ := P.stages.filter fun j => j ≤ balance m

def recorded (w : History ℕ V) (m n : ℕ) : Option Bool :=
  if P.finish w n ≤ balance m then some (P.signs w n) else none

variable {m n x d k N : ℕ} {A U : Finset ℕ} {w : History ℕ V}

theorem sum_gain (h : P.Route w n) (b : Bool) (m : ℕ) :
    (∑ j ∈ P.through m, ForcedWord.gain b (P.read j n w)) =
      ForcedWord.gain b (P.recorded w m n) := by
  have hd (j : ℕ) (hj : j ∈ P.through m) (he : j ≠ P.finish w n) :
      ForcedWord.gain b (P.read j n w) = 0 := by
    rw [P.read_eq h (mem_filter.mp hj).1, if_neg he]
    rfl
  unfold recorded
  split
  · rename_i he
    have hf := P.finish_stage h
    have hm : P.finish w n ∈ P.through m := mem_filter.mpr ⟨hf,he⟩
    rw [sum_eq_single_of_mem _ hm hd, P.read_eq h hf, if_pos rfl]
  · rename_i he
    exact sum_eq_zero fun j hj =>
      hd j hj (fun h' => he (h' ▸ (mem_filter.mp hj).2))

/-- The marker input and realized two-parameter balance test for one
set of indices U, after accounting for omissions and pooling rows. -/
structure Monitored (w : History ℕ V) (m x d : ℕ) (U : Finset ℕ) : Prop where
  few : (∑ l ∈ U, mark (balance m < P.first (x+l*d))) ≤ δ * U.card
  gain : ∀ b, (∑ j ∈ P.through m, ∑ l ∈ U,
    ForcedWord.gain b (P.read j (x+l*d) w)) ≤ U.card / (10:ℝ)

theorem locked_word (h : ∀ l ∈ U, P.Route w (x+l*d))
    (he : P.Clear m A w) (hU : ∀ l ∈ U, x+l*d ∈ A)
    (ht : P.Monitored w m x d U) : Locked (P.signs w) x d U := by
  refine ⟨fun l => P.recorded w m (x+l*d), ?_, ?_, ?_⟩
  · intro l _ b hb
    dsimp only [recorded] at hb
    split at hb
    · exact Option.some.inj hb
    · contradiction
  · apply le_trans _ ht.few
    apply sum_le_sum
    intro l hl
    by_cases e : balance m < P.first (x+l*d)
    · unfold mark
      rw [if_pos e]
      split <;> norm_num
    · have hs := P.early (h l hl) he (hU l hl) (le_of_not_gt e)
      simp [mark,recorded,hs,e]
  · intro b
    apply le_trans _ (ht.gain b)
    rw [sum_comm (s := P.through m)]
    exact le_of_eq (sum_congr rfl fun l hl => (P.sum_gain (h l hl) b m).symm)

/-- A deterministic certificate only for the tested sites of one word. -/
def BalancedAt (c : ForcedWord.Config) (slow : ℕ → L) (w : History ℕ V)
    (m x d k : ℕ) : Prop :=
    P.Monitored w m x d (range k) ∨
    ∃ i v, i+v ≤ k ∧ k ≤ 2*v ∧ c.internal m (x+i*d) d v ∧
      (¬Many slow m (x+i*d) d v →
        P.Monitored w m (x+i*d) d (light slow m (x+i*d) d v))

variable {c : ForcedWord.Config} {slow : ℕ → L}

/-- This is a condition on a complete raw history before the sentinel
draw. The second alternative asks only about a segment's light sites. -/
def Records (c : ForcedWord.Config) (N : ℕ) (slow : ℕ → L)
    (w : History ℕ V) : Prop :=
  ∀ ⦃m x d k⦄, c.start ≤ m → AtScale m d → Inside N x d k →
    c.ordinary m x d k → c.Main m k → c.α*m/4 ≤ k →
    P.BalancedAt c slow w m x d k

/-- Include each nonregular ordinary main word, even at shorter lengths. -/
def Catalog (c : ForcedWord.Config) (N : ℕ) (slow : ℕ → L)
    (regular : ℕ → ℕ → ℕ → ℕ → Prop) (w : History ℕ V) : Prop :=
  ∀ ⦃m x d k⦄, c.start ≤ m → AtScale m d → Inside N x d k →
    c.ordinary m x d k → c.Main m k → (c.α*m/4 ≤ k ∨ ¬regular m x d k) →
    P.BalancedAt c slow w m x d k

theorem records_of_catalog {regular : ℕ → ℕ → ℕ → ℕ → Prop}
    (h : P.Catalog c N slow regular w) : P.Records c N slow w :=
  fun _ _ _ _ hm hd hi ho hk ha => h hm hd hi ho hk (Or.inl ha)

theorem controlled (hr : ∀ n < N, P.Route w n)
    (hR : P.BalancedAt c slow w m x d k)
    (hh : Inside N x d k) (hfit : On A x d k) (he : P.Clear m A w) :
    Controlled c slow (P.signs w) m x d k := by
  rcases hR with h|⟨i,v,hv,hk',hb,h⟩
  · left
    exact P.locked_word (fun j hj => hr _ (hh j (mem_range.mp hj))) he
      (fun j hj => hfit j (mem_range.mp hj)) h
  · right
    refine ⟨i,v,hv,hk',hb,?_⟩
    intro hl
    have hp := hfit.sub hv
    have hx := hh.sub hv
    exact P.locked_word
      (fun j hj => hr _ (hx j (mem_range.mp (mem_sdiff.mp hj).1))) he
      (fun j hj => hp j (mem_range.mp (mem_sdiff.mp hj).1)) (h hl)

theorem good (hr : ∀ n < N, P.Route w n) (hR : P.Records c N slow w)
    (hm : c.start ≤ m) (hA : A ⊆ range N) (he : P.Clear m A w) :
    GoodArray c slow (P.signs w) m A := by
  intro x d k hd hfit ho hk ha
  have hh : Inside N x d k := fun j hj => mem_range.mp (hA (hfit j hj))
  exact P.controlled hr (hR hm hd hh ho hk ha) hh hfit he

#print axioms sum_gain
#print axioms locked_word
#print axioms good
end StageLaw.Program

end

/-!
# Balance certificates from record and light-row products

Each certificate asks for the marker bound and the exact products on
the eligible positions, represented here by inserting unit factors at
all inactive positions. Ordinary words use one cumulative inequality
per orientation. A light set uses unrestricted inequalities separately
on each row at each stage, with the actual cardinality allowance.
-/

set_option autoImplicit false
open Finset WindowMoment
open LocalDeletion.Marker.Data (balance)
open ForcedWord (mark δ)
open MonitorLists (factor)
open scoped Classical
noncomputable section

namespace StageLaw.Program

variable {V L : Type} (P : Program V)
  {w : History ℕ V} {m x d k : ℕ} {B D l C : ℝ} {U O : Finset ℕ}

theorem ordinary_monitor
    (h : Balance.Margin l C m) (hk : l * m ≤ k)
    (hr : ∀ i ∈ range k, P.Route w (x+i*d))
    (hl : (∑ i ∈ range k, mark (balance m < P.first (x+i*d))) ≤ δ * k)
    (hB : B ≤ (k:ℝ)/20) (hD : D ≤ C * (m:ℝ)^(0.90:ℝ))
    (hO : O.card ≤ 2 * (m:ℝ)^(0.25:ℝ))
    (hcap : ∀ b, (∏ j ∈ P.through m, ∏ i ∈ range k \ O,
      factor (1/2) b (P.read j (x+i*d) w)) ≤
        (2:ℝ) ^ (B + (4 + 8 * (balance m:ℝ)) * (m:ℝ)^(0.975:ℝ) + D)) :
    P.Monitored w m x d (range k) := by
  refine ⟨by simpa using hl,?_⟩
  intro b
  rw [card_range]
  refine le_trans ?_ (h.word k hk B D _ hB hD hO)
  apply Balance.ordinary (fun j i => P.read j (x+i*d) w) O (hcap b)
  intro i hi
  rw [P.sum_gain (hr i hi)]
  exact Balance.gain_le _ _

theorem through_card (m : ℕ) : (P.through m).card ≤ balance m + 1 := by
  refine (card_le_card (s := P.through m) (t := range (balance m+1)) ?_).trans (card_range _).le
  intro j hj
  exact mem_range.mpr (Nat.lt_succ.mpr (mem_filter.mp hj).2)

theorem light_monitor [DecidableEq L] {R : Finset L} {f : ℕ → L}
    (h : Balance.Margin l C m) (hk : l * m ≤ 4 * U.card)
    (hl : (∑ i ∈ U, mark (balance m < P.first (x+i*d))) ≤ δ * U.card)
    (hf : Set.MapsTo f U R) (hu : (R.card:ℝ) ≤ (m:ℝ)^(0.04:ℝ))
    (hcap : ∀ b, ∀ j ∈ P.through m, ∀ u ∈ R,
      (∏ i ∈ U with f i = u, factor (1/2) b (P.read j (x+i*d) w)) ≤
      (2:ℝ) ^ ((m:ℝ)^(0.94:ℝ) + StageRaw.gamma j * (U.filter (fun i => f i = u)).card)) :
    P.Monitored w m x d U := by
  refine ⟨hl,?_⟩
  intro b
  exact (Balance.light (fun j i => P.read j (x+i*d) w) hf (hcap b)).trans
    (h.rows _ _ _ hk (P.through_card m) hu)

#print axioms ordinary_monitor
#print axioms light_monitor
end StageLaw.Program

end
