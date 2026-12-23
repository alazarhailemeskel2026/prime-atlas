import ForcedWordFamily
import ForcedWordMixture
import LocalDeletionScales
import LocalDeletionCalibration

/-!
# Sentinel calibration weights, incidence, and upper-class tests
-/

set_option autoImplicit false
noncomputable section

section

/-!
## Cost of a mixed test

Weights are 64(C+1)m for an upper test and p²k/1024 for a lower
test. The parameter t fixes an exponential tilt for the upper tail.
The numerical inputs below include the alphabet size, the long length
multiplier, and the initial scale. No mixture probability estimates are
assumed. Both estimates use only the eightfold multiplicity and size
conclusions in Valid.
-/

open Finset Real SentinelSwap
open scoped Classical

namespace ForcedWord

def cs (p : ℝ) : ℝ := p^2 / 1024
def rise (C : ℝ) : ℝ := 64*(C+1)
def slope (c : Config) (p : ℝ) : ℝ := cs p * c.lower / 2
def τ (p : ℝ) : ℝ := cs p / 128

def weight {V : Type} (C p : ℝ) (a : Record V) : ℝ :=
  if a.kind = .upper then rise C * a.m else cs p * a.k

structure Prepared (c : Config) (C p t : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  p_pos : 0 < p
  p_small : p < 1 / 2^100
  t_pos : 0 < t
  tilt : exp t * (4*p) ≤ 1
  upper : 2 * rise C ≤ (t*δ/8 - log 2) * c.lower
  fixed : rise C ≤ cs p * c.B
  start : 32 * (1 + log (1/p)) ≤ slope c p * c.start

variable {V G : Type} {C p t : ℝ} {c : Config} {a : Record V}

namespace Prepared

variable (R : Prepared c C p t)
include R

theorem p_half : p < 1/2 := R.p_small.trans (by norm_num)
theorem p_sq : p^2 ≤ 1 := by nlinarith [R.p_half, R.p_pos]
theorem cs_pos : 0 < cs p := by unfold cs; have := R.p_pos; positivity
theorem cs_le : cs p ≤ 1 := by unfold cs; linarith [R.p_sq]
theorem τ_pos : 0 < τ p := div_pos R.cs_pos (by norm_num)
theorem τ_le : τ p ≤ 1/8 := by unfold τ; linarith [R.cs_le]
theorem slope_pos : 0 < slope c p :=
  div_pos (mul_pos R.cs_pos c.lower_pos) (by norm_num)
theorem slope_le : slope c p ≤ rise C := by
  have he : c.lower ≤ 1 := by linarith [c.lower_le, c.α_le]
  unfold slope rise
  linarith [mul_le_mul_of_nonneg_left he R.cs_pos.le, R.cs_le, R.C_nonneg]

theorem weight_scale (h : Valid c a) : slope c p * a.m ≤ weight C p a := by
  unfold weight
  split
  · exact mul_le_mul_of_nonneg_right R.slope_le (Nat.cast_nonneg _)
  · unfold slope
    linarith [mul_le_mul_of_nonneg_left h.short R.cs_pos.le]

theorem weight_large (h : Valid c a) : 32 * (1 + log (1/p)) ≤ weight C p a :=
  R.start.trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.scale)
    R.slope_pos.le).trans (R.weight_scale h))

theorem weight_linear (h : Valid c a) : cs p * a.supp.card ≤ weight C p a := by
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.support) R.cs_pos.le).trans ?_
  unfold weight
  split
  next hi =>
    have he : (a.k:ℝ) ≤ a.m := by
      linarith [(h.upper_length hi).2,
        mul_le_mul_of_nonneg_right c.α_le (Nat.cast_nonneg a.m)]
    have ht : 1 ≤ rise C := by unfold rise; linarith [R.C_nonneg]
    exact (mul_le_mul_of_nonneg_left he R.cs_pos.le).trans
      (mul_le_mul_of_nonneg_right (R.cs_le.trans ht) (Nat.cast_nonneg _))
  next => exact le_rfl

theorem weight_main (h : Valid c a) (ha : a.kind ≠ .middle) :
    rise C * a.m ≤ weight C p a := by
  unfold weight
  split
  next => exact le_rfl
  next hn =>
    have hf : a.kind = .fixed := by cases hk : a.kind <;> simp_all
    rw [h.fixed_length hf, Config.h, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right R.fixed (Nat.cast_nonneg _)

/-- The tilt pays for the number of potential witnesses and twice
the upper-test weight. -/
theorem upper_cost (h : Valid c a) (ha : a.kind = .upper) :
    a.supp.card * log 2 - t * (δ * a.k / 8) ≤ -(2 * weight C p a) := by
  have h₀ : 0 ≤ t*δ/8 - log 2 := by
    have hr : 0 < rise C := by unfold rise; linarith [R.C_nonneg]
    exact le_of_mul_le_mul_right (by rw [zero_mul]; linarith [R.upper]) c.lower_pos
  have h₁ := mul_le_mul_of_nonneg_left (h.upper_length ha).1 h₀
  have h₂ := mul_le_mul_of_nonneg_right R.upper (Nat.cast_nonneg a.m)
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.support)
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  rw [weight, if_pos ha]
  linarith

end Prepared

theorem lower_cost (h : Valid c a) (ha : a.kind ≠ .upper) :
    a.supp.card * (-(p^2) / 2) - (-(p^2 * a.k / 256)) ≤ -(2 * weight C p a) := by
  have he : (a.k:ℝ) ≤ 16 * a.supp.card := by exact_mod_cast h.supply
  rw [weight, if_neg ha, cs]
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg p),
    mul_nonneg (sq_nonneg p) (Nat.cast_nonneg a.k)]

namespace Record

open Mixture

variable [AddGroup G] {σ g : G} {r : Pair V G}

/-- The part of the two-copy event belonging to one translate. -/
def Mixed (a : Record V) (p : ℝ) (σ g : G) (r : Pair V G) : Prop :=
  ∃ z : Word V G, (∀ i ∈ a.supp, z i = r.1 i ∨ z i = r.2 i) ∧ a.Fails p σ z g

private theorem covered (h : a.Bounded) (P Q : V → Prop)
    (hh : ∀ i ∈ a.supp, P i → Q i) :
    a.occ P ≤ 8 * ((a.supp.filter Q).card:ℝ) := by
  have hsub : a.supp.filter P ⊆ a.supp.filter Q := by
    intro i hi
    obtain ⟨hi, hp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, hh i hi hp⟩
  exact (a.occ_le h P).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) (by norm_num))

theorem upper_hits (h : Valid c a) (ha : a.kind = .upper) (hm : a.Mixed p σ g r) :
    δ * a.k / 8 ≤ hits a.supp (either g (g + σ)) r := by
  obtain ⟨z, hz, he⟩ := hm
  rw [Fails, if_pos ha] at he
  have ht : δ * a.k < 8 * hits a.supp (either g (g + σ)) r := by
    refine he.trans_le (covered h.bounded (fun i => z i = g ∨ z i = g + σ)
      (fun i => either g (g + σ) (r.1 i, r.2 i)) ?_)
    intro i hi hp
    rcases hz i hi with h₁ | h₂
    · exact Or.inl (by simpa only [h₁] using hp)
    · exact Or.inr (by simpa only [h₂] using hp)
  linarith

theorem lower_hits (ha : a.kind ≠ .upper) (hm : a.Mixed p σ g r) :
    hits a.supp (twice g) r ≤ p^2 * a.k / 256 := by
  obtain ⟨z, hz, he⟩ := hm
  rw [Fails, if_neg ha] at he
  refine le_trans ?_ ((a.distinct_le (fun i => z i = g)).trans he.le)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hi, hpair⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi, ?_⟩
  change (r.1 i, r.2 i) = (g,g) at hpair
  rcases hz i hi with h₁ | h₂
  · exact h₁.trans (congrArg Prod.fst hpair)
  · exact h₂.trans (congrArg Prod.snd hpair)

variable [Fintype V] [Fintype G]

theorem mixed_prob (R : Prepared c C (rate G) t) (h : Valid c a) (σ g : G) :
    prob (System.world V G) (a.Mixed (rate G) σ g) ≤ exp (-(2 * weight C (rate G) a)) := by
  by_cases ha : a.kind = .upper
  · refine (tail a.supp (either g (g + σ)) t (t * (δ * a.k / 8)) (log 2) _
      (fun _ hr => mul_le_mul_of_nonneg_left (upper_hits h ha hr) R.t_pos.le)
      (upper_tilt _ _ R.tilt)).trans ?_
    exact exp_monotone (R.upper_cost h ha)
  · refine (tail a.supp (twice g) (-1) (-(rate G ^ 2 * a.k / 256))
      (-(rate G ^ 2) / 2) _ (fun _ hr => by rw [neg_one_mul]; exact neg_le_neg (lower_hits ha hr))
      (lower_tilt g)).trans ?_
    exact exp_monotone (lower_cost h ha)

theorem present_prob (R : Prepared c C (rate G) t) (h : Valid c a) (σ : G) :
    prob (System.world V G) ((system (rate G) σ).Present a) ≤ exp (-weight C (rate G) a) := by
  refine (prob_cover _ _ univ (a.Mixed (rate G) σ) ?_).trans ?_
  · rintro r ⟨z,hz,g,hg⟩
    exact ⟨g, mem_univ _, z, hz, hg⟩
  · have hc : 0 < (Fintype.card G:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hn : (1:ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
    have hw := R.weight_large h
    rw [show (1:ℝ) / rate G = Fintype.card G by simp [rate]] at hw
    refine (sum_le_sum (fun g _ => mixed_prob R h σ g)).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    calc
      _ = exp (log (Fintype.card G:ℝ) + -(2 * weight C (rate G) a)) := by
        rw [exp_add, exp_log hc]
      _ ≤ _ := exp_monotone (by linarith [log_nonneg hn])

#print axioms upper_hits
#print axioms lower_hits
#print axioms mixed_prob
#print axioms present_prob

end Record
end ForcedWord

end

section

/-!
## From incidence counts to simultaneous calibration

The incidence inputs count distinct tested lists through a fixed enlarged
letter at a fixed scale and kind. The upper and fixed tests use the same
exponent C. For the middle test we need just the single positive exponent
slope/32, allowable in the subexponential bound. We regroup by scale and
use the summable comparison of LocalDeletion.Marker.Scale. The resulting
weights apply to every finite subfamily, uniformly in the interval.
-/

open Finset Real SentinelSwap
open LocalDeletion.Marker.Scale (step step_nonneg sum_budget by_count)
open scoped Classical

namespace ForcedWord

variable {L V G D : Type} {c : Config} {N : ℕ} {C p t : ℝ}
  {slow : ℕ → L} {v : ℕ → V} {F : Finset (Record V)} {a : Record V}

def incidence (c : Config) (C p : ℝ) (kind : Kind) : ℝ :=
  if kind = .middle then slope c p / 32 else C

/-- Uniform count of distinct lists through one prescribed letter.
Quantifying over finite subfamilies also allows a set of event names
with no prechosen enumeration. -/
def Counts (c : Config) (N : ℕ) (slow : ℕ → L) (v : ℕ → V) (C p : ℝ) : Prop :=
  ∀ (m : ℕ), c.start ≤ m → ∀ (kind : Kind) (u : V) (A : Finset (Record V)),
    (A : Set (Record V)) ⊆ family c N slow v →
    (∀ a ∈ A, a.m = m ∧ a.kind = kind ∧ u ∈ a.supp) →
      (A.card:ℝ) ≤ exp (incidence c C p kind * m)

/-- Numerical scale cutoff conditions, independent of the experiment. -/
structure Late (c : Config) (p : ℝ) : Prop where
  margin : ∀ j ≥ c.start, (j:ℝ) ^ (1/2:ℝ) ≤ slope c p / 32 * j
  charge : ∀ j ≥ c.start, 1 * (j:ℝ) * exp (-((j:ℝ) ^ (1/2:ℝ))) ≤ τ p / 3 * step j

namespace Prepared

variable (R : Prepared c C p t)
include R

theorem slope_small : slope c p ≤ 1 := by
  have he : c.lower ≤ 1 := by linarith [c.lower_le, c.α_le]
  unfold slope
  linarith [mul_le_mul_of_nonneg_left he R.cs_pos.le, R.cs_le]

theorem pay (late : Late c p) (h : Valid c a) :
    incidence c C p a.kind * a.m + (a.m:ℝ) ^ (1/2:ℝ) ≤ weight C p a / 16 := by
  have hh := late.margin a.m h.scale
  unfold incidence
  split
  · linarith [R.weight_scale h]
  next ha =>
    have he := R.weight_main h ha
    unfold rise at he
    linarith [mul_le_mul_of_nonneg_right R.slope_small (Nat.cast_nonneg a.m),
      mul_nonneg R.C_nonneg (Nat.cast_nonneg a.m), Nat.cast_nonneg (α := ℝ) a.m]

theorem kind_load (late : Late c p) (hv : Multiplicity c N v)
    (hc : Counts c N slow v C p) (hf : (F : Set (Record V)) ⊆ family c N slow v)
    (u : V) (kind : Kind) :
    (∑ a ∈ F.filter (fun a => u ∈ a.supp) with a.kind = kind,
      exp (-weight C p a / 16)) ≤ τ p / 3 := by
  have hτ : 0 ≤ τ p / 3 := div_nonneg R.τ_pos.le (by norm_num)
  apply sum_budget _ Record.m _ hτ
  intro j
  let A := ((F.filter (fun a => u ∈ a.supp)).filter (fun a => a.kind = kind)).filter
    (fun a => a.m = j)
  have he : ∀ a ∈ A, a ∈ F ∧ a.m = j ∧ a.kind = kind ∧ u ∈ a.supp := by
    intro a ha
    simp only [A, mem_filter] at ha
    exact ⟨ha.1.1.1,ha.2,ha.1.2,ha.1.1.2⟩
  have hA : (A : Set (Record V)) ⊆ family c N slow v := fun a ha => hf (he a ha).1
  have hvalid : ∀ a ∈ A, Valid c a := fun a ha => Tested.valid (hA ha) hv
  change (∑ a ∈ A, exp (-weight C p a / 16)) ≤ _
  by_cases hj : c.start ≤ j
  · have h₁ : (1:ℝ) ≤ j := by
      exact_mod_cast (c.start_large.le.trans hj)
    refine le_trans ?_ (late.charge j hj)
    apply by_count A _ (Nat.cast_nonneg j) zero_le_one
      (hc j hj kind u A hA (fun a ha => (he a ha).2))
    intro a ha
    have hbound := R.pay late (hvalid a ha)
    rw [(he a ha).2.1, (he a ha).2.2.1] at hbound
    refine (exp_monotone (by linarith :
      -weight C p a / 16 ≤ -(incidence c C p kind * j + (j:ℝ) ^ (1/2:ℝ)))).trans ?_
    exact le_mul_of_one_le_left (exp_pos _).le (by simpa only [one_mul] using h₁)
  · have hz : A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hj ((he a ha).2.1 ▸ (hvalid a ha).scale)
    rw [hz, sum_empty]
    exact mul_nonneg hτ (step_nonneg (Nat.cast_nonneg _))

theorem load (late : Late c p) (hv : Multiplicity c N v)
    (hc : Counts c N slow v C p) (hf : (F : Set (Record V)) ⊆ family c N slow v)
    (u : V) :
    (∑ a ∈ F.filter (fun a => u ∈ a.supp), exp (-weight C p a / 16)) ≤ τ p := by
  let S := F.filter (fun a => u ∈ a.supp)
  let f := fun a : Record V => exp (-weight C p a / 16)
  let q := fun i : Kind => ∑ a ∈ S with a.kind = i, f a
  have he : (∑ a ∈ S, f a) = q .upper + q .middle + q .fixed := by
    simp only [q, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    cases hk : a.kind <;> simp
  have hh : ∀ i, q i ≤ τ p / 3 := R.kind_load late hv hc hf u
  change (∑ a ∈ S, f a) ≤ _
  rw [he]
  linarith [hh .upper, hh .middle, hh .fixed]

end Prepared

open Mixture

theorem hypotheses [Fintype V] [Fintype G] [AddGroup G]
    (R : Prepared c C (rate G) t) (late : Late c (rate G)) (hv : Multiplicity c N v)
    (hc : Counts c N slow v C (rate G)) (hf : (F : Set (Record V)) ⊆ family c N slow v)
    (σ : G) :
    (Record.system (V := V) (rate G) σ).Hyp F (weight C (rate G)) (cs (rate G)) (τ (rate G)) := by
  have hh : ∀ a ∈ F, Valid c a := fun _ ha => Tested.valid (hf ha) hv
  refine ⟨R.cs_pos, R.τ_pos, R.τ_le, le_rfl, ?_, ?_, ?_, R.load late hv hc hf⟩
  · exact fun a ha => Record.present_prob R (hh a ha) σ
  · exact fun a ha => R.weight_linear (hh a ha)
  · intro a ha
    have he := R.weight_large (hh a ha)
    rw [show (1:ℝ) / rate G = Fintype.card G by simp [rate]] at he
    exact he

/-- Lower bound on the cost of crossing two upper classes. -/
theorem crossing (R : Prepared c C p t) (hv : Multiplicity c N v)
    {cl : ℕ → V → D} (hc : Classes c N v cl) {m : ℕ} (hm : c.start ≤ m)
    (ha : a ∈ family c N slow v) {u z : V} (hu : u ∈ a.supp) (hz : z ∈ a.supp)
    (hne : cl m u ≠ cl m z) :
    slope c p * (m:ℝ) ^ (8/10:ℝ) ≤ weight C p a := by
  have he := Tested.crossing ha hc hm hu hz hne
  exact (mul_le_mul_of_nonneg_left he.le R.slope_pos.le).trans
    (R.weight_scale (Tested.valid ha hv))

#print axioms Prepared.load
#print axioms hypotheses
#print axioms crossing

end ForcedWord

end

section

/-!
## Geometric interfaces for sentinel records

This file supplies two optional ways to discharge the geometric
hypotheses in law_exists. Restrict arbitrary label coordinates to high
indices, assuming dependence on roundings from that index onward.
For incidence it suffices to count lists of each fixed length. The
factor m+1 for main lengths is absorbed by one extra unit of exponent
for the upper test and a small fixed exponent for the heavy-site test.
The fixed-length assumption itself still comes from the label counts.
-/

open Finset Real Filter
open scoped Classical

namespace ForcedWord

variable {D L V : Type} {c : Config} {C p : ℝ} {N : ℕ}
  {v : ℕ → V} {slow : ℕ → L}

/-- The coordinate at index l+1 only uses roundings at indices r+1
with r ≥ l. Unused coordinates may be constant. -/
def FutureData (c : Config) (N : ℕ) (v : ℕ → V) (data : V → ℕ → D) : Prop :=
  ∀ {n j : ℕ}, n < N → j < N → ∀ l, c.retained (l+1) →
    (∀ r ≥ l, c.retained (r+1) → cell r n = cell r j) → data (v n) l = data (v j) l

def upperKey (c : Config) (data : V → ℕ → D) (m : ℕ) (u : V) (l : ℕ) : Option D :=
  if c.retained (l+1) ∧ (m:ℝ) ^ (9/10:ℝ) ≤ (l:ℝ)+1 then some (data u l) else none

theorem FutureData.classes {data : V → ℕ → D} (h : FutureData c N v data) :
    Classes c N v (upperKey c data) := by
  intro m n j _ hn hj he
  funext l
  unfold upperKey
  split
  next hl =>
    exact congrArg some (h hn hj l hl.1 (fun r hr hret =>
      he r hret (hl.2.trans (add_le_add (Nat.cast_le.mpr hr) le_rfl))))
  next => exact rfl

/-- The common count exponent C includes one unit to absorb the
choice of ordinary length. -/
def fixedRate (c : Config) (C p : ℝ) (kind : Kind) : ℝ :=
  if kind = .middle then slope c p / 64 else C-1

def FixedCounts (c : Config) (N : ℕ) (slow : ℕ → L) (v : ℕ → V) (C p : ℝ) : Prop :=
  ∀ m ≥ c.start, ∀ (k : ℕ) (kind : Kind) (u : V) (A : Finset (Record V)),
    (A : Set (Record V)) ⊆ family c N slow v →
    (∀ a ∈ A, a.m = m ∧ a.k = k ∧ a.kind = kind ∧ u ∈ a.supp) →
      (A.card:ℝ) ≤ exp (fixedRate c C p kind * m)

def lengths (c : Config) (m : ℕ) (kind : Kind) : Finset ℕ :=
  if kind = .fixed then {c.h m} else range (m+1)

theorem length_count (c : Config) (m : ℕ) (kind : Kind) :
    (lengths c m kind).card ≤ m+1 := by
  unfold lengths
  split <;> simp

theorem Tested.length {a : Record V} (h : Tested c N slow v a) :
    a.k ∈ lengths c a.m a.kind := by
  have he {j k : ℕ} (hk : (k:ℝ) ≤ 2*c.α*j) : k < j+1 := by
    have hle : (k:ℝ) ≤ j := by
      linarith [mul_le_mul_of_nonneg_right c.α_le (Nat.cast_nonneg j)]
    exact Nat.lt_succ_of_le (Nat.cast_le.mp hle)
  cases h with
  | upper _ _ _ hk _ => simpa [Record.read, lengths] using he hk.2
  | middle _ _ _ hk _ _ => simpa [Record.read, lengths] using he hk.2
  | fixed => simp [Record.read, lengths]

/-- A single additional cutoff suffices for all choices of lengths. -/
def LengthRoom (c : Config) (p : ℝ) : Prop :=
  ∀ m ≥ c.start, (m:ℝ)+1 ≤ exp (slope c p / 64 * m)

theorem length_cutoff {r : ℝ} (hr : 0 < r) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (m:ℝ)+1 ≤ exp (r / 64 * m) :=
  eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    (LocalDeletion.Marker.Data.log_factor (div_pos hr (by norm_num : (0:ℝ) < 64))))

theorem FixedCounts.counts (h : FixedCounts c N slow v C p) (hr : LengthRoom c p) :
    Counts c N slow v C p := by
  intro m hm kind u A hA hu
  have hmap : ∀ a ∈ A, a.k ∈ lengths c m kind := by
    intro a ha
    have he := Tested.length (hA ha)
    rwa [(hu a ha).1, (hu a ha).2.1] at he
  have hcount (k : ℕ) : ((A.filter fun a => a.k = k).card:ℝ) ≤ exp (fixedRate c C p kind * m) := by
    refine h m hm k kind u _ (fun _ ha => hA (mem_filter.mp ha).1) ?_
    intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    exact ⟨(hu a ha).1,he,(hu a ha).2⟩
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  refine (sum_le_sum (fun k _ => hcount k)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hl : ((lengths c m kind).card:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast length_count c m kind
  refine (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans ?_
  by_cases hk : kind = .middle
  · refine (mul_le_mul_of_nonneg_right (hr _ hm) (exp_pos _).le).trans_eq ?_
    rw [← exp_add, fixedRate, incidence, if_pos hk, if_pos hk]
    congr 1
    ring
  · refine (mul_le_mul_of_nonneg_right (add_one_le_exp (m:ℝ)) (exp_pos _).le).trans_eq ?_
    rw [← exp_add, fixedRate, incidence, if_neg hk, if_neg hk]
    congr 1
    ring

#print axioms FutureData.classes
#print axioms length_cutoff
#print axioms FixedCounts.counts

end ForcedWord

end
