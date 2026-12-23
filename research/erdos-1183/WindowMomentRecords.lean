import WindowMomentFixed
import LabelPrefixGains
import CubicLabelRates
import MonitorListsTrace
import LabelPrefixMarkers

/-!
# From an individual observed record to a schedule bound

The correction at a realized record of a progression of step d is
the same sum of log weights used for the incidence calculation.
After restoring it, the individual record estimate bounds the actual
product through any cut stage. The ordered product is taken over all
allowed positions. Factors at an inactive position are handled by
the same letter correspondence as the active ones.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

open LabelPrefix Erdos1183.CubicLabel Erdos1183.CubicLabel.Supply

namespace Schedule

/-- The cost of the extensions for the actual step. This definition
uses all stages from 1 to j and is zero at the initial stage. -/
def weight (d j : ℕ) : ℝ :=
  ∑ l ∈ Icc 1 j, logWeight (modulus l) (level (modulus l) d)

theorem weight_bound (d j : ℕ) : weight d j ≤ 3080 * (2:ℝ)^j :=
  (weight_rate (i := j) (a := fun l => level (modulus l) d)
    (fun l _ => Nat.mem_divisors.mpr ⟨level_dvd _ _, (modulus_valid l).sq.ne_zero⟩)).2

variable {V L W X Λ Q : Type} [Fintype X] {d k N m j : ℕ}
    {key : Keys L V N} {F : Family key W X} {a : X}
    {S : Schedule Λ Q d k} {x : Fin d} {T : Finset ℕ}
    {g : Fin d → Fin k → ℕ → ℝ} {f : ℕ → V → ℝ}

theorem weight_read (hq : key.Q = modulus) (hs : F.step a = d) (j : ℕ) :
    F.D (F.read j a) = weight d j := by
  rw [F.D_read, hq, hs, weight]

/-- The identity for a realized progression is independent of the
group's selection rule and has no probabilistic hypothesis. -/
theorem pref_read (S : Schedule Λ Q d k) (G : LabelPrefix.Group F)
    (hq : key.Q = modulus) (hs : F.step a = d)
    (hd : F.Distinct) (hlen : F.len (F.base a) = k)
    (ho : ∀ l : Fin k, l ∉ S.omitted x ↔ F.letter (F.base a) l.val ∈ G.allowed (F.base a))
    (ht : ∀ r ≤ j, r ∈ T)
    (hf : ∀ r ≤ j, ∀ l ∈ univ \ S.omitted x, g x l r = f r (key.site r (F.pos a l))) :
    S.pref T g x j = G.Y f (F.read j a) * (2:ℝ)^(weight d j) := by
  rw [← weight_read hq hs]
  exact S.pref_of_letters (fun r l => key.site r (F.pos a l)) f hf
    (G.ordered_product f hd a hlen T ht _ ho)

/-- Pointwise first field of Monitored. The record and even the
family may depend on the starting position and orientation. -/
theorem Scales.bound (hc : S.Scales m (weight d)) (hm : 1 ≤ m)
    (hroom : 4780 * (m:ℝ)^(0.990:ℝ) ≤ (m:ℝ)^(0.992:ℝ) / 2)
    (ht : ∀ j, 2^j ≤ m → j ∈ T) (hj : j < S.i₁)
    (G : LabelPrefix.Group F) (hq : key.Q = modulus) (hs : F.step a = d)
    (hd : F.Distinct) (hlen : F.len (F.base a) = k)
    (ho : ∀ l : Fin k, l ∉ S.omitted x ↔ F.letter (F.base a) l.val ∈ G.allowed (F.base a))
    (hf : ∀ r ≤ j, ∀ l ∈ univ \ S.omitted x, g x l r = f r (key.site r (F.pos a l)))
    (hy : G.Y f (F.read j a) ≤ (2:ℝ)^(S.incoming m j x + 3 * MonitorExp.r m)) :
    S.pref T g x j ≤ (2:ℝ)^S.prefixCap x j :=
  S.pref_bound (S.pref_read G hq hs hd hlen ho (hc.stages hm ht hj.le) hf) hy
    (hc.exponent x hm hroom hj (weight_bound d j))

#print axioms weight_bound
#print axioms weight_read
#print axioms pref_read
#print axioms Scales.bound

end Schedule
end WindowMoment
end

/-!
# Position factors from a common observed trace

On the ambient interval the scale-independent site index agrees with
the cubic key. Equality of keys fixes the first visit by the slow
projection, and fixes the earlier indices by refinement. The position
factor in the window therefore equals the factor of the observed
trace at precisely its recorded letter. This includes deferrals and
inactive positions. At a selected record the simultaneous individual
bound now implies the schedule's deterministic prefix estimate.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

namespace Schedule

open LabelPrefix Erdos1183.CubicLabel.Supply
open StageLaw (Frame Tables History)
variable {V L W X Λ Q I : Type} {d k N o m j : ℕ}
    {key : Keys L V N} {F : Family key W X} {a : X}
    {S : Schedule Λ Q d k} {x : Fin d} {T : Finset ℕ}
    {G : LabelPrefix.Group F} {P : Frame V I}

/-- Only realized indices on the interval are compared. -/
def Index (P : Frame V I) (key : Keys L V N) : Prop :=
  ∀ i n, n < N → P.index i n = key.site i n

theorem Index.coherent (h : Index P key) (first : L → ℕ)
    (hf : ∀ n, n < N → P.first n = first (key.slow n)) :
    P.Coherent N := by
  constructor
  · intro i n hn n' hn' he
    rw [h i n hn, h i n' hn'] at he
    rw [hf n hn, hf n' hn']
    exact key.first_eq first he
  · intro i n hn n' hn' he r hr
    rw [h i n hn, h i n' hn'] at he
    rw [h r n hn, h r n' hn']
    exact key.earlier hn hn' he hr

/-- A witnessed progression of the appropriate selected group. -/
structure Reading (S : Schedule Λ Q d k) (o : ℕ) (x : Fin d)
    (G : LabelPrefix.Group F) (a : X) : Prop where
  start : F.start a = o + x.val
  step : F.step a = d
  len : F.len (F.base a) = k
  select : G.select (F.base a)
  mask : ∀ l : Fin k, l ∉ S.omitted x ↔ F.letter (F.base a) l.val ∈ G.allowed (F.base a)

namespace Reading
variable (h : S.Reading o x G a)
include h

theorem position (l : Fin k) : F.pos a l.val = o + x.val + l.val * d := by
  rw [Family.pos, h.start, h.step]

theorem inside (l : Fin k) : F.pos a l.val < N :=
  F.fits a l.val (by rw [h.len]; exact l.isLt)

theorem letter (hi : Index P key) (r : ℕ) (l : Fin k) :
    P.index r (o + x.val + l.val * d) = key.site r (F.pos a l.val) := by
  rw [← h.position]
  exact hi _ _ (h.inside l)

theorem selected [Fintype X] (j : ℕ) : F.read j a ∈ G.R j := by
  rw [G.mem_R, F.root_read]
  exact h.select

/-- The same identity supplies the product comparison at an arbitrary
prefix and at every prospective trigger. -/
theorem term (hi : Index P key) (hc : P.Coherent N)
    (A : Tables V I) (c : ℝ) (b : Bool) (w : History ℕ V) (r : ℕ) (l : Fin k) :
    MonitorLists.factor c b ((P.fill A).program.read r (o + x.val + l.val * d) w) =
      MonitorLists.factor c b (P.trace N A w r (key.site r (F.pos a l.val))) := by
  rw [← h.position, ← hi r _ (h.inside l), P.trace_read N A hc w r (h.inside l)]

/-- Individual record control in the actual step experiment.
The trace factors include all stage letters at all earlier times. -/
theorem bound [Fintype X] (hs : S.Scales m (weight d))
    (hm : 1 ≤ m) (hroom : 4780 * (m:ℝ)^(0.990:ℝ) ≤ (m:ℝ)^(0.992:ℝ)/2)
    (ht : ∀ j, 2^j ≤ m → j ∈ T) (hj : j < S.i₁)
    (hq : key.Q = modulus) (hd : F.Distinct)
    (hi : Index P key) (hc : P.Coherent N) (A : Tables V I)
    (c : ℝ) (b : Bool) (w : History ℕ V)
    (hy : ∀ z ∈ G.R j,
      G.Y (fun r v => MonitorLists.factor c b (P.trace N A w r v)) z ≤
        (2:ℝ)^(S.incoming m j x + 3 * MonitorExp.r m)) :
    S.pref T (fun y l r =>
      MonitorLists.factor c b ((P.fill A).program.read r (o + y.val + l.val * d) w)) x j ≤
        (2:ℝ)^S.prefixCap x j :=
  hs.bound (f := fun r v => MonitorLists.factor c b (P.trace N A w r v))
    hm hroom ht hj G hq h.step hd h.len h.mask
    (fun r _ l _ => h.term hi hc A c b w r l) (hy _ (h.selected j))

#print axioms term
#print axioms bound
end Reading
#print axioms Index.coherent
end Schedule
end WindowMoment
end

/-!
# Selecting the regular record group of each start

The matrix label and the marker supply flag determine the tier. A
witness records a progression of the fixed step and length, together
with the omission mask and marker facts on its slow word. Either
regular tier gives a nonempty anchor set at a main length. The
record is therefore selected at every stage. Its base exponent is
exactly the one used in the individual and through estimates.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

namespace Schedule

open LabelPrefix LocalDeletion.Marker.Data
variable {V L W X Λ Q H : Type} [DecidableEq L] {d k N o m : ℕ}
    {key : Keys L V N} {F : Family key W X} {a : X}
    {S : Schedule Λ Q d k} {x : Fin d}
    {J : L → ℕ} {words : W → Word L H} {B : ℕ → H → ℝ}

/-- At a regular start exactly one of the regular tiers is used. -/
def tier (S : Schedule Λ Q d k) (x : Fin d) (z : H) : Tier H :=
  if S.supply x then .supplied z else .poor z

structure Witness (S : Schedule Λ Q d k) (o m : ℕ) (x : Fin d)
    (J : L → ℕ) (words : W → Word L H) (F : Family key W X) (a : X)
    (B : ℕ → H → ℝ) : Prop where
  start : F.start a = o + x.val
  step : F.step a = d
  len : F.len (F.base a) = k
  scale : (words (F.base a)).line.scale = m
  regular : (words (F.base a)).regular
  bits : S.B x = B m (words (F.base a)).matrix
  supply : S.supply x ↔ ¬ LocalDeletion.Marker.Data.poor J m (words (F.base a)).line.sites
  mask : ∀ l : Fin k, l ∉ S.omitted x ↔ F.letter (F.base a) l.val ∈ (words (F.base a)).anchors
  few : (words (F.base a)).omitted.card < k

namespace Witness

variable (h : S.Witness o m x J words F a B)
include h

theorem base (E : ℕ → ℝ) :
    S.tierBase m x = exponent B E m (S.tier x (words (F.base a)).matrix) := by
  unfold tierBase tier
  by_cases hs : S.supply x
  · simp only [if_pos hs, exponent, h.bits]
  · simp only [if_neg hs, exponent, h.bits, show (997/1000:ℝ) = 0.997 by norm_num]

theorem supplied (U : Aligned F words) (R : W → Prop) (hs : S.supply x) :
    S.Reading o x (U.block R J m k (.supplied (words (F.base a)).matrix)) a := by
  refine ⟨h.start, h.step, h.len, ?_, h.mask⟩
  exact U.active R J m k (.supplied (words (F.base a)).matrix)
    h.scale h.len ⟨h.regular, rfl, h.supply.mp hs⟩ h.few

theorem scarce (U : Aligned F words) (R : W → Prop) (hs : ¬ S.supply x) :
    S.Reading o x (U.block R J m k (.poor (words (F.base a)).matrix)) a := by
  refine ⟨h.start, h.step, h.len, ?_, h.mask⟩
  exact U.active R J m k (.poor (words (F.base a)).matrix)
    h.scale h.len ⟨h.regular, rfl, not_not.mp (mt h.supply.mpr hs)⟩ h.few

theorem reading (U : Aligned F words) (R : W → Prop) :
    S.Reading o x (U.block R J m k (S.tier x (words (F.base a)).matrix)) a := by
  unfold tier
  split
  next hs => exact h.supplied U R hs
  next hs => exact h.scarce U R hs

#print axioms base
#print axioms supplied
#print axioms reading
end Witness
end Schedule
end WindowMoment
