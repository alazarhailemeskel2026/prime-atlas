import Mathlib.Data.Nat.Log
import WindowMomentRecords
import MonitorListsDemand
import MonitorExpLink
import MonitorExpSchedule
import StageLawRectangle
import MonitorExpTrace

/-!
# Individual charges and the late test on a realized window

For each reading of a regular start, the maintained individual
charge suffices for the prefix bound. The charged through sums and
class geometry make a supplied record eligible for the late packet.
At the actual test stage the no-deferral event ensures that every
active site in the window is locked. The selected packet's raw sign
test then yields the second clause of Monitored.

All statements are pointwise on one raw history. The decision to
prepare a packet uses the earlier product and the supplied markers.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

namespace Schedule

open LabelPrefix Erdos1183.CubicLabel.Supply
open StageLaw (Frame Tables History before rectangle)
open MonitorExp.Late (Ready prepare)
variable {V L W X Λ Q I β δ : Type} [Fintype X] {d k N o m j lim : ℕ}
    {key : Keys L V N} {F : Family key W X} {a : X}
    {S : Schedule Λ Q d k} {x : Fin d} {T : Finset ℕ}
    {G : LabelPrefix.Group F} {P : Frame V I} {A : Tables V I}
    {w : History ℕ V} {s : Bool} {p : ℝ → V → β} {cls : V → δ}
    {B C E : ℝ}

abbrev observed (N : ℕ) (P : Frame V I) (A : Tables V I) (w : History ℕ V)
    (s : Bool) (ρ : ℝ) : ℕ → V → ℝ :=
  MonitorLists.Demand.factors (1-2*ρ) s (P.trace N A w)

def actual (o : ℕ) (P : Frame V I) (A : Tables V I) (w : History ℕ V)
    (s : Bool) (ρ : ℝ) (x : Fin d) (l : Fin k) (i : ℕ) : ℝ :=
  MonitorLists.factor (1-2*ρ) s ((P.fill A).program.read i (o+x.val+l.val*d) w)

def active (N : ℕ) (P : Frame V I) (A : Tables V I) (w : History ℕ V) (i : ℕ) : V → Prop :=
  P.available N A i (before P.base i w)

/-- At the first visit of a recorded slow letter the corresponding
site occurs among the active sites, regardless of deferrals elsewhere. -/
theorem Index.initial (hi : Index P key) (J : L → ℕ)
    (hfirst : ∀ n, n < N → P.first n = J (key.slow n))
    (G : LabelPrefix.Group F) (a : X) (A : Tables V I) (w : History ℕ V) (i : ℕ)
    (v : V) (hv : v ∈ G.anchor (F.read i a)) (hJ : J (key.forget v) = i) :
    active N P A w i v := by
  obtain ⟨z, hz, hv⟩ := G.mem_anchor.mp hv
  rw [F.root_read] at hz
  have hz' := (G.mem_placed.mp hz).1
  have hn : F.pos a z < N := F.fits a z hz'
  rw [F.value_read i a hz'] at hv
  subst v
  refine ⟨F.pos a z, hn, hi _ _ hn, (P.fill A).initial w ?_⟩
  change P.first (F.pos a z) = i
  rw [hfirst _ hn]
  rwa [key.drop] at hJ

theorem Reading.charged (h : S.Reading o x G a)
    (hs : S.Scales m (weight d)) (hm : 1 ≤ m)
    (hroom : 4780 * (m:ℝ)^(0.990:ℝ) ≤ (m:ℝ)^(0.992:ℝ)/2)
    (ht : ∀ j, 2^j ≤ m → j ∈ T) (hj : j < S.i₁)
    (hq : key.Q = modulus) (hd : F.Distinct)
    (hi : Index P key) (hc : P.Coherent N) (hb : S.tierBase m x = B)
    (hy : MonitorLists.Charged G B m j (observed N P A w s S.ρ)) :
    S.pref T (actual o P A w s S.ρ) x j ≤ (2:ℝ)^S.prefixCap x j := by
  subst B
  exact h.bound hs hm hroom ht hj hq hd hi hc A (1-2*S.ρ) s w hy.individual

variable [LinearOrder V]

theorem Reading.trigger (h : S.Reading o x G a)
    (hs : S.Scales m (weight d)) (hmain : S.main)
    (ht : ∀ j, 2^j ≤ m → j ∈ (P.fill A).program.stages)
    (hj : j < S.i₁) (hd : F.Distinct) (hi : Index P key) (hc : P.Coherent N)
    (hb : S.B x = B)
    (hr : Ready G (observed N P A w s S.ρ) B p C m S.test j)
    (he : (prepare hr (active N P A w S.test)).enough E (F.read S.test a))
    (hclear : (P.fill A).program.Clear m (rectangle o d k) w)
    (hsafe : ∀ U ∈ ((prepare hr (active N P A w S.test)).packet E).tests,
      StageRaw.Balanced U (w S.test) ∧ (m:ℝ)^(0.998:ℝ) ≤ 2 * U.card)
    (hfire : (2:ℝ)^(S.B x - S.u) <
      S.pref (P.fill A).program.stages (actual o P A w s S.ρ) x j) :
    Monitor.Balanced (fun l : Fin k => actual o P A w s S.ρ x l S.test)
      (univ \ S.omitted x) S.ρ S.v := by
  have hm : 1 ≤ m := le_trans (by norm_num : (1:ℕ) ≤ 2^250) hr.cutoff
  refine MonitorExp.Late.trigger (S := S) (x := x) (a := a)
    (g := actual o P A w s S.ρ) hr (active N P A w S.test)
    h.select hd h.len h.mask hb hs.u hs.v (hs.stages hm ht hj.le)
    (fun r _ l _ => h.term hi hc A (1-2*S.ρ) s w r l) he
    (P.fill A).program.toSigning w s (fun l => o+x.val+l.val*d)
    (fun l _ => h.letter hi S.test l) ?_ ?_ (fun _ _ => rfl) hsafe hfire
  · intro l _
    have hn := h.inside l
    rw [h.position] at hn
    exact (P.available_iff N A hc S.test (before P.base S.test w) hn).symm
  · intro l _
    exact (P.fill A).program.test_locks hclear hs.test (hs.star hr.cutoff ht hmain).2 x l

#print axioms Index.initial
#print axioms Reading.charged
#print axioms Reading.trigger
end Schedule
end WindowMoment
end

/-!
# The two monitor clauses from the simultaneous requests

At a fixed main length the regular words use the supplied and poor
tiers of a single aligned marker family. The request at each tier
uses the common terminal stage floor(log₂ m). The individual charge
is read at the actual prefix, and a separate request records each
possible early trigger for a supplied tier. The packet serving that
request has been chosen on the truncated history.

The hypotheses identify the requests and the witnessed records. The
conclusion includes the product estimates and the triggered balance
for every regular start of this concrete interval.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

namespace Schedule

open LabelPrefix LocalDeletion.Marker.Data Erdos1183.CubicLabel.Supply
open MonitorLists (Demand Requests)
open MonitorExp.Late (Need raw)
open StageLaw (Frame Tables History before rectangle)

variable {V L W X Λ Q I β H : Type} [Fintype X] [DecidableEq L] [LinearOrder V]
    {d k N o m j : ℕ} {key : Keys L V N} {F : Family key W X} {a : X}
    {S : Schedule Λ Q d k} {x : Fin d} {P : Frame V I} {A : Tables V I}
    {w : History ℕ V} {s : Bool} {p : ℝ → V → β} {C E : ℝ}
    {J : L → ℕ} {words : W → Word L H} {B : ℕ → H → ℝ}
    {U : Aligned F words} {R : W → Prop} {D : Requests p m C}
    {jobs : ℕ → Finset (Need V)} {fallback : ℕ → ℝ}

/-- Every prefix used for a cap lies in the life of its request. -/
theorem Scales.stop (hs : S.Scales m (weight d)) (hm : 1 ≤ m) (hj : j ≤ S.i₁) :
    j ≤ Nat.log 2 m := by
  rw [hs.i₁] at hj
  apply Nat.le_log_of_pow_le (by decide)
  have h : (2:ℝ)^j ≤ (m:ℝ) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans (horizon_size hm).1
  exact_mod_cast h

/-- A single late-stage test set with the antecedent supplied by
the previous history and with the current raw signs balanced. -/
def RawAt (N m i : ℕ) (jobs : ℕ → Finset (Need V))
    (P : Frame V I) (A : Tables V I) (w : History ℕ V) : Prop :=
  ∃ F : Finset (Finset V),
    raw jobs m (P.trace N (P.past A i) (before P.base i w))
      (P.available N (P.past A i) i (before P.base i w)) F ∧
    ∀ U ∈ F, StageRaw.Balanced U (w i)

/-- The list entries attached to a single start. The omission count
is used for the supply test and has no effect on membership in the
matrix tier. -/
structure Listed (S : Schedule Λ Q d k) (o m : ℕ) (x : Fin d) (s : Bool)
    (U : Aligned F words) (R : W → Prop) (J : L → ℕ)
    (B : ℕ → H → ℝ) (fallback : ℕ → ℝ)
    (D : Requests p m C) (jobs : ℕ → Finset (Need V)) (E : ℝ) (a : X) : Prop where
  witness : S.Witness o m x J words F a B
  omitted : ((words (F.base a)).omitted.card:ℝ) ≤ E * (m:ℝ)^(0.25:ℝ)
  request : Demand.records
    (U.block R J m k (S.tier x (words (F.base a)).matrix))
    (exponent B fallback m (S.tier x (words (F.base a)).matrix))
    (1-2*S.ρ) s m (Nat.log 2 m) ∈ D.U
  packet : S.supply x → ∀ j ≤ S.i₀, Need.records
    (U.block R J m k (.supplied (words (F.base a)).matrix))
    p C E (B m (words (F.base a)).matrix)
    (1-2*S.ρ) s m j (Nat.log 2 m) ∈ jobs m

namespace Listed

variable (h : S.Listed o m x s U R J B fallback D jobs E a)
include h

theorem bound (hs : S.Scales m (weight d)) (hm : 1 ≤ m)
    (hroom : 4780 * (m:ℝ)^(0.990:ℝ) ≤ (m:ℝ)^(0.992:ℝ)/2)
    (ht : ∀ j, 2^j ≤ m → j ∈ (P.fill A).program.stages) (hj : j < S.i₁)
    (hq : key.Q = modulus) (hi : Index P key) (hc : P.Coherent N)
    (hy : D.holds j (P.trace N A w)) :
    S.pref (P.fill A).program.stages (actual o P A w s S.ρ) x j ≤
      (2:ℝ)^S.prefixCap x j := by
  have hw := h.witness.reading U R
  exact hw.charged hs hm hroom ht hj hq U.distinct hi hc (h.witness.base fallback)
    (hy _ h.request (hs.stop hm hj.le))

theorem trigger (hs : S.Scales m (weight d)) (hmain : S.main)
    (ht : ∀ j, 2^j ≤ m → j ∈ (P.fill A).program.stages) (hj : j < S.i₁) (hj' : j ≤ S.i₀)
    (hi : Index P key) (hf : ∀ n, n < N → P.first n = J (key.slow n))
    (hsupply : S.supply x)
    (hclear : (P.fill A).program.Clear m (rectangle o d k) w)
    (hraw : RawAt N m S.test jobs P A w)
    (hfire : (2:ℝ)^(S.B x - S.u) <
      S.pref (P.fill A).program.stages (actual o P A w s S.ρ) x j) :
    Monitor.Balanced (fun l : Fin k => actual o P A w s S.ρ x l S.test)
      (univ \ S.omitted x) S.ρ S.v := by
  obtain ⟨_, hu, hb⟩ := hraw
  obtain ⟨hr, hpass⟩ := MonitorExp.Late.of_raw_trace jobs hu
    (h.packet hsupply j hj') hb hs.test.symm
  have hw := h.witness.supplied U R hsupply
  have he := MonitorExp.Late.available (E := E) U R J hr (active N P A w S.test)
    (hw.selected S.test) (hi.initial J hf _ a A w S.test) (by
      rw [F.root_read]
      exact h.omitted)
  exact hw.trigger hs hmain ht hj U.distinct hi (hi.coherent J hf)
    h.witness.bits hr he hclear hpass hfire

#print axioms bound
#print axioms trigger
end Listed

/-- The full deterministic monitor interface on the same history as
the random window expansion. All starts, including the ones omitted
later in that expansion, refer to these shared observations. -/
theorem Scales.monitored (hs : S.Scales m (weight d)) (hm : 1 ≤ m)
    (hroom : 4780 * (m:ℝ)^(0.990:ℝ) ≤ (m:ℝ)^(0.992:ℝ)/2)
    (ht : ∀ j, 2^j ≤ m → j ∈ (P.fill A).program.stages)
    (hq : key.Q = modulus) (hi : Index P key)
    (hf : ∀ n, n < N → P.first n = J (key.slow n))
    (hl : S.main → ∀ x, S.regular x → ∃ a, S.Listed o m x s U R J B fallback D jobs E a)
    (hclear : (P.fill A).program.Clear m (rectangle o d k) w)
    (hy : S.main → ∀ j < S.i₁, D.holds j (P.trace N A w))
    (hraw : S.main → RawAt N m S.test jobs P A w) :
    S.Monitored (P.fill A).program.stages (actual o P A w s S.ρ) := by
  constructor
  · intro hmain x hx j hj
    obtain ⟨_, h⟩ := hl hmain x hx
    exact h.bound hs hm hroom ht hj hq hi (hi.coherent J hf) (hy hmain j hj)
  · intro hmain x hx hp j hj hj'
    obtain ⟨_, h⟩ := hl hmain x hx
    exact h.trigger hs hmain ht hj hj' hi hf hp hclear (hraw hmain)

#print axioms Scales.monitored
end Schedule
end WindowMoment
