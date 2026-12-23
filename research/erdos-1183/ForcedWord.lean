import ForcedWordIncidence
import ForcedWordPilot
import Mathlib.Algebra.Group.Fin.Basic
import ForcedWordOrdinary
import ForcedWordWindow

/-!
# Choice of parameters and construction of the finite pilots
-/

set_option autoImplicit false
noncomputable section

section

/-!
## Choosing the alphabet and scale constants

Fix the length coefficients, incidence exponent and desired product
exponent first. Choose a cyclic alphabet of size n+2, a multiplier B,
a rounding shift and a low pilot value q, all before the initial scale.
Every sufficiently large initial scale then satisfies the deterministic
and numerical calibration conditions. The geometric incidence estimates
are separate hypotheses at those scales.
-/

open Finset Real Filter
open LocalDeletion.Marker.Scale (dominate dominate_const damp step)
open scoped Classical

namespace ForcedWord
open Mixture

/-- The finite cyclic alphabet of order n+2. -/
abbrev Alphabet (n : ℕ) := Fin (n+2)

def unit (n : ℕ) : Alphabet n := ⟨1, by omega⟩

theorem unit_ne (n : ℕ) : unit n ≠ 0 := by
  intro h
  have he := congrArg Fin.val h
  change 1 = 0 at he
  omega

theorem choose_q {p A : ℝ} (hp : 0 < p) (hp' : p < 1/2) (hA : 0 < A) :
    ∃ q : ℝ, q < p ∧ Strong p q A := by
  let T := max (1 - log p) (1 + 10*A*log 2 / (p^2 / 4096))
  have ht : 1 - log p ≤ T := le_max_left _ _
  have hq : exp (-T) < p := by
    exact (exp_lt_exp.mpr (by linarith : -T < log p)).trans_eq (exp_log hp)
  refine ⟨exp (-T), hq, exp_pos _, hq.trans hp', hA, ?_⟩
  have he : 10*A*log 2 / (p^2 / 4096) < T :=
    lt_of_lt_of_le (by linarith : 10*A*log 2 / (p^2 / 4096) <
      1 + 10*A*log 2 / (p^2 / 4096)) (le_max_right _ _)
  rw [Real.logb, one_div, Real.log_inv, log_exp, neg_neg, ← mul_div_assoc,
    lt_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)), mul_comm (p^2 / 4096)]
  exact (div_lt_iff₀ (by positivity)).mp he

theorem choose_alphabet (t : ℝ) :
    ∃ n : ℕ, rate (Alphabet n) < 1/2^100 ∧ exp t * (4 * rate (Alphabet n)) ≤ 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((2:ℝ)^100) (4 * exp t))
  have h₁ : (2:ℝ)^100 < (n:ℝ)+2 := by linarith [(le_max_left _ _).trans_lt hn]
  have h₂ : 4 * exp t ≤ (n:ℝ)+2 := by linarith [(le_max_right _ _).trans_lt hn]
  have he : rate (Alphabet n) = 1 / ((n:ℝ)+2) := by
    simp only [rate, Alphabet, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
  refine ⟨n, ?_, ?_⟩
  · rw [he]
    exact one_div_lt_one_div_of_lt (by positivity) h₁
  · rw [he, ← mul_assoc, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    linarith

theorem choose_multiplier {p C : ℝ} (hp : 0 < p) :
    ∃ B : ℕ, 1 < B ∧ rise C ≤ cs p * B := by
  have hc : 0 < cs p := by unfold cs; positivity
  obtain ⟨B,hB⟩ := exists_nat_gt (max 1 (rise C / cs p))
  have h₁ := (le_max_left _ _).trans_lt hB
  have h₂ := (le_max_right _ _).trans_lt hB
  refine ⟨B, by exact_mod_cast h₁, ?_⟩
  exact ((div_lt_iff₀ hc).mp h₂).le.trans_eq (mul_comm _ _)

structure Plan (lower α C A : ℝ) where
  n : ℕ
  B : ℕ
  shift : ℕ
  t : ℝ
  q : ℝ
  lower_pos : 0 < lower
  lower_le : lower ≤ α / 2
  α_le : α ≤ 1/2
  C_nonneg : 0 ≤ C
  t_pos : 0 < t
  t_cost : 2 * rise C ≤ (t*δ/8 - log 2) * lower
  tiny : rate (Alphabet n) < 1/2^100
  tilt : exp t * (4 * rate (Alphabet n)) ≤ 1
  B_large : 1 < B
  fixed : rise C ≤ cs (rate (Alphabet n)) * B
  shift_large : 8 * B + 4 < 2^shift
  q_lt : q < rate (Alphabet n)
  strong : Strong (rate (Alphabet n)) q A

variable {lower α C A : ℝ}

theorem choose_plan (hl : 0 < lower) (ha : lower ≤ α / 2) (ha' : α ≤ 1/2)
    (hc : 0 ≤ C) (hA : 0 < A) : Nonempty (Plan lower α C A) := by
  let t := (2 * rise C / lower + log 2) * 8 / δ
  have hδ : 0 < δ := by norm_num [δ]
  have ht : 0 < t := by
    have hr : 0 < rise C := by unfold rise; linarith
    have h₂ : 0 < log 2 := log_pos (by norm_num)
    unfold t
    positivity
  have hcost : (t * δ / 8 - log 2) * lower = 2 * rise C := by
    unfold t
    rw [div_mul_cancel₀ _ hδ.ne', mul_div_cancel_right₀ _ (by norm_num : (8:ℝ) ≠ 0),
      add_sub_cancel_right, div_mul_cancel₀ _ hl.ne']
  obtain ⟨n,hn,htilt⟩ := choose_alphabet t
  obtain ⟨B,hB,hfix⟩ := choose_multiplier (C := C) (rate_pos (Alphabet n))
  obtain ⟨q,hq,hstrong⟩ := choose_q (rate_pos (Alphabet n)) (hn.trans (by norm_num)) hA
  exact ⟨⟨n,B,8*B+4,t,q,hl,ha,ha',hc,ht,hcost.ge,hn,htilt,hB,hfix,
    Nat.lt_two_pow_self,hq,hstrong⟩⟩

theorem edge_eventually (shift : ℕ) :
    ∀ᶠ j : ℕ in atTop, (edge shift j : ℝ) ≤ (j:ℝ) ^ (1001/1000:ℝ) := by
  have h := dominate (by norm_num : (1:ℝ) < 1001/1000) 3 zero_lt_one
  filter_upwards [eventually_ge_atTop shift,
      tendsto_natCast_atTop_atTop.eventually h] with j hj he
  have hc : Nat.clog 2 j ≤ j :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have hv : edge shift j ≤ 3*j := by unfold edge; omega
  have hv' : (edge shift j : ℝ) ≤ 3*(j:ℝ) := by exact_mod_cast hv
  rw [Real.rpow_one, one_mul] at he
  exact hv'.trans he

namespace Plan

variable (u : Plan lower α C A)

def p := rate (Alphabet u.n)
def r := cs u.p * lower / 2

theorem p_pos : 0 < u.p := rate_pos _
theorem cs_pos : 0 < cs u.p := by unfold cs; have := u.p_pos; positivity
theorem r_pos : 0 < u.r := div_pos (mul_pos u.cs_pos u.lower_pos) (by norm_num)

/-- All size and summability requirements are uniform over intervals. -/
theorem cutoff :
    ∃ M : ℕ, ∀ m₀ ≥ M, ∀ retained : ℕ → Prop, ∃ c : Config,
      c.lower = lower ∧ c.α = α ∧ c.B = u.B ∧ c.shift = u.shift ∧ c.start = m₀ ∧
      c.retained = retained ∧ Prepared c C u.p u.t ∧ Late c u.p := by
  have ha : 0 < α := by linarith [u.lower_pos, u.lower_le]
  have hr : 0 < u.r / 32 := div_pos u.r_pos (by norm_num)
  have hτ : 0 < τ u.p / 3 := div_pos (div_pos u.cs_pos (by norm_num)) (by norm_num)
  have h₁ := dominate_const (by norm_num : (0:ℝ) < 1) 2 ha
  have h₂ := dominate_const (by norm_num : (0:ℝ) < 1) (32 * (1 + log (1/u.p))) u.r_pos
  have h₃ := dominate (by norm_num : (1/2:ℝ) < 1) 1 hr
  have h₄ := damp (by norm_num : (0:ℝ) < 1/2) zero_le_one hτ
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((eventually_ge_atTop (2:ℕ)).and
    ((edge_eventually u.shift).and (tendsto_natCast_atTop_atTop.eventually
      (h₁.and (h₂.and (h₃.and h₄))))))
  refine ⟨M, ?_⟩
  intro m₀ hm retained
  have h := hM m₀ hm
  have hs : 1 < m₀ := h.1
  have hfloor : 2 ≤ α*m₀ := by simpa only [Real.rpow_one] using h.2.2.1
  let c : Config := ⟨lower,α,u.B,m₀,u.shift,u.lower_pos,u.lower_le,u.α_le,u.B_large,hs,hfloor,
    by have := u.shift_large; omega, fun j hj => (hM j (hm.trans hj)).2.1,retained⟩
  refine ⟨c,rfl,rfl,rfl,rfl,rfl,rfl,⟨u.C_nonneg,u.p_pos,u.tiny,u.t_pos,u.tilt,u.t_cost,u.fixed,?_⟩,
    ⟨?_,?_⟩⟩
  · change 32 * (1 + log (1/u.p)) ≤ u.r * m₀
    simpa only [Real.rpow_one] using h.2.2.2.1
  · intro j hj
    change (j:ℝ) ^ (1/2:ℝ) ≤ u.r / 32 * j
    simpa only [one_mul, Real.rpow_one] using (hM j (hm.trans hj)).2.2.2.2.1
  · exact fun j hj => (hM j (hm.trans hj)).2.2.2.2.2

end Plan

#print axioms choose_q
#print axioms choose_plan
#print axioms Plan.cutoff

end ForcedWord

end

section

/-!
## Sentinel construction and interface to the finite pilot tests

Starting from the numerical choices, enlarged-letter geometry and a
stage tail on arrays, this module constructs a single independent
sentinel sample for every finite interval. It proves the three tests,
both marginals, separated projections, and the pointwise long estimates
for both target signs. It also gives the full window estimates outside
3 ≤ k < 2t. To obtain ExperimentBounds one supplies the local moment
proofs for ordinary windows in this last range. The upper limiting
density of remote windows follows by counting dyadic boundaries.

The inputs about enlarged letters are Multiplicity, Counts and Classes.
The stage input is ArrayTail. These refer only to fixed labels and
realized stage histories, before drawing sentinels. No probability law
on successful sentinels is an input.
-/

open Finset PilotTransfer WindowMoment
open scoped Classical

namespace ForcedWord
open Mixture

/-- All constants are shared by the finite intervals. -/
structure Ready (c : Config) (n : ℕ) (C β t ε A : ℝ) (θ : Params) : Prop where
  prepared : Prepared c C (rate (Alphabet n)) t
  late : Late c (rate (Alphabet n))
  low : θ.p < rate (Alphabet n)
  strong : Strong (rate (Alphabet n)) θ.p A
  A_le : 1 ≤ A
  cutoffs : Cutoffs c ε θ
  decay : Decay c β θ.longConst
  room : WindowRoom c ε θ
  budget : WindowBudget θ

variable {c : Config} {n N : ℕ} {C β t ε A q : ℝ} {θ : Params}

/-- Increase the short-window constants freely to accommodate the
remaining window argument. This does not change q or the long cutoff. -/
theorem params_exist (R : Prepared c C (rate (Alphabet n)) t) (late : Late c (rate (Alphabet n)))
    (hl : q < rate (Alphabet n)) (hq : Strong (rate (Alphabet n)) q A)
    (hA : 1 ≤ A) (he : 2*c.α ≤ ε) (hβ : 0 < β) (M : ℝ) (W : ℕ → ℝ) :
    ∃ θ : Params, Ready c n C β t ε A θ ∧ θ.p = q ∧ M ≤ θ.c1 ∧ ∀ a, W a ≤ θ.windowConst a := by
  obtain ⟨K, hK⟩ := decay_exists c hβ
  let c₀ := max 1 (c.C₀:ℝ)
  let c₁ := max ((2:ℝ) ^ (ε*c.start + c₀)) (max 4 M)
  have hf : (4:ℝ) ≤ c₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hw (a : ℕ) : K a ≤ max (K a + Remote.supplement a) (W a) :=
    (le_add_of_nonneg_right (Remote.supplement_nonneg a)).trans (le_max_left _ _)
  let θ : Params :=
    ⟨q,c₀,c₁,K,(fun a => max (K a + Remote.supplement a) (W a)),hq.q_pos,hq.q_half,
      le_max_left _ _,by linarith,hK.nonneg,fun a => (hK.nonneg a).trans (hw a)⟩
  exact ⟨θ,⟨R,late,hl,hq,hA,⟨he,le_max_right _ _⟩,hK,
    ⟨le_max_left _ _,hf,hw⟩,fun _ => le_max_left _ _⟩,rfl,
    (le_max_right _ _).trans (le_max_right _ _),fun _ => le_max_right _ _⟩

/-- c, the alphabet and q are fixed before the stage tail rate and
the auxiliary constants for the window estimates are specified. -/
theorem parameters {lower α : ℝ} (hl : 0 < lower) (ha : lower ≤ α/2) (ha' : α ≤ 1/2)
    (hC : 0 ≤ C) (hε : 2*α ≤ ε) (hA : 1 ≤ A) :
    ∃ u : Plan lower α C A, ∃ M : ℕ, ∀ m₀ ≥ M, ∀ retained : ℕ → Prop, ∃ c : Config,
      c.lower = lower ∧ c.α = α ∧ c.B = u.B ∧ c.shift = u.shift ∧ c.start = m₀ ∧
      c.retained = retained ∧ LengthRoom c u.p ∧
      ∀ β : ℝ, 0 < β → ∀ H : ℝ, ∀ W : ℕ → ℝ, ∃ θ : Params,
        Ready c u.n C β u.t ε A θ ∧ θ.p = u.q ∧ H ≤ θ.c1 ∧ ∀ a, W a ≤ θ.windowConst a := by
  obtain ⟨u⟩ := choose_plan hl ha ha' hC (zero_lt_one.trans_le hA)
  obtain ⟨M,hM⟩ := u.cutoff
  obtain ⟨M',hM'⟩ := length_cutoff u.r_pos
  refine ⟨u,max M M',?_⟩
  intro m₀ hm retained
  obtain ⟨c,h₁,h₂,h₃,h₄,h₅,h₆,R,hL⟩ := hM m₀ ((le_max_left _ _).trans hm) retained
  have hroom : LengthRoom c u.p := by
    intro j hj
    rw [slope, h₁]
    rw [h₅] at hj
    exact hM' j (((le_max_right _ _).trans hm).trans hj)
  refine ⟨c,h₁,h₂,h₃,h₄,h₅,h₆,hroom,?_⟩
  intro β hb H W
  exact params_exist R hL u.q_lt u.strong hA (by rw [h₂]; exact hε) hb H W

/-- A finite experiment can use any finite set of enlarged labels and
any finite support of stage histories. The label types and histories
may depend on the interval size. -/
structure Input (c : Config) (n : ℕ) (C β : ℝ) (N : ℕ) where
  V : Type
  [finite : Fintype V]
  L : Type
  D : Type
  Ω : Type
  slow : ℕ → L
  label : ℕ → V
  cl : ℕ → V → D
  stages : Law Ω
  signs : Ω → Sign
  mult : Multiplicity c N label
  counts : Counts c N slow label C (rate (Alphabet n))
  classes : Classes c N label cl
  tail : ArrayTail c N slow stages signs β

attribute [instance] Input.finite

namespace Input

variable (E : Input c n C β N)

abbrev Outcomes := E.V → Alphabet n

def ValidLaw (ν : Law E.Outcomes) : Prop :=
  Supports c N E.slow (rate (Alphabet n)) ν (effects (unit n) E.label) ∧
  Calibrated c (rate (Alphabet n)) E.cl ν (symbols (unit n))

def sample (ν : Law E.Outcomes) (q : ℝ) : Pilot :=
  pilot E.stages ν E.signs (effects (unit n) E.label) q

/-- A short-window moment proof on the finite experiment. This can use
the support tests, marginals and projections of any calibrated law. -/
def Windows (θ : Params) : Prop :=
  ∀ ν, E.ValidLaw ν → ∀ (b : Bool) (m d k : ℕ), c.start ≤ m → AtScale m d →
    3 ≤ k → k < 2*c.t m → ∀ x ∈ range N, x + windowSpan d k ≤ N →
      (∀ i < d, c.ordinary m (x+i) d k) →
      Nonempty (LocalWindow θ (E.sample ν θ.p) b m x d k (exception β m))

theorem valid_exists (h : Ready c n C β t ε A θ) : ∃ ν, E.ValidLaw ν :=
  law_exists h.prepared h.late E.mult E.counts E.classes (unit_ne n)

theorem marginal {ν : Law E.Outcomes} (hv : E.ValidLaw ν) (q : ℝ) (x : ℤ) (b : Bool) :
    rate (Alphabet n) ≤ (E.sample ν q).prob (fun P => P x = high q b) :=
  hv.2.marginal E.stages E.signs E.label q x b

theorem finite_bounds (h : Ready c n C β t ε A θ) {ν : Law E.Outcomes} (hv : E.ValidLaw ν) :
    FiniteBounds c ε A θ N (E.sample ν θ.p) :=
  E.tail.finite hv.1 h.prepared.p_sq h.strong h.A_le h.cutoffs h.decay

end Input

/-- Assemble the sequence of pilots before applying the remaining
short-window estimates. Each law can use the same q and constants. -/
theorem build (h : Ready c n C β t ε A θ) (E : ∀ N, Input c n C β N) :
    ∃ ν : ∀ N, Law (E N).Outcomes, (∀ N, (E N).ValidLaw (ν N)) ∧
      (∀ N, FiniteBounds c ε A θ N ((E N).sample (ν N) θ.p)) ∧
      (∀ (b : Bool) (d k : ℕ), Long ε θ d k → ∀ a : ℕ, 0 < a →
        UpperLimit (fun N => (2:ℝ) ^ (a*k) *
          startMean ((E N).sample (ν N) θ.p) N (apSpan d k) (longFailure A b d k))
          (θ.longConst a)) ∧
      (Remaining c θ (fun N => (E N).sample (ν N) θ.p) →
        ExperimentBounds ε A θ (fun N => (E N).sample (ν N) θ.p)) := by
  choose ν hv using fun N => (E N).valid_exists h
  have hf := fun N => (E N).finite_bounds h (hv N)
  exact ⟨ν,hv,hf,long_limit _ (fun N _ _ _ => (hf N).long),finish h.cutoffs h.room hf⟩

/-- The two tests on a single sequence. Apart from the finite input
data, only the ordinary short-window moment witnesses are needed. -/
theorem build_ordinary (h : Ready c n C β t ε A θ) (E : ∀ N, Input c n C β N)
    (hw : ∀ N, (E N).Windows θ) :
    ∃ X, ExperimentBounds ε A θ X := by
  obtain ⟨ν,hv,hf,_,_⟩ := build h E
  refine ⟨fun N => (E N).sample (ν N) θ.p, finish_ordinary h.cutoffs h.room
    h.decay h.budget hf ?_⟩
  intro b m d k hm hd hk ht N
  exact hw N (ν N) (hv N) b m d k hm hd hk ht

/-- The inputs that remain for the interval construction. Geometry and
stage constants may dictate an arbitrarily large initial scale. The
stage-tail rate and the level required by the window proof can then
depend on this scale, but are uniform over the interval lengths N. -/
def Supply (ε A : ℝ) : Prop :=
  ∃ lower α C : ℝ, 0 < lower ∧ lower ≤ α/2 ∧ α ≤ 1/2 ∧ 0 ≤ C ∧ 2*α ≤ ε ∧
    ∀ u : Plan lower α C A, ∀ M : ℕ, ∃ m₀ ≥ M, ∃ retained : ℕ → Prop,
      ∀ c : Config, c.lower = lower → c.α = α → c.B = u.B → c.shift = u.shift →
        c.start = m₀ → c.retained = retained → LengthRoom c u.p →
        ∃ β H : ℝ, 0 < β ∧ ∃ E : ∀ N, Input c u.n C β N,
          ∀ θ : Params, θ.p = u.q → H ≤ θ.c1 → ∀ N, (E N).Windows θ

theorem Supply.bounds (h : Supply ε A) (hA : 1 ≤ A) :
    ∃ (θ : Params) (X : ℕ → Pilot), ExperimentBounds ε A θ X := by
  obtain ⟨lower,α,C,hl,ha,ha',hC,hε,h⟩ := h
  obtain ⟨u,M,hM⟩ := parameters hl ha ha' hC hε hA
  obtain ⟨m₀,hm,retained,hr⟩ := h u M
  obtain ⟨c,h₁,h₂,h₃,h₄,h₅,h₆,hL,hc⟩ := hM m₀ hm retained
  obtain ⟨β,H,hβ,E,hE⟩ := hr c h₁ h₂ h₃ h₄ h₅ h₆ hL
  obtain ⟨θ,hθ,hq,hH,_⟩ := hc β hβ H (fun _ => 0)
  exact ⟨θ, build_ordinary hθ E (hE θ hq hH)⟩

theorem experiments (h : ∀ ε A : ℝ, 0 < ε → ε < 1 → 100 < A → Supply ε A) :
    PilotTransfer.Experiments := by
  intro ε A hε hε' hA
  exact (h ε A hε hε' hA).bounds (by linarith)

#print axioms parameters
#print axioms Input.valid_exists
#print axioms Input.marginal
#print axioms Input.finite_bounds
#print axioms build
#print axioms build_ordinary
#print axioms Supply.bounds
#print axioms experiments

end ForcedWord

end
