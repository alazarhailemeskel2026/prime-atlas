import WeightedPoset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Pi

/-!
# Finite statements for the pilot and transfer

The transfer uses a finite probability space and tests a finite box of
integer ranks. The pilot law is invariant under integer translations.
At a fixed box size a sufficiently long experiment, periodically extended
and given a uniform random origin, can supply such a law. No test is
required on progressions extending beyond the box.

The two functions in Params recording the constants in the failure bounds
are independent of the box, word length and particular experiment. Each
may vary with the decay exponent. The transfer constant is chosen after
these functions, as well as the other pilot parameters, have been fixed.

Construction and Transfer are mathematical hypotheses. The separate
Experiments hypothesis describes the finite interval input before the
choice of a random origin. All expectations in these statements are
finite sums.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotTransfer

abbrev Profile := ℤ → ℝ
abbrev Word (N : ℕ) := Fin N → Bool

/-- A finite distribution on probability profiles. Distinct outcomes
may yield the same profile. Only the indicated finite support is used. -/
structure Pilot where
  Ω : Type
  support : Finset Ω
  weight : Ω → ℝ
  profile : Ω → Profile
  nonneg : ∀ ω ∈ support, 0 ≤ weight ω
  total : ∑ ω ∈ support, weight ω = 1

def Pilot.expect (X : Pilot) (f : Profile → ℝ) : ℝ :=
  ∑ ω ∈ X.support, X.weight ω * f (X.profile ω)

def Pilot.prob (X : Pilot) (E : Profile → Prop) : ℝ :=
  X.expect fun P => if E P then 1 else 0

def translate (s : ℤ) (P : Profile) : Profile := fun x => P (s + x)

/-- Exact stationarity of the finite law, stated for every observable. -/
def Pilot.Stationary (X : Pilot) : Prop :=
  ∀ (s : ℤ) (f : Profile → ℝ), X.expect (fun P => f (translate s P)) = X.expect f

/-- Integer decay exponents suffice since they are cofinal among positive
real exponents. No growth bound or uniformity in this exponent is imposed. -/
structure Params where
  p : ℝ
  c0 : ℝ
  c1 : ℝ
  longConst : ℕ → ℝ
  windowConst : ℕ → ℝ
  p_pos : 0 < p
  p_half : p < 1 / 2
  c0_min : 1 ≤ c0
  c1_min : 1 ≤ c1
  long_nonneg : ∀ a, 0 ≤ longConst a
  window_nonneg : ∀ a, 0 ≤ windowConst a

def InRange (θ : Params) (X : Pilot) : Prop :=
  ∀ ω ∈ X.support, ∀ x, θ.p ≤ X.profile ω x ∧ X.profile ω x ≤ 1 - θ.p

def TwoValued (θ : Params) (X : Pilot) : Prop :=
  ∀ ω ∈ X.support, ∀ x, X.profile ω x = θ.p ∨ X.profile ω x = 1 - θ.p

/-- Only positions in [0,N) of an interval experiment will be used. -/
def TwoValuedOn (θ : Params) (N : ℕ) (X : Pilot) : Prop :=
  ∀ ω ∈ X.support, ∀ x : ℤ, 0 ≤ x → x < N →
    X.profile ω x = θ.p ∨ X.profile ω x = 1 - θ.p

/-- The positive color is true. For the other color use its complement. -/
def colorProb (b : Bool) (p : ℝ) : ℝ := if b then p else 1 - p

def cutoff (ε : ℝ) (θ : Params) (d : ℕ) : ℝ :=
  ε * Real.logb 2 (2 * d) + θ.c0

def Long (ε : ℝ) (θ : Params) (d k : ℕ) : Prop :=
  0 < d ∧ 0 < k ∧ cutoff ε θ d ≤ k

def Short (ε : ℝ) (θ : Params) (d k : ℕ) : Prop :=
  0 < d ∧ 0 < k ∧ (k : ℝ) < cutoff ε θ d

/-- The number of integer sites from the first term through the last. -/
def apSpan (d k : ℕ) : ℕ := (k - 1) * d + 1

/-- Exactly d consecutive starts together with their k-term progressions
use the interval of length k*d. -/
def windowSpan (d k : ℕ) : ℕ := k * d

/-- A test starting at x and using span consecutive sites fits in [-R,R]. -/
def Fits (R : ℕ) (x : ℤ) (span : ℕ) : Prop :=
  -(R : ℤ) ≤ x ∧ x + span ≤ (R : ℤ) + 1

def ap (b : Bool) (d k : ℕ) (x : ℤ) (P : Profile) : ℝ :=
  ∏ j ∈ range k, colorProb b (P (x + ↑(j * d)))

def window (b : Bool) (d k : ℕ) (x : ℤ) (P : Profile) : ℝ :=
  ∑ i ∈ range d, ap b d k (x + i) P

def longFailure (A : ℝ) (b : Bool) (d k : ℕ) (x : ℤ) (P : Profile) : Prop :=
  (2 : ℝ) ^ (-(A * k)) < ap b d k x P

def windowFailure (θ : Params) (b : Bool) (d k : ℕ) (x : ℤ) (P : Profile) : Prop :=
  θ.c1 * d / (2 : ℝ) ^ k < window b d k x P

/-- One-color pilot estimates with denominators cleared. Every event
has its own probability bound. No simultaneous good event is required. -/
structure Tests (ε A : ℝ) (θ : Params) (R : ℕ) (b : Bool) (X : Pilot) : Prop where
  long : ∀ (x : ℤ) (d k : ℕ), Long ε θ d k → Fits R x (apSpan d k) →
    ∀ a : ℕ, 0 < a →
      (2 : ℝ) ^ (a * k) * X.prob (longFailure A b d k x) ≤ θ.longConst a
  short : ∀ (x : ℤ) (d k : ℕ), Short ε θ d k → Fits R x (windowSpan d k) →
    ∀ a : ℕ, 0 < a →
      (d : ℝ) ^ a * X.prob (windowFailure θ b d k x) ≤ θ.windowConst a

/-! ## Maximum over weighted ideal lattices -/

/-- The carrier may be empty. All ideal sizes count ideals individually,
including those of equal rank. -/
structure Candidate where
  carrier : Type
  [order : PartialOrder carrier]
  [finite : Fintype carrier]
  weight : carrier → ℕ
  positive : ∀ u, 0 < weight u
  shift : ℤ

attribute [instance] Candidate.order Candidate.finite

def Candidate.size (C : Candidate) : ℕ := (WeightedPoset.ideals C.carrier).card

def Candidate.rank (C : Candidate) : Finset C.carrier → ℤ :=
  WeightedPoset.rank C.shift C.weight

/-- All ranks lie in [l,l+N) and are available. -/
def Candidate.Admissible (C : Candidate) (l : ℤ) (N : ℕ) (available : ℤ → Prop) : Prop :=
  ∀ I ∈ WeightedPoset.ideals C.carrier,
    l ≤ C.rank I ∧ C.rank I < l + N ∧ available (C.rank I)

/-- The finite set of attainable sizes. The range bound follows from
the extreme ranks and positivity, as proved in PilotTransferIdeals. -/
def attainable (l : ℤ) (N : ℕ) (available : ℤ → Prop) : Finset ℕ :=
  (range (2 ^ N + 1)).filter fun m =>
    ∃ C : Candidate, C.Admissible l N available ∧ C.size = m

/-- The maximum is taken after observing the signs, with zero as the
value if there is no available candidate. -/
def idealMax (l : ℤ) (N : ℕ) (available : ℤ → Prop) : ℕ :=
  (attainable l N available).sup id

/-- Eligibility in a mask of integer translates. -/
def masked (T : Finset ℤ) (b : Bool) (w : ℤ → Bool) (x : ℤ) : Prop :=
  ∀ t ∈ T, w (x + t) = b

def maskMax (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool) (w : ℤ → Bool) : ℕ :=
  idealMax l N (masked T b w)

/-- The default outside the finite word is irrelevant to the singleton
mask on [0,N). -/
def read {N : ℕ} (w : Word N) (x : ℤ) : Bool :=
  if h : 0 ≤ x ∧ x < N then w ⟨x.toNat, by omega⟩ else false

def wordMax {N : ℕ} (b : Bool) (w : Word N) : ℕ :=
  maskMax {0} 0 N b (read w)

/-! ## Conditional signs and the two finite hypotheses -/

/-- Given P the final signs are independent Bernoulli draws. -/
def wordWeight {N : ℕ} (P : Profile) (w : Word N) : ℝ :=
  ∏ i : Fin N, colorProb (w i) (P i.val)

def wordMean {N : ℕ} (P : Profile) (f : Word N → ℝ) : ℝ :=
  ∑ w : Word N, wordWeight P w * f w

def jointMean {N : ℕ} (X : Pilot) (f : Word N → ℝ) : ℝ :=
  X.expect fun P => wordMean P f

def expectedMax (X : Pilot) (b : Bool) (N : ℕ) : ℝ :=
  jointMean X (fun w : Word N => (wordMax b w : ℝ))

/-- The transfer may request arbitrary finite padding for a prescribed
word length. Its constant K is uniform in n, the law and the color.
The entire pair of decay-constant functions is part of θ. -/
def TransferAt (ε A : ℝ) (θ : Params) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∃ R ≥ n, ∀ (X : Pilot) (b : Bool),
    X.Stationary → InRange θ X → Tests ε A θ R b X →
    expectedMax X b (n + 1) ≤ K * ((n : ℝ) + 1)

def Transfer : Prop :=
  ∃ ε₀ A₀ : ℝ, 0 < ε₀ ∧ ∀ ε A : ℝ, 0 < ε → ε < ε₀ → A₀ < A →
    ∀ θ : Params, TransferAt ε A θ

/-- A single pilot works for both targets in the chosen box. -/
def ConstructionAt (ε A : ℝ) (θ : Params) : Prop :=
  ∀ R : ℕ, ∃ X : Pilot, X.Stationary ∧ TwoValued θ X ∧ ∀ b, Tests ε A θ R b X

def Construction : Prop :=
  ∀ ε A : ℝ, 0 < ε → ε < 1 → 100 < A →
    ∃ θ : Params, ConstructionAt ε A θ

/-! ## Finite experiments before taking a random origin -/

/-- Average over starts inside the interval, charging zero for progressions
that would run past its right end. The denominator is the entire length. -/
def startMean (X : Pilot) (N span : ℕ) (E : ℤ → Profile → Prop) : ℝ :=
  (∑ x ∈ range N, if x + span ≤ N then X.prob (E x) else 0) / N

/-- An upper limit estimate, with no prescribed convergence rate. -/
def UpperLimit (f : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N ≥ N₀, f N ≤ C + δ

/-- Bounds for every fixed test on one sequence of growing experiments.
The threshold in each upper limit may depend on b, d, k, a and δ. -/
structure ExperimentBounds (ε A : ℝ) (θ : Params) (X : ℕ → Pilot) : Prop where
  values : ∀ N, TwoValuedOn θ N (X N)
  long : ∀ (b : Bool) (d k : ℕ), Long ε θ d k → ∀ a : ℕ, 0 < a →
    UpperLimit (fun N => (2 : ℝ) ^ (a * k) *
      startMean (X N) N (apSpan d k) (longFailure A b d k)) (θ.longConst a)
  short : ∀ (b : Bool) (d k : ℕ), Short ε θ d k → ∀ a : ℕ, 0 < a →
    UpperLimit (fun N => (d : ℝ) ^ a *
      startMean (X N) N (windowSpan d k) (windowFailure θ b d k)) (θ.windowConst a)

def Experiments : Prop :=
  ∀ ε A : ℝ, 0 < ε → ε < 1 → 100 < A →
    ∃ (θ : Params) (X : ℕ → Pilot), ExperimentBounds ε A θ X

#print axioms idealMax
#print axioms Transfer
#print axioms Construction
#print axioms Experiments

end PilotTransfer
