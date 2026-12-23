import WindowMomentRoute
import WindowMomentMonitor

/-!
# The deterministic stage masks and charges

Each route assigns fixed stage sets and position sets to the two
Boolean branches. The forward branch retains the full selected tail.
The second branch is empty except in the supplied-marker case, where
it omits exactly the test stage. No data of the sampling law enter
the choice of a route, the masks or the prices.

For every regular word the replacement inequality uses the one-lock
property, the lower bound on the projected means and the realized
individual and late-test estimates. Both possible trigger outcomes
are covered by the same two predetermined branches.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

namespace Schedule
variable {V Q : Type} {d k t : ℕ} (S : Schedule V Q d k)

open Branch

def tail (T : Finset ℕ) (j : ℕ) : Finset ℕ :=
  T.filter fun r => j < r

theorem tail_subset (T : Finset ℕ) (j : ℕ) : tail T j ⊆ T := filter_subset _ _

theorem early_eq (T : Finset ℕ) (j : ℕ) :
    T \ tail T j = T.filter fun r => r ≤ j := by
  ext r
  by_cases hr : r ∈ T <;> simp [tail, hr]

def Route.keep : Route → Prop
  | .skip | .drop => False
  | _ => True

def stages (T : Finset ℕ) : Route → Bool → Finset ℕ
  | .skip, _ | .drop, _ => ∅
  | .direct, a => if a then T else ∅
  | .late j, a | .scarce j, a => if a then tail T j else ∅
  | .tested j, a => if a then tail T j else (tail T j).erase S.test

def kept (p : Draw t (Fin d)) (i : Fin t) : Route → Finset (Fin k)
  | .skip | .drop => ∅
  | .direct => univ \ S.hits p i 0
  | .late j | .scarce j | .tested j =>
    (univ \ S.omitted (p i)) \ S.hits p i (j + 1)

/-- A single branch pays for the sentinel multiplicity, the omitted
positions, its early gain bound and at most two later marks. -/
def charge (x : Fin d) (n : ℕ) (a : ℝ) : ℝ :=
  S.ρ⁻¹ ^ n * (2 ^ (S.omitted x).card * 2 ^ a * 4)

def bill (x : Fin d) (n : ℕ) : Route → Bool → ℝ
  | .skip, _ => 0
  | .drop, a => if a then 2 ^ k else 0
  | .direct, a => if a then 4 * S.ρ⁻¹ ^ n else 0
  | .late j, a => if a then S.charge x n (S.late x j) else 0
  | .scarce _, a => if a then S.charge x n (S.B x - S.poor) else 0
  | .tested _, a =>
    if a then S.charge x n (S.B x - S.u) else S.charge x n (S.B x - S.v / 2)

theorem bill_nonneg (x : Fin d) (n : ℕ) (r : Route) (a : Bool) :
    0 ≤ S.bill x n r a := by
  have hp := S.positive
  cases r <;> cases a <;> simp only [bill, Bool.false_eq_true, ↓reduceIte, charge] <;>
    positivity

def scalar (p : Draw t (Fin d)) (i : Fin t) (a : Bool) : ℝ :=
  S.bill (p i) (S.h p i) (S.route p i) a

def retain (T : Finset ℕ) (p : Draw t (Fin d)) (i : Fin t)
    (a : Bool) (j : ℕ) : Finset (Fin k) :=
  if j ∈ S.stages T (S.route p i) a then S.kept p i (S.route p i) else ∅

variable {Ω H K : Type}

/-- The complete expansion with all stage and sentinel observations
passed through unchanged. -/
def plan (t : ℕ) (T : Finset ℕ) (message : ℕ → Ω → H) (terminal : Ω → K)
    (f : ℕ → Fin d → Fin k → Ω → ℝ) :
    Plan Ω ℕ Bool H K V Q d k t where
  message := message
  terminal := terminal
  upper := S.upper
  label := S.label
  factor := f
  keep p i := (S.route p i).keep
  retain := S.retain T
  scalar := S.scalar
  nonneg p i a := S.bill_nonneg (p i) (S.h p i) (S.route p i) a

theorem prior {p q : Draw t (Fin d)} {i : Fin t} (he : ∀ r, r ≤ i → p r = q r) :
    S.scalar p i = S.scalar q i := by
  funext a
  simp only [scalar, S.route_congr he, S.h_congr he, he i le_rfl]

theorem mask_prior {p q : Draw t (Fin d)} {i : Fin t} (he : ∀ r, r ≤ i → p r = q r)
    (T : Finset ℕ) : S.retain T p i = S.retain T q i := by
  funext a j
  have heq : S.kept p i = S.kept q i := by
    funext r
    cases r <;> simp only [kept, he i le_rfl, S.hits_congr he]
  simp only [retain, S.route_congr he, heq]

theorem skip_of_not_regular {p : Draw t (Fin d)} {i : Fin t}
    (hr : ¬ S.regular (p i)) : S.route p i = .skip := by
  simp [route, hr]

theorem upper_distinct (hg : S.Geometry) (p : Draw t (Fin d)) (i : Fin t)
    (hk : (S.route p i).keep) : Function.Injective (S.upper (p i)) := by
  apply hg.upper_distinct
  by_contra hr
  rw [S.skip_of_not_regular hr] at hk
  exact hk

theorem separated (hg : S.Geometry) (T : Finset ℕ) (p : Draw t (Fin d)) (i : Fin t)
    (a : Bool) (j : ℕ) : Set.InjOn (S.label j (p i)) (S.retain T p i a j) := by
  by_cases hr : S.regular (p i)
  · exact (hg.separated _ hr j).injOn
  · have he : S.retain T p i a j = ∅ := by
      simp [retain, S.skip_of_not_regular hr, stages]
    rw [he, coe_empty]
    exact Set.injOn_empty _

/-- A factor retained after a cut cannot be marked at any finer level.
This covers both branches, even after removing the test stage. -/
theorem kept_unmarked (hg : S.Geometry) {T : Finset ℕ} {p : Draw t (Fin d)}
    {i : Fin t} {r : Route} {a : Bool} {j : ℕ} {l : Fin k}
    (hs : j ∈ S.stages T r a) (hl : l ∈ S.kept p i r) :
    l ∉ S.hits p i j := by
  cases r with
  | skip | drop => simp [kept] at hl
  | direct =>
    exact fun hh => (mem_sdiff.mp hl).2 (S.hits_antitone hg p i (Nat.zero_le j) hh)
  | late s | scarce s | tested s =>
    have hlt : s < j := by
      cases a <;> simp [stages, tail] at hs <;> first | exact hs.2.2 | exact hs.2
    exact fun hh => (mem_sdiff.mp hl).2
      (S.hits_antitone hg p i (show s + 1 ≤ j from hlt) hh)

theorem clean (hg : S.Geometry) (T : Finset ℕ) (p : Draw t (Fin d)) (i : Fin t)
    (a : Bool) (j : ℕ) (l : Fin k) (hl : l ∈ S.retain T p i a j) :
    l ∉ S.hits p i j := by
  unfold retain at hl
  split at hl
  next h => exact S.kept_unmarked hg h hl
  next => exact False.elim (notMem_empty _ hl)

/-- Any equality identifying the route gives its exact rectangular mask. -/
theorem uses_route (T : Finset ℕ) (message : ℕ → Ω → H) (terminal : Ω → K)
    (f : ℕ → Fin d → Fin k → Ω → ℝ) {p : Draw t (Fin d)} {i : Fin t}
    {r : Route} (hr : S.route p i = r) (a : Bool) :
    (S.plan t T message terminal f).Uses p i a T (S.stages T r a) (S.kept p i r) := by
  intro j _
  by_cases hj : j ∈ S.stages T r a <;> simp [plan, retain, hr, hj]

#print axioms plan
#print axioms prior
#print axioms mask_prior
#print axioms upper_distinct
#print axioms separated
#print axioms clean
#print axioms uses_route

section Replacement

variable {T : Finset ℕ}
    (message : ℕ → Ω → H) (terminal : Ω → K)
    (f : ℕ → Fin d → Fin k → Ω → ℝ)
    {p : Draw t (Fin d)} {i : Fin t} {w : Ω}

/-- A single cut and a deterministic prefix cap cover the late and
marker-poor alternatives with their respective exponents. -/
private theorem single_cut {j : ℕ} {r : Route} {a : ℝ}
    (hr : S.route p i = r) (hk : r.keep)
    (hs : S.stages T r true = tail T j)
    (hu : S.kept p i r = (univ \ S.omitted (p i)) \ S.hits p i (j + 1))
    (hb : S.bill (p i) (S.h p i) r true = S.charge (p i) (S.h p i) a)
    (hn : (S.hits p i (j + 1)).card ≤ 2)
    (hl : Locked (fun l n => f n (p i) l w) T univ)
    (hc : S.pref T (fun x l n => f n x l w) (p i) j ≤ 2 ^ a) :
    (S.plan t T message terminal f).word T S.ρ p i w ≤
      ((S.plan t T message terminal f).terms p).value T i w := by
  let W := S.plan t T message terminal f
  refine Plan.pay_single (W := W) (p := p) (i := i) (w := w) (M := S.omitted (p i))
    hl S.positive ?_ (tail_subset T j) hn (c := (2 : ℝ) ^ a) (by positivity) ?_ ?_ ?_
  · change (S.route p i).keep
    rwa [hr]
  · rw [early_eq]
    exact hc
  · have hmask := S.uses_route T message terminal f hr true
    rwa [hs, hu] at hmask
  · change S.charge (p i) (S.h p i) a ≤ S.bill (p i) (S.h p i) (S.route p i) true
    rw [hr, hb]

/-- When the early gain crosses the threshold, the negative test
compares the complete tail with the tail skipping the test stage.
The cost still includes both branches. -/
private theorem tested_cut {j : ℕ}
    (hr : S.route p i = .tested j)
    (hn : (S.hits p i (j + 1)).card ≤ 2)
    (hl : Locked (fun l n => f n (p i) l w) T univ)
    (hmean : ∀ l, 2 * S.ρ ≤ ∏ n ∈ T, f n (p i) l w)
    (hρ : S.ρ ≤ (2 : ℝ) ^ (-99 : ℝ))
    (hj : S.test ∈ tail T j)
    (hc : S.pref T (fun x l n => f n x l w) (p i) j ≤ 2 ^ (S.B (p i) + S.v / 2))
    (ht : (2 : ℝ) ^ (S.B (p i) - S.u) < S.pref T (fun x l n => f n x l w) (p i) j →
      Monitor.Balanced (fun l => f S.test (p i) l w)
        (univ \ S.omitted (p i)) S.ρ S.v) :
    (S.plan t T message terminal f).word T S.ρ p i w ≤
      ((S.plan t T message terminal f).terms p).value T i w := by
  let W := S.plan t T message terminal f
  let U := univ \ S.omitted (p i)
  let G := Monitor.gain (W.array p i w) (T \ tail T j) U
  have he : block (W.array p i w) (T \ tail T j) U = (2 : ℝ) ^ G := by
    apply Monitor.block_gain
    intro l _ n hs
    exact Plan.array_pos (W := W) (p := p) (i := i) (w := w)
      hl S.positive hmean l n (mem_sdiff.mp hs).1
  have he' : S.pref T (fun x l n => f n x l w) (p i) j = (2 : ℝ) ^ G := by
    rw [early_eq] at he
    exact he
  rw [he'] at hc ht
  refine Plan.pay_double (W := W) (p := p) (i := i) (w := w)
    (M := S.omitted (p i)) (B := S.B (p i)) (u := S.u) (v := S.v)
    hl S.positive ?_ (tail_subset T j) hn hj he ?_ ?_ ?_ ?_ ?_ ?_
  · change (S.route p i).keep
    rw [hr]
    trivial
  · by_contra h
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (lt_of_not_ge h)).not_ge hc
  · intro htr
    have hbal := ht (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) htr)
    have hT := tail_subset T j hj
    exact hbal.test hρ (fun l _ => hl.nonneg l (mem_univ _) S.test hT)
      (fun l _ => hl.cap l (mem_univ _) S.test hT)
  · exact S.uses_route T message terminal f hr true
  · exact S.uses_route T message terminal f hr false
  · change S.charge (p i) (S.h p i) (S.B (p i) - S.u) ≤
      S.bill (p i) (S.h p i) (S.route p i) true
    rw [hr]
    exact le_rfl
  · change S.charge (p i) (S.h p i) (S.B (p i) - S.v / 2) ≤
      S.bill (p i) (S.h p i) (S.route p i) false
    rw [hr]
    exact le_rfl

/-- The schedule realizes the within-word bound for every regular
start, on each outcome carrying the required signing estimates. -/
theorem replacement (hρ : S.ρ ≤ (2 : ℝ) ^ (-99 : ℝ))
    (hstar : S.main → S.i₀ < S.test ∧ S.test ∈ T)
    (hl : ∀ x, Locked (fun l n => f n x l w) T univ)
    (hmean : ∀ x l, 2 * S.ρ ≤ ∏ n ∈ T, f n x l w)
    (hmon : S.Monitored T (fun x l n => f n x l w))
    (hr : S.regular (p i)) :
    (S.plan t T message terminal f).word T S.ρ p i w ≤
      ((S.plan t T message terminal f).terms p).value T i w := by
  let W := S.plan t T message terminal f
  have hs := S.chosen p i
  generalize hrte : S.route p i = r at hs
  cases hs with
  | skip hn => exact False.elim (hn hr)
  | drop _ _ =>
    refine Plan.pay_drop (W := W) (p := p) (i := i) (w := w) (hl (p i)) S.positive ?_ ?_
    · exact S.uses_route T message terminal f hrte true
    · simp [W, plan, Route.keep, hrte, scalar, bill]
  | direct _ h0 _ =>
    refine Plan.pay_single (W := W) (p := p) (i := i) (w := w)
      (M := ∅) (L := T) (hl (p i)) S.positive ?_ (Subset.refl _) h0
      (c := 1) zero_le_one ?_ ?_ ?_
    · change (S.route p i).keep
      rw [hrte]
      trivial
    · simp [block]
    · rw [sdiff_empty]
      exact S.uses_route T message terminal f hrte true
    · simp [W, plan, scalar, hrte, bill, Plan.restoreCost, h, mul_comm]
  | cut _ hm _ _ j hj _ hn =>
    have hc := hmon.bound hm (p i) hr j hj
    unfold atCut at hrte
    unfold prefixCap at hc
    by_cases hlate : S.i₀ < j
    · rw [if_pos hlate] at hrte hc
      exact S.single_cut message terminal f hrte (by trivial)
        rfl rfl rfl hn (hl (p i)) hc
    rw [if_neg hlate] at hrte hc
    by_cases hsupply : S.supply (p i)
    · rw [if_pos hsupply] at hrte hc
      have hle := le_of_not_gt hlate
      have hj' : S.test ∈ tail T j :=
        mem_filter.mpr ⟨(hstar hm).2, lt_of_le_of_lt hle (hstar hm).1⟩
      exact S.tested_cut message terminal f hrte hn (hl (p i)) (hmean (p i))
        hρ hj' hc (hmon.trigger hm (p i) hr hsupply j hj hle)
    · rw [if_neg hsupply] at hrte hc
      exact S.single_cut message terminal f hrte (by trivial)
        rfl rfl rfl hn (hl (p i)) hc

#print axioms replacement

end Replacement

end Schedule
end WindowMoment
