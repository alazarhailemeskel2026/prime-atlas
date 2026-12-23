import ForcedWordLaw
import WindowMomentSentinel
import WindowMoment

/-!
# Conditional sentinel averages and projections in the window moment
-/

set_option autoImplicit false
noncomputable section

section

/-!
## Conditional single-site means and separated lists

For fixed stage signs, exactly one sentinel symbol flips each sign.
The low pilot value q is then replaced in the conditional mean by
p+q-2pq. On the full pilot law each of the two values has probability
at least p. A separated set of positions can be mapped to its image of
enlarged letters without losing any factor, even when the functions
of the symbols differ from position to position.
-/

open Finset PilotTransfer WindowMoment
open scoped Classical

namespace ForcedWord

variable {Y V D I : Type} {p q : ℝ} {c : Config} {cl : ℕ → V → D}
  {ν : Law Y} {ξ : Y → V → Option Bool} {m : ℕ}

def adjusted (p q : ℝ) := p + q - 2*p*q

theorem adjusted_pos (hp : 0 < p) (hq : 0 < q) (h : q < 1/2) :
    0 < adjusted p q := by
  unfold adjusted
  linarith [mul_pos hp (sub_pos.mpr h)]

theorem adjusted_tiny (hp : p < 1/2^100) (hq : 0 < q) (h : q < p) :
    adjusted p q < 1/2^99 := by
  have hn := mul_pos (hq.trans h) hq
  unfold adjusted
  linarith

/-- Doubled pilot probability for one sign after overwriting. -/
def factor (q : ℝ) (b s : Bool) (z : Option Bool) : ℝ :=
  2 * colorProb b (high q (z.getD s))

/-- Conditional doubled mean expressed using the original stage sign. -/
def stageMean (p q : ℝ) (b s : Bool) : ℝ :=
  2 * colorProb b (high (adjusted p q) s)

def orientation (b : Bool) : ℝ := if b then 1 else -1

theorem stageMean_eq (p q : ℝ) (b s : Bool) :
    stageMean p q b s = 1 + orientation b * (1-2*adjusted p q) * orientation s := by
  cases b <;> cases s <;> norm_num [stageMean, high, colorProb, orientation] <;> ring

theorem stageMean_lower (h : adjusted p q ≤ 1/2) (b s : Bool) :
    2*adjusted p q ≤ stageMean p q b s := by
  rw [stageMean, site_prob]
  split <;> linarith

theorem factor_bounds (hq : 0 ≤ q) (h : q ≤ 1) (b s : Bool) (z : Option Bool) :
    0 ≤ factor q b s z ∧ factor q b s z ≤ 2 := by
  rw [factor, site_prob]
  split <;> constructor <;> linarith

theorem factor_decompose (q : ℝ) (b s : Bool) (z : Option Bool) :
    factor q b s z = 2*colorProb b (high q s) +
      (2*colorProb b (high q (!s)) - 2*colorProb b (high q s)) *
        (if z = some (!s) then 1 else 0) := by
  cases z with
  | none => simp [factor]
  | some t => cases s <;> cases t <;> simp [factor]

namespace Calibrated

variable (H : Calibrated c p cl ν ξ)
include H

theorem flip (u : V) (s : Bool) : ν.prob (fun y => (ξ y u).getD s ≠ s) = p := by
  have he : (fun y => (ξ y u).getD s ≠ s) = (fun y => ξ y u = some (!s)) := by
    funext y
    cases hz : ξ y u with
    | none => simp
    | some b => cases b <;> cases s <;> simp
  rw [he]
  exact H.signed _ _

/-- Uniform in the stage law. An explicitly forced sign already
accounts for the claimed mass at either value of the pilot. -/
theorem marginal {Ω : Type} (μ : Law Ω) (s : Ω → Sign) (v : ℕ → V)
    (q : ℝ) (x : ℤ) (b : Bool) :
    p ≤ (pilot μ ν s (fun y n => ξ y (v n)) q).prob (fun P => P x = high q b) := by
  let E (z : Ω × Y) := high q ((ξ z.2 (v x.toNat)).getD (s z.1 x.toNat)) = high q b
  change p ≤ (joint μ ν).expect (ind E)
  rw [joint_expect,← μ.const p]
  apply Law.mono
  intro w _
  rw [← H.signed (v x.toNat) b]
  apply Law.mono
  intro y _
  by_cases h : ξ y (v x.toNat) = some b
  · simp [E,ind,h]
  · exact (show ind (fun y => ξ y (v x.toNat) = some b) y = 0 by simp [ind,h]).le.trans
      (ind_nonneg E (w,y))

theorem mean (u : V) (q : ℝ) (b s : Bool) :
    ν.expect (fun y => factor q b s (ξ y u)) = stageMean p q b s := by
  have he : (fun y => factor q b s (ξ y u)) =
      fun y => 2*colorProb b (high q s) +
        (2*colorProb b (high q (!s)) - 2*colorProb b (high q s)) *
          ind (fun y => ξ y u = some (!s)) y := by
    funext y
    rw [factor_decompose]
    by_cases h : ξ y u = some (!s) <;> simp [ind, h]
  rw [he, Law.add, Law.const, Law.scale]
  have hs := H.signed u (!s)
  unfold Law.prob at hs
  rw [hs]
  cases b <;> cases s <;> simp [stageMean, high, colorProb, adjusted] <;> ring

/-- Separation is checked at positions. This allows position-specific
stage signs and repeats outside the tested set. -/
theorem positions (hm : c.start ≤ m) (T : Finset I) (v : I → V)
    (hi : Set.InjOn (fun i => cl m (v i)) T) (f : I → Option Bool → ℝ)
    (hf : ∀ i ∈ T, ∀ z, 0 ≤ f i z) :
    ν.expect (fun y => ∏ i ∈ T, f i (ξ y (v i))) ≤
      overhead c p m T.card * ∏ i ∈ T, ν.expect (fun y => f i (ξ y (v i))) := by
  have hv : Set.InjOn v T := fun _ ha _ hb he => hi ha hb (congrArg (cl m) he)
  have hu : Set.InjOn (cl m) (T.image v) := by
    intro a ha b hb he
    obtain ⟨i, hi', rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj', rfl⟩ := mem_image.mp hb
    exact congrArg v (hi hi' hj' he)
  let g := fun u : V => if h : ∃ i ∈ T, v i = u then f h.choose else fun _ => 0
  have ge (i : I) (hi' : i ∈ T) : g (v i) = f i := by
    have he : ∃ j ∈ T, v j = v i := ⟨i, hi', rfl⟩
    unfold g
    rw [dif_pos he]
    exact congrArg f (hv he.choose_spec.1 hi' he.choose_spec.2)
  have gn : ∀ u ∈ T.image v, ∀ z, 0 ≤ g u z := by
    intro u hu'
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hu'
    rw [ge i hi']
    exact hf _ hi'
  have hp := H.projection m hm _ hu g gn
  have hleft (y : Y) :
      (∏ u ∈ T.image v, g u (ξ y u)) = ∏ i ∈ T, f i (ξ y (v i)) := by
    rw [prod_image hv]
    exact prod_congr rfl fun i hi' => by rw [ge i hi']
  have hright : (∏ u ∈ T.image v, ν.expect (fun y => g u (ξ y u))) =
      ∏ i ∈ T, ν.expect (fun y => f i (ξ y (v i))) := by
    rw [prod_image hv]
    exact prod_congr rfl fun i hi' => by rw [ge i hi']
  simpa only [hleft, hright, card_image_of_injOn hv] using hp

theorem separated (hm : c.start ≤ m) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (T : Finset I) (v : I → V) (s : I → Bool) (b : Bool)
    (hi : Set.InjOn (fun i => cl m (v i)) T) :
    ν.expect (fun y => ∏ i ∈ T, factor q b (s i) (ξ y (v i))) ≤
      overhead c p m T.card * ∏ i ∈ T, stageMean p q b (s i) := by
  simpa only [H.mean] using H.positions hm T v hi (fun i => factor q b (s i))
    (fun _ _ z => (factor_bounds hq hq' _ _ z).1)

end Calibrated

#print axioms adjusted_tiny
#print axioms stageMean_eq
#print axioms Calibrated.flip
#print axioms Calibrated.marginal
#print axioms Calibrated.mean
#print axioms Calibrated.separated

end ForcedWord

end

section

/-!
## Repeated positions and conditional products

Integrate the sentinel factor on a list fixed by the stage history.
Each deletion costs the reciprocal of the adjusted low value. The
result includes the original conditional means at *all* positions.
The last theorem also supplies the distinct-law hypothesis used for
multi-start erasures by the window moment argument.
-/

open Finset PilotTransfer WindowMoment
open scoped Classical

namespace ForcedWord
namespace Calibrated

variable {Ω Y V D I P : Type} {p q : ℝ} {c : Config} {cl : ℕ → V → D}
  {ν : Law Y} {ξ : Y → V → Option Bool} {m t : ℕ}

variable (H : Calibrated c p cl ν ξ)
include H

/-- Erase any set of positions, assuming class separation only on
the complement. The label map may have arbitrary repetitions. -/
theorem erase [Fintype I] [DecidableEq I]
    (hm : c.start ≤ m) (hp : p < 1/2^100) (hq : 0 < q) (hqp : q < p)
    (v : I → V) (s : I → Bool) (b : Bool) (R : Finset I)
    (hi : Set.InjOn (fun i => cl m (v i)) (univ \ R : Finset I)) :
    ν.expect (fun y => ∏ i, factor q b (s i) (ξ y (v i))) ≤
      overhead c p m (Fintype.card I) * (adjusted p q)⁻¹ ^ R.card *
        ∏ i, stageMean p q b (s i) := by
  have hq' : q < 1/2 := hqp.trans (hp.trans (by norm_num))
  have hl : q ≤ 1 := by linarith
  have hp' := hq.trans hqp
  have ha := adjusted_pos hp' hq hq'
  have hh : adjusted p q ≤ 1/2 := (adjusted_tiny hp hq hqp).le.trans (by norm_num)
  let T := univ \ R
  let B := overhead c p m (Fintype.card I)
  let g := fun i => stageMean p q b (s i)
  have hn : ∀ i, 2*adjusted p q ≤ g i := fun _ => stageMean_lower hh _ _
  have hpT : 0 ≤ ∏ i ∈ T, g i := prod_nonneg fun i _ => le_trans (by positivity) (hn i)
  have hs : ν.expect (fun y => ∏ i ∈ T, factor q b (s i) (ξ y (v i))) ≤
      B * ∏ i ∈ T, g i :=
    (H.separated hm hq.le hl T v s b hi).trans
      (mul_le_mul_of_nonneg_right (overhead_mono c hp' (card_le_univ T)) hpT)
  calc
    _ ≤ ν.expect (fun y => 2 ^ R.card * ∏ i ∈ T, factor q b (s i) (ξ y (v i))) := by
      apply Law.mono
      intro y _
      rw [mul_comm]
      exact Sentinel.cap R (fun i => factor q b (s i) (ξ y (v i)))
        (fun _ => (factor_bounds hq.le hl _ _ _).1)
        (fun _ => (factor_bounds hq.le hl _ _ _).2)
    _ ≤ 2 ^ R.card * (B * ∏ i ∈ T, g i) := by
      rw [Law.scale]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = B * ((∏ i ∈ T, g i) * 2 ^ R.card) := by rw [mul_comm, mul_assoc]
    _ ≤ B * ((adjusted p q)⁻¹ ^ R.card * ∏ i, g i) :=
      mul_le_mul_of_nonneg_left (Sentinel.restore R g ha hn) (overhead_pos _ _ _ _).le
    _ = _ := (mul_assoc _ _ _).symm

/-- Specialize to the pilot at a fixed list of integer sites. -/
theorem pilot_erase [Fintype I] [DecidableEq I]
    (hm : c.start ≤ m) (hp : p < 1/2^100) (hq : 0 < q) (hqp : q < p)
    (v : ℕ → V) (s : Sign) (x : I → ℕ) (b : Bool) (R : Finset I)
    (hi : Set.InjOn (fun i => cl m (v (x i))) (univ \ R : Finset I)) :
    ν.expect (fun y => ∏ i,
      2 * colorProb b (profile q (favored s (fun n => ξ y (v n))) (x i))) ≤
      overhead c p m (Fintype.card I) * (adjusted p q)⁻¹ ^ R.card *
        ∏ i, (1 + orientation b * (1-2*adjusted p q) * orientation (s (x i))) := by
  simpa only [profile, Int.toNat_natCast, favored, factor, stageMean_eq] using
    H.erase hm hp hq hqp (fun i => v (x i)) (fun i => s (x i)) b R hi

/-- The incoming message is the entire stage history. Stage signs
at all the points in the list can vary with this history. -/
theorem distinctLaw [Fintype P] (μ : Law Ω)
    (hm : c.start ≤ m) (hp : 0 < p) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (v : Fin t × P → V) (s : Ω → Fin t × P → Bool) (b : Bool) :
    Sentinel.DistinctLaw (joint μ ν) Prod.fst (fun i j => cl m (v (i,j)))
      (fun i w => factor q b (s w.1 i) (ξ w.2 (v i)))
      (fun i w => stageMean p q b (s w.1 i))
      (overhead c p m (t * Fintype.card P)) := by
  intro T ht hi
  apply given_stages
  intro w _
  simp only [Law.const]
  have hnon : 0 ≤ ν.expect (fun y => ∏ i ∈ T, factor q b (s w i) (ξ y (v i))) := by
    apply sum_nonneg
    intro y hy
    exact mul_nonneg (ν.nonneg y hy) (prod_nonneg fun i _ => (factor_bounds hq hq' _ _ _).1)
  have he := H.separated hm hq hq' T v (s w) b hi
  have hprod : 0 ≤ ∏ i ∈ T, stageMean p q b (s w i) :=
    nonneg_of_mul_nonneg_right (hnon.trans he) (overhead_pos _ _ _ _)
  exact he.trans (mul_le_mul_of_nonneg_right (overhead_mono c hp ht) hprod)

end Calibrated

#print axioms Calibrated.erase
#print axioms Calibrated.pilot_erase
#print axioms Calibrated.distinctLaw

end ForcedWord

end

section

/-!
## Sentinel input to the regular-window moment

A draw is a list of starts with replacement. The estimate below fits
the sentinel field of WindowMoment.Data.Valid, with the entire stage
history as the terminal message. Dropped words cost only their cap,
and other words use the actual means and the deletion cost. Only
within-word injectivity on retained words is assumed. The list need
not consist of distinct starts.
-/

open Finset PilotTransfer WindowMoment Filter
open scoped Classical Topology

namespace ForcedWord

variable {Ω Y V D : Type} {p q : ℝ} {c : Config} {cl : ℕ → V → D}
  {ν : Law Y} {ξ : Y → V → Option Bool} {m t d k : ℕ}

def position (x : ℕ) (draw : Fin t → Fin d) (z : Fin t × Fin k) : ℕ :=
  x + (draw z.1).val + z.2.val*d

/-- All repeated uses of a site read the same enlarged letter. -/
def siteClass (cl : ℕ → V → D) (v : ℕ → V) (m x : ℕ) (draw : Fin t → Fin d)
    (i : Fin t) (j : Fin k) := cl m (v (position x draw (i,j)))

def shiftedMeans (s : Ω → Sign) (p q : ℝ) (b : Bool) (x : ℕ) (draw : Fin t → Fin d)
    (z : Fin t × Fin k) (w : Ω × Y) := stageMean p q b (s w.1 (position x draw z))

def restrictedPilot (μ : Law Ω) (ν : Law Y) (s : Ω → Sign) (v : ℕ → V)
    (ξ : Y → V → Option Bool) (q : ℝ) :=
  pilot μ ν s (fun y n => ξ y (v n)) q

theorem site_factor (μ : Law Ω) (ν : Law Y) (s : Ω → Sign) (v : ℕ → V)
    (ξ : Y → V → Option Bool) (q : ℝ) (b : Bool) (x : ℕ)
    (draw : Fin t → Fin d) (i : Fin t) (j : Fin k) (w : Ω × Y) :
    site (restrictedPilot μ ν s v ξ q) b d k x (draw i) j w =
      factor q b (s w.1 (position x draw (i,j))) (ξ w.2 (v (position x draw (i,j)))) := by
  simp only [site, restrictedPilot, pilot, profile, favored, factor, position,
    ← Nat.cast_add, Int.toNat_natCast]

/-- A terminal message may encode the complete stage history in
another type. Equal fibers and values on the support suffice. -/
private theorem given_support {W J K : Type} {μ : Law W} {h : W → J} {k : W → K}
    {f g f' g' : W → ℝ} (he : μ.GivenLE h f g)
    (hmsg : ∀ w ∈ μ.support, ∀ z ∈ μ.support, k z = k w ↔ h z = h w)
    (hf : ∀ w ∈ μ.support, f' w = f w) (hg : ∀ w ∈ μ.support, g' w = g w) :
    μ.GivenLE k f' g' := by
  intro w hw
  have hset : (μ.support.filter fun z => k z = k w) =
      μ.support.filter (fun z => h z = h w) := filter_congr (hmsg w hw)
  rw [hset]
  refine le_trans ?_ ((he w hw).trans ?_)
  · apply sum_le_sum
    intro z hz
    exact le_of_eq (congrArg (μ.weight z * ·) (hf z (mem_filter.mp hz).1))
  · apply sum_le_sum
    intro z hz
    exact le_of_eq (congrArg (μ.weight z * ·) (hg z (mem_filter.mp hz).1).symm)

/-- Direct input to WindowMoment.Plan.Local.sentinel. A product of
stage factors need only agree with the adjusted mean on the support. -/
theorem Calibrated.window_distinct (H : Calibrated c p cl ν ξ)
    (μ : Law Ω) (s : Ω → Sign) (v : ℕ → V)
    (hm : c.start ≤ m) (hp : 0 < p) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (b : Bool) (x : ℕ) {J A U K Q : Type}
    (W : WindowMoment.Plan (Ω × Y) J A U K D Q d k t) (T : Finset J)
    (hmsg : ∀ w ∈ (joint μ ν).support, ∀ z ∈ (joint μ ν).support,
      W.terminal z = W.terminal w ↔ z.1 = w.1)
    (hupper : ∀ i j, W.upper i j = cl m (v (x + i.val + j.val*d)))
    (hmean : ∀ w ∈ (joint μ ν).support, ∀ i j,
      W.mean T i j w = stageMean p q b (s w.1 (x + i.val + j.val*d)))
    (draw : Draw t (Fin d)) :
    Sentinel.DistinctLaw (pilotLaw (restrictedPilot μ ν s v ξ q)) W.terminal
      (fun i => W.upper (draw i))
      (fun z => site (restrictedPilot μ ν s v ξ q) b d k x (draw z.1) z.2)
      (fun z => W.mean T (draw z.1) z.2) (overhead c p m (t*k)) := by
  intro S hs hi
  let pos := position (k := k) x draw
  have he := H.distinctLaw μ hm hp hq hq' (fun z => v (pos z))
    (fun w z => s w (pos z)) b S hs (by simpa only [hupper, pos, position] using hi)
  rw [Fintype.card_fin] at he
  refine given_support he hmsg ?_ ?_
  · intro w _
    exact prod_congr rfl (fun z _ => site_factor μ ν s v ξ q b x draw z.1 z.2 w)
  · intro w hw
    exact congrArg (overhead c p m (t*k) * ·)
      (prod_congr rfl (fun z _ => hmean w hw (draw z.1) z.2))

theorem Calibrated.window_sentinel (H : Calibrated c p cl ν ξ)
    (μ : Law Ω) (s : Ω → Sign) (v : ℕ → V)
    (hm : c.start ≤ m) (hp : p < 1/2^100) (hq : 0 < q) (hqp : q < p)
    (b : Bool) (x : ℕ) (R : Fin d → Prop)
    (draw : Fin t → Fin d) (keep : Fin t → Prop)
    (hsep : ∀ i, keep i → Function.Injective (siteClass (k := k) cl v m x draw i)) :
    (joint μ ν).GivenLE Prod.fst
      (fun w => ∏ i, selected (restrictedPilot μ ν s v ξ q) b d k x R (draw i) w)
      (fun w => overhead c p m (t*k) * ∏ i,
        Sentinel.projected (siteClass (k := k) cl v m x draw) keep
          (adjusted p q) (shiftedMeans s p q b x draw) i w * ind R (draw i)) := by
  have hq' : q < 1/2 := hqp.trans (hp.trans (by norm_num))
  have hl : q ≤ 1 := by linarith
  have hp' := hq.trans hqp
  have ha := adjusted_pos hp' hq hq'
  have hh : adjusted p q ≤ 1/2 := (adjusted_tiny hp hq hqp).le.trans (by norm_num)
  let pos := position (k := k) x draw
  let labels := fun z => v (pos z)
  let signs := fun (w : Ω) z => s w (pos z)
  have hD := H.distinctLaw μ hm hp' hq.le hl labels signs b
  have he := hD.erase keep (fun i => ind R (draw i))
    (overhead_pos _ _ _ _).le ha (fun i => ind_nonneg R _) hsep
    (fun _ _ _ => factor_bounds hq.le hl _ _ _)
    (fun _ _ _ => stageMean_lower hh _ _)
  simp only [selected, site_factor]
  rw [Fintype.card_fin] at he
  exact he

/-- On polynomially many positions the overhead tends to one. Here
m² draws with at most m positions each suffice for the window moment. -/
theorem overhead_limit (c : Config) (hp : 0 < p) :
    Tendsto (fun m : ℕ => overhead c p m (m^2 * m)) atTop (𝓝 1) := by
  have hs : 0 < slope c p / 2 := by
    unfold slope cs
    have := c.lower_pos
    positivity
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((3:ℝ)/(8/10)) (slope c p / 2) hs).comp
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 8/10))
  have he := ((ht.comp tendsto_natCast_atTop_atTop).const_mul (1 + 1/p)).rexp
  rw [mul_zero, Real.exp_zero] at he
  apply he.congr'
  filter_upwards with m
  simp only [Function.comp_apply, overhead, Nat.cast_mul, Nat.cast_pow,
    ← Real.rpow_mul (Nat.cast_nonneg m), show (8/10:ℝ) * (3/(8/10)) = 3 by norm_num]
  rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  congr 1
  ring

theorem overhead_bounded (c : Config) (hp : 0 < p) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ k ≤ m, overhead c p m (m^2 * k) ≤ 2 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((overhead_limit c hp).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)))
  exact ⟨M, fun m hm _ hk =>
    (overhead_mono c hp (Nat.mul_le_mul_left _ hk)).trans (hM m hm).le⟩

#print axioms Calibrated.window_distinct
#print axioms Calibrated.window_sentinel
#print axioms overhead_limit
#print axioms overhead_bounded

end ForcedWord

end
