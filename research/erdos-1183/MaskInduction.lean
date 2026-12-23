import MaskInductionGroups
import WeightStability
import MaskInductionCharges
import MaskInductionExceptions

/-!
# The mask induction and its transfer consequence

For each profile the bound holds simultaneously on every interval and
mask whose translates lie in a common finite sign domain. The constants
are independent of this domain, the profile and the mask.

The hypotheses specify the inputs still needed before applying the
induction. These are the estimates
for progressions and separated shifts, and the per-anchor and per-product
bounds with geometric packing and switch multiplicities. The origin
weight must have a uniform expectation bound. No bound for a general
mask is assumed. Existence of the inputs from the pilot tests and the
construction of pilot experiments are separate questions.
-/

set_option autoImplicit false
open Finset PilotTransfer
open scoped Classical
noncomputable section

namespace MaskInduction

/-!
## Terminal products after removing marked levels

The input for a product is its assigned set of ideals and the
single-product bound from the simultaneous window estimates. Products
may be chosen using the realized signs. Each has a dyadic error term.
For its principal term a product may use padding, a long progression
or a recursive mask test. The latter two are priced at actual conditional
means, with no bound on those means built into the allocation.

We sum over the cover, pay for all padding and error terms,
and apply the grouping estimates. Only the recursive tests use an
inductive coefficient and only strictly shorter windows are needed.
-/

variable {H : Candidate} {θ : Params} {c : Scale} {t : ℝ}
    {D T : Finset ℤ} {P : Profile} {g : ℤ → ℝ} {b : Bool} {I : Window}
    {E : Exceptions} {w : Signs} {C : ℕ → ℝ}

/-- The identifier of a product is retained across all its charges. -/
structure Allocation (H : Candidate) where
  assigned : ℕ → Finset (Finset H.carrier)
  errors : Charges H
  padded : Charges H
  weighted : Family
  recursive : Family
  pad_ids : padded.ids ⊆ errors.ids
  weighted_ids : weighted.ids ⊆ errors.ids
  recursive_ids : recursive.ids ⊆ errors.ids

def errorRate : ℝ := 8 / 1000

def chargesFactor (c : Scale) (t : ℝ) :=
  c.C * ((c.C+4) * series errorRate + (c.C+4) * series t)

theorem chargesFactor_nonneg (c : Scale) (t : ℝ) : 0 ≤ chargesFactor c t :=
  mul_nonneg c.pos.le (add_nonneg
    (mul_nonneg (add_nonneg c.pos.le (by norm_num)) (series_nonneg _))
    (mul_nonneg (add_nonneg c.pos.le (by norm_num)) (series_nonneg _)))

def Charges.item (Q : Charges H) (v : ℝ) (i : ℕ) :=
  decay v (Q.label i) * ((Q.fixed i : ℝ) + Q.mass i)

def Family.item (L : Family) (P : Profile) (b : Bool) (T : Finset ℤ) (i : ℕ) :=
  (L.atId i).tests P b T

namespace Allocation

def price (L : Allocation H) (θ : Params) (c : Scale) (t : ℝ) (P : Profile)
    (b : Bool) (T : Finset ℤ) (i : ℕ) :=
  c.C * decay (sigma θ) T.card *
    (L.errors.item errorRate i + if i ∈ L.padded.ids then L.padded.item t i else 0) +
    (if i ∈ L.weighted.ids then L.weighted.item P b T i else 0) +
    (if i ∈ L.recursive.ids then L.recursive.item P b T i else 0)

/-- The per-product estimates and the geometric data needed for summation. -/
structure Local (L : Allocation H) (θ : Params) (c : Scale) (t : ℝ)
    (I : Window) (T : Finset ℤ) (P : Profile) (g : ℤ → ℝ) (b : Bool)
    (E : Exceptions) (w : Signs) : Prop where
  covered : E.kept H c.K w ⊆ L.errors.ids.biUnion L.assigned
  product : ∀ i ∈ L.errors.ids, ((L.assigned i).card : ℝ) ≤ L.price θ c t P b T i
  errors : L.errors.Local c.C I.n
  padding : L.padded.Local c.C I.n
  long : L.weighted.Weighted θ c I g
  short : L.recursive.Recursive θ c I g

private theorem select (S U : Finset ℕ) (f : ℕ → ℝ) (h : U ⊆ S) :
    ∑ i ∈ S, (if i ∈ U then f i else 0) = ∑ i ∈ U, f i := by
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h]

variable {L : Allocation H}

theorem Local.sum (h : L.Local θ c t I T P g b E w) :
    ((E.kept H c.K w).card : ℝ) ≤
      c.C * decay (sigma θ) T.card * (L.errors.cost errorRate + L.padded.cost t) +
      L.weighted.bill P b T + L.recursive.bill P b T := by
  calc
    _ ≤ ∑ i ∈ L.errors.ids, ((L.assigned i).card : ℝ) := by
      exact_mod_cast (card_le_card h.covered).trans card_biUnion_le
    _ ≤ ∑ i ∈ L.errors.ids, L.price θ c t P b T i := sum_le_sum h.product
    _ = _ := by
      unfold price
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib,
        select _ _ (L.padded.item t) L.pad_ids,
        select _ _ (L.weighted.item P b T) L.weighted_ids,
        select _ _ (L.recursive.item P b T) L.recursive_ids]
      rfl

theorem Local.charges (h : L.Local θ c t I T P g b E w) (ht : 0 < t)
    (ha : H.Admissible I.l I.n (masked T b w)) (hg : ∀ x, 1 ≤ g x)
    (hi : I.valid D T) :
    c.C * decay (sigma θ) T.card * (L.errors.cost errorRate + L.padded.cost t) ≤
      chargesFactor c t * decay (sigma θ) T.card * I.total g T := by
  have he := h.errors.cost_bound ha (show 0 < errorRate by unfold errorRate; norm_num) c.pos.le
  have hp := h.padding.cost_bound ha ht c.pos.le
  refine (mul_le_mul_of_nonneg_left (add_le_add he hp)
    (mul_nonneg c.pos.le (decay_pos _ _).le)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((Window.length_le hg I).trans (Window.base_le_total hg I hi.1))
    (mul_nonneg (chargesFactor_nonneg _ _) (decay_pos _ _).le))
  unfold chargesFactor
  exact le_of_eq (by ring)

theorem Local.bound (h : L.Local θ c t I T P g b E w) (ht : 0 < t)
    (ha : H.Admissible I.l I.n (masked T b w)) (hg : ∀ x, 1 ≤ g x)
    (hs : Stability θ c) (hi : I.valid D T) (hn : ¬ HasRun T c.K)
    (hp : Progressions θ c D P g b) (hc : Antitone C) (hC : ∀ s, 0 ≤ C s)
    (ih : ∀ J : Window, J.n < I.n → ∀ W, J.valid D W → Bound θ C P g b J W) :
    ((E.kept H c.K w).card : ℝ) ≤
      (chargesFactor c t + weightedFactor θ c +
       recursiveFactor θ c * decay (stepRate θ c.K) T.card * C (T.card+1)) *
      decay (sigma θ) T.card * I.total g T := by
  refine h.sum.trans ?_
  have hw := h.long.bound hg hs hi hp
  have hr := h.short.bound hg hs hi hn hc hC ih
  refine (add_le_add (add_le_add (h.charges ht ha hg hi) hw) hr).trans ?_
  exact le_of_eq (by ring)

end Allocation

/-- Inputs before induction. They involve no inductive coefficients.
    The local assumptions are only used for a long enough parent with
    no progression of the designated length. -/
structure Inputs (θ : Params) (c : Scale) (t : ℝ) (D : Finset ℤ) (P : Profile)
    (g : ℤ → ℝ) (b : Bool) : Prop where
  lower : ∀ x, 1 ≤ g x
  progressions : Progressions θ c D P g b
  exposed : Exposed θ c D P b
  decompose : ∀ I : Window, ∀ T : Finset ℤ, I.valid D T →
    c.cutoff < I.n → ¬ HasRun T c.K →
      ∃ E : Exceptions, E.Local θ c I T P g b ∧
        ∀ w (H : Candidate), H.Admissible I.l I.n (masked T b w) →
          ∃ L : Allocation H, L.Local θ c t I T P g b E w

/-!
## Conditional expectation of the selected candidate

The pilot profile and mask are fixed. First bound every maximizing
candidate pointwise, leaving a sign-dependent term only for low-activity
and discarded levels. These are averaged on a common finite set, which
may be larger than the domain of the mask. This yields the one-step
coefficient inequality with the original shifts summed in the weight.
-/

theorem hits_mean_on (hp : ∀ x, θ.p ≤ P x ∧ P x ≤ 1-θ.p)
    (h : maskSites T I.l I.n ⊆ D) (b : Bool) :
    siteMean P D (fun w => ((hits I T b w).card : ℝ)) ≤
      I.n * decay (sigma θ) T.card := by
  have hd : DependsOn (maskSites T I.l I.n) (fun w => ((hits I T b w).card : ℝ)) := by
    intro w v he
    have hs : hits I T b w = hits I T b v := by
      ext x
      simp only [hits, mem_filter]
      apply and_congr_right
      intro hx
      exact ⟨fun hw a ha => (he _ (mem_maskSites hx ha)).symm.trans (hw a ha),
        fun hv a ha => (he _ (mem_maskSites hx ha)).trans (hv a ha)⟩
    simp only [hs]
  rw [hd.enlarge P h]
  exact hits_mean hp I T b

private theorem mean_add (P : Profile) (D : Finset ℤ) (f k : Signs → ℝ) :
    siteMean P D (fun w => f w + k w) = siteMean P D f + siteMean P D k := by
  simp only [siteMean, mul_add, sum_add_distrib]

/-- Coefficient left after low-activity and marked levels have been removed. -/
def remainder (θ : Params) (c : Scale) (t : ℝ) (C : ℕ → ℝ) (s : ℕ) :=
  chargesFactor c t + weightedFactor θ c +
    recursiveFactor θ c * decay (stepRate θ c.K) s * C (s+1)

theorem remainder_nonneg (θ : Params) (c : Scale) (t : ℝ) (hC : ∀ s, 0 ≤ C s)
    (s : ℕ) : 0 ≤ remainder θ c t C s :=
  add_nonneg (add_nonneg (chargesFactor_nonneg _ _) (weightedFactor_nonneg _ _))
    (mul_nonneg (mul_nonneg (recursiveFactor_nonneg _ _) (decay_pos _ _).le) (hC _))

/-- The constants in the recurrence are chosen before the coefficients. -/
def overhead (θ : Params) (c : Scale) (t : ℝ) :=
  1 + (2 : ℝ)^c.cutoff + 2^c.K + c.C + chargesFactor c t + weightedFactor θ c

def recursiveCost (θ : Params) (c : Scale) := 1 + recursiveFactor θ c

theorem overhead_bounds (θ : Params) (c : Scale) (t : ℝ) :
    1 ≤ overhead θ c t ∧ (2 : ℝ)^c.cutoff ≤ overhead θ c t ∧ c.C ≤ overhead θ c t := by
  have hc := c.pos
  have hp := chargesFactor_nonneg c t
  have hw := weightedFactor_nonneg θ c
  have h₀ : 0 ≤ (2 : ℝ)^c.K := by positivity
  have h₁ : 0 ≤ (2 : ℝ)^c.cutoff := by positivity
  unfold overhead
  constructor
  · linarith
  constructor <;> linarith

theorem recursiveCost_lower (θ : Params) (c : Scale) : 1 ≤ recursiveCost θ c :=
  le_add_of_nonneg_right (recursiveFactor_nonneg _ _)

theorem pointwise (h : Inputs θ c t D P g b) (ht : 0 < t)
    (hs : Stability θ c) (hi : I.valid D T) (hn : ¬ HasRun T c.K)
    (hc : Antitone C) (hC : ∀ s, 0 ≤ C s)
    (ih : ∀ J : Window, J.n < I.n → ∀ W, J.valid D W → Bound θ C P g b J W)
    (he : E.Local θ c I T P g b)
    (hL : ∀ w (H : Candidate), H.Admissible I.l I.n (masked T b w) →
      ∃ L : Allocation H, L.Local θ c t I T P g b E w) (w : Signs) :
    (maskMax T I.l I.n b w : ℝ) ≤
      (2 : ℝ)^c.K * (hits I T b w).card + E.cost I w +
      remainder θ c t C T.card * decay (sigma θ) T.card * I.total g T := by
  rcases Nat.eq_zero_or_pos (maskMax T I.l I.n b w) with hz | hp
  · rw [hz, Nat.cast_zero]
    exact add_nonneg (add_nonneg (by positivity) (he.nonneg w))
      (mul_nonneg (mul_nonneg (remainder_nonneg θ c t hC _) (decay_pos _ _).le)
        (Window.total_nonneg h.lower _ _))
  obtain ⟨H, ha, hopt⟩ := idealMax_attained hp
  obtain ⟨L, hl⟩ := hL w H ha
  have hf : ((few H c.K).card : ℝ) ≤ (2 : ℝ)^c.K * (hits I T b w).card := by
    exact_mod_cast few_bound ha c.K
  change H.size = maskMax T I.l I.n b w at hopt
  rw [← hopt, size_split H c.K, E.split H c.K w, ← add_assoc, Nat.cast_add, Nat.cast_add]
  exact add_le_add (add_le_add hf (he.pointwise ha))
    (hl.bound ht ha h.lower hs hi hn h.progressions hc hC ih)

theorem average (hp : ∀ x, θ.p ≤ P x ∧ P x ≤ 1-θ.p)
    (hi : I.valid D T) (hg : ∀ x, 1 ≤ g x) (he : E.Local θ c I T P g b)
    (A : ℝ) (h : ∀ w, (maskMax T I.l I.n b w : ℝ) ≤
      (2 : ℝ)^c.K * (hits I T b w).card + E.cost I w +
      A * decay (sigma θ) T.card * I.total g T) :
    I.mean P T b ≤ ((2 : ℝ)^c.K + c.C + A) * decay (sigma θ) T.card * I.total g T := by
  have hp' : ∀ x, 0 ≤ P x ∧ P x ≤ 1 := fun x =>
    ⟨θ.p_pos.le.trans (hp x).1, (hp x).2.trans (sub_le_self _ θ.p_pos.le)⟩
  have hm := siteMean_mono (f := fun w => (maskMax T I.l I.n b w : ℝ))
    (g := fun w => (2 : ℝ)^c.K * (hits I T b w).card + E.cost I w +
      A * decay (sigma θ) T.card * I.total g T) hp' E.ambient h
  rw [maskMean_enlarge P b he.inside, mean_add, mean_add, siteMean_const_mul,
    siteMean_const] at hm
  refine hm.trans ?_
  have hwt := Window.base_le_total hg I hi.1
  have hh := (hits_mean_on hp he.inside b).trans
    (mul_le_mul_of_nonneg_right ((Window.length_le hg I).trans hwt)
      (decay_pos _ _).le)
  have hs := he.average.trans
    (mul_le_mul_of_nonneg_left hwt (mul_nonneg c.pos.le (decay_pos _ _).le))
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (2 : ℝ)^c.K by positivity)) hs) le_rfl).trans ?_
  exact le_of_eq (by ring)

/-- The coefficient of the recursive contribution is independent of C. -/
theorem recurrence (h : Inputs θ c t D P g b) (ht : 0 < t)
    (hs : Stability θ c) (hp : ∀ x, θ.p ≤ P x ∧ P x ≤ 1-θ.p) (hi : I.valid D T)
    (hl : c.cutoff < I.n) (hn : ¬ HasRun T c.K) (hc : Antitone C) (hC : ∀ s, 0 ≤ C s)
    (ih : ∀ J : Window, J.n < I.n → ∀ W, J.valid D W → Bound θ C P g b J W) :
    I.mean P T b ≤
      (overhead θ c t + recursiveCost θ c * decay (stepRate θ c.K) T.card * C (T.card+1)) *
        decay (sigma θ) T.card * I.total g T := by
  obtain ⟨E, he, hL⟩ := h.decompose I T hi hl hn
  refine (average hp hi h.lower he _
    (pointwise h ht hs hi hn hc hC ih he hL)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Window.total_nonneg h.lower _ _)
  apply mul_le_mul_of_nonneg_right _ (decay_pos _ _).le
  have h₁ : 0 ≤ (2 : ℝ)^c.cutoff := by positivity
  have h₂ := mul_nonneg (decay_pos (stepRate θ c.K) T.card).le (hC (T.card+1))
  unfold overhead remainder recursiveCost
  linarith only [h₁, h₂]

theorem bounded_case (hp : ∀ x, θ.p ≤ P x ∧ P x ≤ 1-θ.p)
    (hi : I.valid D T) (hg : ∀ x, 1 ≤ g x) (hl : I.n ≤ c.cutoff) (b : Bool) :
    I.mean P T b ≤ (2 : ℝ)^c.cutoff * decay (sigma θ) T.card * I.total g T := by
  refine (maskMean_base hp T I.l I.n b).trans ?_
  rw [mul_comm (I.n : ℝ), ← mul_assoc]
  have hq := q_pos θ
  exact mul_le_mul
    (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        ((Nat.sub_le I.n 1).trans hl)) (q_le_decay θ _) (by positivity) (by positivity))
    ((Window.length_le hg I).trans (Window.base_le_total hg I hi.1))
    (Nat.cast_nonneg _) (mul_nonneg (by positivity) (decay_pos _ _).le)

/-- Induction on length, simultaneous over all admissible masks. -/
theorem induction_on_length (h : Inputs θ c t D P g b) (ht : 0 < t)
    (hs : Stability θ c) (hp : ∀ x, θ.p ≤ P x ∧ P x ≤ 1-θ.p)
    (hc : Budget (overhead θ c t) (recursiveCost θ c) (stepRate θ c.K) C) :
    ∀ I : Window, ∀ T, I.valid D T → Bound θ C P g b I T := by
  obtain ⟨ha, hb, hd⟩ := overhead_bounds θ c t
  have hC : ∀ s, 0 ≤ C s := fun s => (zero_le_one.trans ha).trans (hc.lower s)
  suffices hh : ∀ n, ∀ I : Window, I.n = n → ∀ T, I.valid D T → Bound θ C P g b I T from
    fun I => hh I.n I rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I hn T hi
    have lift {M : ℝ} (hM : M ≤ C T.card)
        (hw : I.mean P T b ≤ M * decay (sigma θ) T.card * I.total g T) :
        Bound θ C P g b I T :=
      hw.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hM (decay_pos _ _).le) (Window.total_nonneg h.lower _ _))
    rcases le_or_gt I.n c.cutoff with hl | hl
    · exact lift (hb.trans (hc.lower _)) (bounded_case hp hi h.lower hl b)
    by_cases hr : HasRun T c.K
    · exact lift (hd.trans (hc.lower _))
        (progression_case h.lower h.progressions h.exposed hi hr)
    exact lift (hc.closes _)
      (recurrence h ht hs hp hi hl hr hc.antitone hC
        (fun J hj => ih J.n (hj.trans_eq hn) J rfl))

/-! ## Applying progression stability with a common enlarged constant -/

def Scale.enlarge (c : Scale) (M : ℝ) : Scale :=
  ⟨c.K, c.positive, c.cutoff, max c.C M, c.one.trans (le_max_left _ _)⟩

theorem Scale.le_enlarge (c : Scale) (M : ℝ) : c.C ≤ (c.enlarge M).C :=
  le_max_left _ _

theorem Factor.natural (F : Factor) :
    ∃ a : ℕ, WeightEqual.Longest (WeightedPoset.support F.H.weight) a F.d F.l := by
  obtain ⟨a, _, ha⟩ := mem_image.mp (F.run.first F.positive)
  refine ⟨a, F.run.1, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := WeightEqual.mem_prog.mp hx
    obtain ⟨v, hv, he⟩ := mem_image.mp (F.run.2 i hi)
    rw [← ha] at he
    have hv' : v = a + i * F.d := by exact_mod_cast he
    exact hv' ▸ hv
  · intro b d k hd hsub
    apply F.longest k
    refine ⟨b, d, hd, ?_⟩
    intro i hi
    exact mem_image.mpr ⟨_, hsub (WeightEqual.mem_prog.mpr ⟨i, hi, rfl⟩), by simp⟩

theorem stable_scale (θ : Params) : ∃ M : ℝ, ∀ c : Scale, Stability θ (c.enlarge M) := by
  obtain ⟨M, _, hm⟩ := WeightStability.stability (sigma θ / 100)
    (div_pos (sigma_pos θ) (by norm_num))
  refine ⟨M, ?_⟩
  intro c F
  obtain ⟨a, ha⟩ := F.natural
  rw [supp_card]
  exact (hm F.H.carrier F.H.weight F.H.positive a F.d F.l ha).trans
    (add_le_add le_rfl (le_max_right _ _))

theorem Piece.Inside.enlarge {p : Piece} (h : p.Inside c I) (M : ℝ) :
    p.Inside (c.enlarge M) I :=
  ⟨h.positive, h.projection, ⟨h.cover.inside,
    fun x => (h.cover.count x).trans (c.le_enlarge M)⟩, h.length⟩

theorem Family.grouped.enlarge {L : Family} {label : ℕ → ℕ}
    (h : L.grouped θ c I g label) (hg : ∀ x, 1 ≤ g x) (M : ℝ) :
    L.grouped θ (c.enlarge M) I g label := by
  intro k a e he
  refine (h k a e he).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Window.weight_nonneg hg _)
  unfold price
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (c.le_enlarge M) (by positivity)) (by positivity)

theorem Charges.Local.enlarge {Q : Charges H} {n : ℕ} (h : Q.Local c.C n) (M : ℝ) :
    Q.Local (c.enlarge M).C n := by
  refine ⟨?_, h.multiplicity⟩
  intro j
  exact (h.padding j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (c.le_enlarge M) (by positivity)) (Nat.cast_nonneg _))

theorem Charges.item_nonneg (Q : Charges H) (v : ℝ) (i : ℕ) : 0 ≤ Q.item v i :=
  mul_nonneg (decay_pos _ _).le (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem Allocation.Local.enlarge {L : Allocation H} (h : L.Local θ c t I T P g b E w)
    (hg : ∀ x, 1 ≤ g x) (M : ℝ) : L.Local θ (c.enlarge M) t I T P g b E w := by
  refine ⟨h.covered, ?_, h.errors.enlarge M, h.padding.enlarge M,
    ⟨fun i hi => (h.long.contained i hi).enlarge M, h.long.long, h.long.step,
     h.long.packing.enlarge hg M⟩,
    ⟨fun i hi => (h.short.contained i hi).enlarge M, h.short.short,
     h.short.packing.enlarge hg M⟩⟩
  intro i hi
  refine (h.product i hi).trans ?_
  unfold Allocation.price
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  apply mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (c.le_enlarge M) (decay_pos _ _).le)
  apply add_nonneg (Charges.item_nonneg _ _ _)
  split
  · exact Charges.item_nonneg _ _ _
  · exact le_rfl

theorem Inputs.enlarge (h : Inputs θ c t D P g b) (M : ℝ) :
    Inputs θ (c.enlarge M) t D P g b := by
  refine ⟨h.lower, ?_, ?_, ?_⟩
  · intro I T hi k hk a d hr hd
    refine (h.progressions I T hi k hk a d hr hd).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Window.weight_nonneg h.lower _)
    exact mul_le_mul_of_nonneg_right (c.le_enlarge M) (Real.rpow_nonneg (by norm_num) _)
  · intro I T hi hsep
    refine (h.exposed I T hi hsep).trans ?_
    apply mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (c.le_enlarge M) (Nat.cast_nonneg _))
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (pow_nonneg (q_pos θ).le _)
  · intro I T hi hl hn
    obtain ⟨E, he, hL⟩ := h.decompose I T hi hl hn
    refine ⟨E, ⟨he.inside, he.positive, ?_, he.controls⟩, ?_⟩
    · intro x hx
      exact (he.mean x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (c.le_enlarge M) (decay_pos _ _).le)
        (zero_le_one.trans (h.lower x)))
    intro w H ha
    obtain ⟨L, hl⟩ := hL w H ha
    exact ⟨L, hl.enlarge h.lower M⟩

/-! ## Applying the uniform estimate to the finite pilot law -/

variable {ε A : ℝ}

theorem uniform_of_stability (ht : 0 < t) (hs : Stability θ c) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (D : Finset ℤ) (P : Profile) (g : ℤ → ℝ) (b : Bool),
        (∀ x, θ.p ≤ P x ∧ P x ≤ 1-θ.p) → Inputs θ c t D P g b →
          ∀ (I : Window) (T : Finset ℤ), I.valid D T →
            I.mean P T b ≤ M * decay (sigma θ) T.card * I.total g T := by
  have ha := (overhead_bounds θ c t).1
  obtain ⟨m, hm⟩ := coefficient_exists ha (recursiveCost_lower θ c) (step_pos θ c.positive)
  refine ⟨coeff (overhead θ c t) (recursiveCost θ c) m 0,
    (zero_le_one.trans ha).trans (hm.lower _), ?_⟩
  intro D P g b hp h I T hi
  have hh := induction_on_length h ht hs hp hm I T hi
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hm.antitone (Nat.zero_le T.card)) (decay_pos _ _).le)
    (Window.total_nonneg h.lower _ _))

theorem uniform (θ : Params) (c : Scale) (ht : 0 < t) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (D : Finset ℤ) (P : Profile) (g : ℤ → ℝ) (b : Bool),
        (∀ x, θ.p ≤ P x ∧ P x ≤ 1-θ.p) → Inputs θ c t D P g b →
          ∀ (I : Window) (T : Finset ℤ), I.valid D T →
            I.mean P T b ≤ M * decay (sigma θ) T.card * I.total g T := by
  obtain ⟨u, hu⟩ := stable_scale θ
  obtain ⟨M, hm, hh⟩ := uniform_of_stability ht (hu c)
  exact ⟨M, hm, fun D P g b hp h => hh D P g b hp (h.enlarge u)⟩
/-- The scale, decay exponent and expectation bound are chosen before
    the experiment length. The local weight may depend on the experiment
    and color. Progression stability supplies a uniform enlargement of C. -/
def Hypotheses (ε A : ℝ) (θ : Params) : Prop :=
  ∃ (c : Scale) (t B : ℝ), 0 < t ∧ 0 ≤ B ∧
    ∀ n : ℕ, ∃ R ≥ n, ∀ (X : Pilot) (b : Bool),
      X.Stationary → InRange θ X → Tests ε A θ R b X →
      ∃ G : Profile → ℝ, X.expect G ≤ B ∧
        ∀ ω ∈ X.support, Inputs θ c t (sites 0 (n+1)) (X.profile ω)
          (fun x => G (translate x (X.profile ω))) b

theorem masks (h : Hypotheses ε A θ) : MaskTransferAt ε A θ := by
  obtain ⟨c, t, B, ht, hb, h⟩ := h
  obtain ⟨M, hm, hu⟩ := uniform θ c ht
  refine ⟨M, B, (2 : ℝ) ^ (-sigma θ), hm, hb, Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (sigma_pos θ)), ?_⟩
  intro n
  obtain ⟨R, hr, hR⟩ := h n
  refine ⟨R, hr, ?_⟩
  intro X b hstat hp htests
  obtain ⟨G, hg, hw⟩ := hR X b hstat hp htests
  refine ⟨G, hg, ?_⟩
  intro ω hω T l N h₀ hn hsub
  have ht' := hu _ _ _ _ (hp ω hω) (hw ω hω) ⟨l,N⟩ T ⟨h₀,hn,hsub⟩
  simpa only [Window.total, Window.at_origin, Window.move, Window.mean, decay_pow] using ht'

theorem weighted (h : Hypotheses ε A θ) : WeightedTransferAt ε A θ := by
  obtain ⟨M, B, r, hm, hb, hr, _, h⟩ := masks h
  refine ⟨M * r, B, mul_nonneg hm hr.le, hb, ?_⟩
  intro n
  obtain ⟨R, hR, he⟩ := h n
  refine ⟨R, hR, ?_⟩
  intro X b hs hv ht
  obtain ⟨G, hg, hw⟩ := he X b hs hv ht
  refine ⟨G, hg, ?_⟩
  intro ω hω
  simpa only [maskMean_zero, card_singleton, pow_one, sum_singleton, add_zero] using
    hw ω hω {0} 0 (n + 1) (mem_singleton_self _) (Nat.succ_pos _) (by simp)

theorem transfer (h : Hypotheses ε A θ) : TransferAt ε A θ :=
  PilotTransfer.WeightedTransferAt.transfer (weighted h)

theorem transfer_all (h : ∃ ε₀ A₀ : ℝ, 0 < ε₀ ∧ ∀ ε A : ℝ, 0 < ε → ε < ε₀ → A₀ < A →
    ∀ θ : Params, Hypotheses ε A θ) : Transfer := by
  obtain ⟨ε₀, A₀, he, h⟩ := h
  exact ⟨ε₀, A₀, he, fun ε A hp he ha θ => transfer (h ε A hp he ha θ)⟩

#print axioms Allocation.Local.bound
#print axioms recurrence
#print axioms induction_on_length
#print axioms stable_scale
#print axioms uniform
#print axioms masks
#print axioms weighted
#print axioms transfer
#print axioms transfer_all
end MaskInduction
