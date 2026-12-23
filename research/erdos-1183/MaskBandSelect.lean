import MaskBandLight
import MaskBandMoves
import MaskBandPadding

/-!
# Choosing the terminal band

For a level with at least K active atoms, use the actual complete
enumeration of the charged cells and a fixed longest progression for
each persistent factor. With the local bound J(U) ≤ L^.0005 and
k = log₂ L ≥ 200, a terminal identifier satisfying Stop exists.
All decreases are strict and preserve the two explicit loss bounds.

This selection is local to a level. No probability estimates, choice
of assigned ideals, or bounds for clean-window means enter the proof.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel LevelProduct
open scoped Classical
noncomputable section

namespace MaskInduction.Band

variable {H : Candidate} {t k d i j₀ j : ℕ} {κ : ℝ}
    {B : Cells H d} {S : Finset ℕ} {R : Selection B S}
    {p : ℕ → MaskInduction.Factor} {c : Scale}

/-- The high starting case ends at a band where the light test holds.
A critical factor there has either a persistent dominant step or a
dominant class of sufficiently small total span. -/
structure Settled (R : Selection B S) (p : ℕ → MaskInduction.Factor)
    (c : Scale) (κ : ℝ) (t k i j₀ : ℕ) : Prop where
  mem : i ∈ S
  terminal : (R.choice i).isSome = true
  level : (R.cell i).At t
  rule : Rule H t c.K (R.band i)
  light : Light H t d κ (R.band i)
  critical : Critical c (p i) → (p i).d < 2^(R.band i+1) ∧
    (2^(R.band i) ≤ d*(p i).d ∨ (p i).d*(p i).z^6 < 2^R.band i)
  loss : Loss k j₀ (R.band i) (count H t (R.band i))

theorem descend (hb : B.Complete) (hr : Full R)
    (ha : ∀ i ∈ S, (p i).H = persistent H (R.cell i).H)
    (ht : t ≤ Fintype.card H.carrier) (hcut : 800 ≤ κ * Real.sqrt d)
    (hs : (J (U H.carrier t):ℝ) ≤ ((2^k:ℕ):ℝ)^(0.0005:ℝ))
    (hrule : Rule H t c.K j) (hloss : Loss k j₀ j (count H t j)) :
    ∃ i, Settled R p c κ t k i j₀ := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hl : Light H t d κ j
    · obtain ⟨i,hi,hq,ht',he⟩ := hr.leaf hb ht hrule.occupied
      subst j
      by_cases hdone : Critical c (p i) →
          2^(R.band i) ≤ d*(p i).d ∨ (p i).d*(p i).z^6 < 2^R.band i
      · exact ⟨i,hi,hq,ht',hrule,hl,fun hc =>
          ⟨hc.step_lt hi ht' (ha _ hi) hrule,hdone hc⟩,hloss⟩
      push_neg at hdone
      obtain ⟨hc,hd,hspan⟩ := hdone
      obtain ⟨l,hle,hr',hloss'⟩ := hc.descend hi ht' (ha _ hi) hrule hd hspan hs hloss
      exact ih l hle hr' hloss'
    obtain ⟨l,hle,hr',hm,hcost⟩ := hrule.light_move B.positive hcut hl
    exact ih l hle hr' (hloss.light hrule.pos (by omega) hcost)

theorem Settled.high (h : Settled R p c κ t k i j₀)
    (hs : (J (U H.carrier t):ℝ) ≤ ((2^k:ℕ):ℝ)^(0.0005:ℝ))
    (hstart : 0.98 * (k:ℝ) ≤ j₀) :
    0.975 * (k:ℝ) ≤ R.band i := by
  have hc : count H t (R.band i) ≤ J (U H.carrier t) :=
    (count_le_active _ _ _).trans (Nat.le_of_succ_le (J_lower _))
  exact h.loss.high hstart (lg_cap h.rule.pos ((Nat.cast_le.mpr hc).trans hs))

theorem Settled.stop (h : Settled R p c κ t k i j₀)
    (ha : (p i).H = persistent H (R.cell i).H)
    (htop : Top H t k) (hk : 200 ≤ k)
    (hs : (J (U H.carrier t):ℝ) ≤ ((2^k:ℕ):ℝ)^(0.0005:ℝ))
    (hfirst : First H t c.K j₀) (hstart : 0.98 * (k:ℝ) ≤ j₀) :
    Stop R p c κ t k i j₀ := by
  have hb := htop.maximal h.rule.occupied
  have hj : 0.96 * (k:ℝ) ≤ R.band i := by
    linarith only [h.high hs hstart,Nat.cast_nonneg (α := ℝ) k]
  exact ⟨h.mem,h.terminal,h.level,hfirst,hb,dyadic_le.mpr hj,
    terminal_pad h.mem h.level h.terminal hk hs hj,terminal_bound h.terminal hb,
    h.loss.log_sq h.rule.pos (count_lt_z h.mem h.level ha).le,
    .inr ⟨h.rule,h.light,h.critical⟩⟩

/-- If the K-th band is below L^.98, the top band has fewer than
K atoms and no higher atoms. Its padding is sufficient for any
long progression in the chosen leaf. -/
theorem early (hb : B.Complete) (hr : Full R)
    (ha : ∀ i ∈ S, (p i).H = persistent H (R.cell i).H)
    (ht : t ≤ Fintype.card H.carrier) (htop : Top H t k) (hk : 200 ≤ k)
    (hs : (J (U H.carrier t):ℝ) ≤ ((2^k:ℕ):ℝ)^(0.0005:ℝ))
    (hfirst : First H t c.K j₀) (hstart : (j₀:ℝ) < 0.98 * k) :
    ∃ i, Stop R p c κ t k i j₀ := by
  obtain ⟨i,hi,hq,ht',he⟩ := hr.leaf hb ht htop.1
  have hjk : j₀ < k := by
    have hh : (j₀:ℝ) < k := by linarith only [hstart,Nat.cast_nonneg (α := ℝ) k]
    exact_mod_cast hh
  have hsmall : count H t k < c.K :=
    lt_of_le_of_lt (count_anti H t hjk) hfirst.2
  have hj : 0.96 * (k:ℝ) ≤ R.band i := by
    rw [he]
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hcost := (top_pad hi ht' hq (ha _ hi) hk hs he hstart).2
  refine ⟨i,hi,hq,ht',hfirst,he.le,dyadic_le.mpr hj,
    terminal_pad hi ht' hq hk hs hj,terminal_bound hq he.le,?_,
    .inl ⟨he,by rw [he]; exact htop.2,by rw [he]; exact hsmall,hcost⟩⟩
  rw [he,log_ratio]
  exact le_trans (sub_nonpos.mpr (Nat.cast_le.mpr hjk.le)) (by positivity)

/-- Selection for one level, simultaneously retaining the first band
for the step estimate and the selected terminal identifier. -/
theorem select (hb : B.Complete) (hr : Full R)
    (ha : ∀ i ∈ S, (p i).H = persistent H (R.cell i).H)
    (ht : t ≤ Fintype.card H.carrier) (hK : c.K ≤ (U H.carrier t).card)
    (htop : Top H t k) (hk : 200 ≤ k)
    (hs : (J (U H.carrier t):ℝ) ≤ ((2^k:ℕ):ℝ)^(0.0005:ℝ))
    (hcut : 800 ≤ κ * Real.sqrt d) :
    ∃ i j₀, Stop R p c κ t k i j₀ := by
  obtain ⟨j₀,hfirst⟩ := first_exists c.positive hK
  rcases lt_or_ge (j₀:ℝ) (0.98 * k) with hstart | hstart
  · obtain ⟨i,hi⟩ := early (κ := κ) hb hr ha ht htop hk hs hfirst hstart
    exact ⟨i,j₀,hi⟩
  obtain ⟨i,hi⟩ := descend hb hr ha ht hcut hs hfirst.rule (Loss.start k j₀ hfirst.rule.pos)
  exact ⟨i,j₀,hi.stop (ha i hi.mem) htop hk hs hfirst hstart⟩

#print axioms descend
#print axioms Settled.high
#print axioms early
#print axioms select
end MaskInduction.Band
