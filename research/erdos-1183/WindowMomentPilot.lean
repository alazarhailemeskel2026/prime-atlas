import WindowMomentBounds
import PilotTransferDefs

/-!
# From the regular moment to a finite pilot window

The normalizing power of two belongs to the product of position
probabilities. Both the regular and complementary sums use the full
number of starts as denominator. An exceptional event for remote
crossings may be charged separately. The good-event estimate on the
complementary part is an input from the balance and incidence bounds.
For the shortest lengths there is a direct estimate without moments.

The final inequalities are for PilotTransfer.windowFailure in a fixed
finite experiment, before taking the mean over origins.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

open PilotTransfer

def pilotLaw (X : Pilot) : Law X.Ω :=
  ⟨X.support, X.weight, X.nonneg, X.total⟩

theorem pilot_prob (X : Pilot) (E : Profile → Prop) :
    X.prob E = (pilotLaw X).prob (fun w => E (X.profile w)) := rfl

/-- The doubled one-site factors, indexed by all starts and positions. -/
def site (X : Pilot) (b : Bool) (d k : ℕ) (x : ℤ)
    (i : Fin d) (j : Fin k) (w : X.Ω) : ℝ :=
  2 * colorProb b (X.profile w (x + i.val + ↑(j.val * d)))

/-- Select a set of starts. In the moment this set consists of all
ordinary regular words. -/
def selected (X : Pilot) (b : Bool) (d k : ℕ) (x : ℤ) (R : Fin d → Prop)
    (i : Fin d) (w : X.Ω) : ℝ :=
  (∏ j, site X b d k x i j w) * ind R i

theorem word_eq (X : Pilot) (b : Bool) (d k : ℕ) (x : ℤ) (i : Fin d) (w : X.Ω) :
    (∏ j, site X b d k x i j w) = (2 : ℝ) ^ k * ap b d k (x + i.val) (X.profile w) := by
  unfold site ap
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Fin.prod_univ_eq_prod_range (fun j => colorProb b (X.profile w (x + i.val + ↑(j * d)))) k]

/-- The regular and complementary parts add to the full scaled window. -/
theorem split_window (X : Pilot) (b : Bool) (d k : ℕ) (x : ℤ)
    (R : Fin d → Prop) (w : X.Ω) :
    average (selected X b d k x R) w +
      average (selected X b d k x (fun i => ¬R i)) w =
      (2 : ℝ) ^ k * window b d k x (X.profile w) / d := by
  unfold average window
  rw [Fintype.card_fin, ← add_div, ← sum_add_distrib, mul_sum,
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold selected
  rw [word_eq]
  by_cases h : R i <;> simp [ind, h]

variable {θ : Params} {X : Pilot} {b : Bool} {d k N : ℕ} {x : ℤ}

/-- A window contained in the finite interval uses only pilot values
guaranteed by the two-valued condition. -/
theorem site_bounds (hX : TwoValuedOn θ N X) (hx : 0 ≤ x)
    (hfit : x + (windowSpan d k : ℤ) ≤ N)
    (i : Fin d) (j : Fin k) {w : X.Ω} (hw : w ∈ X.support) :
    0 ≤ site X b d k x i j w ∧ site X b d k x i j w ≤ 2 := by
  have hnat : i.val + j.val * d < k * d := by
    calc
      _ < d + j.val * d := Nat.add_lt_add_right i.isLt _
      _ = (j.val + 1) * d := by rw [Nat.succ_mul, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_right d j.isLt
  have hh : (i.val : ℤ) + ↑(j.val * d) < (windowSpan d k : ℤ) := by
    unfold windowSpan
    exact_mod_cast hnat
  have hl : 0 ≤ x + i.val + ↑(j.val * d) := by omega
  have hu : x + i.val + ↑(j.val * d) < (N : ℤ) := by omega
  unfold site
  rcases hX w hw _ hl hu with e | e <;> rw [e] <;> cases b <;>
    simp only [colorProb, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith [θ.p_pos, θ.p_half]

theorem average_nonneg (hX : TwoValuedOn θ N X) (hx : 0 ≤ x)
    (hfit : x + (windowSpan d k : ℤ) ≤ N) (R : Fin d → Prop)
    {w : X.Ω} (hw : w ∈ X.support) :
    0 ≤ average (selected X b d k x R) w := by
  refine div_nonneg (sum_nonneg fun i _ => ?_) (by positivity)
  exact mul_nonneg (prod_nonneg fun j _ => (site_bounds hX hx hfit i j hw).1) (ind_nonneg R i)

theorem window_small (hX : TwoValuedOn θ N X) (hx : 0 ≤ x)
    (hfit : x + (windowSpan d k : ℤ) ≤ N) (hc : (2 : ℝ)^k ≤ θ.c1) (b : Bool) :
    X.prob (windowFailure θ b d k x) = 0 := by
  unfold Pilot.prob Pilot.expect
  apply sum_eq_zero
  intro w hw
  have hle : window b d k x (X.profile w) ≤ θ.c1 * d / (2 : ℝ) ^ k := by
    rw [le_div_iff₀ (by positivity), mul_comm _ ((2 : ℝ) ^ k)]
    unfold window
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range]
    calc
      _ ≤ ∑ _i : Fin d, θ.c1 := by
        apply sum_le_sum
        intro i _
        rw [← word_eq]
        refine le_trans ?_ hc
        simpa only [prod_const, card_univ, Fintype.card_fin] using
          (prod_le_prod (s := univ)
            (fun j _ => (site_bounds (b := b) hX hx hfit i j hw).1)
            (fun j _ => (site_bounds (b := b) hX hx hfit i j hw).2))
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hfail : ¬windowFailure θ b d k x (X.profile w) := not_lt_of_ge hle
  simp only [if_neg hfail, mul_zero]

variable {J A H K : Type} [Fintype A] [LinearOrder J]
    {t : ℕ} {B C L : ℝ} {D : J → ℝ} {stages : Finset J}
    {E : X.Ω → Prop} {R : Fin d → Prop} {Y : Data X.Ω (Fin d) J H K A t}

/-- The same inequality applies to the entire failure event or to
its restriction to windows with no remote crossings. -/
theorem Data.Valid.window_tail
    (hv : Y.Valid (pilotLaw X) (selected X b d k x R) E stages D B C)
    (hd : 0 < d) (hX : TwoValuedOn θ N X) (hx : 0 ≤ x)
    (hfit : x + (windowSpan d k : ℤ) ≤ N)
    (hL : 0 < L) (hsmall : B * (∏ j ∈ stages, D j) * C ^ t ≤ L ^ t)
    (hc : 1 + 2 * L ≤ θ.c1) {bad : X.Ω → Prop}
    (hrest : ∀ w ∈ X.support, E w → bad w →
      windowFailure θ b d k x (X.profile w) ∧
      average (selected X b d k x (fun i => ¬R i)) w ≤ 1) :
    (pilotLaw X).prob bad ≤ ((2 : ℝ) ^ t)⁻¹ + (pilotLaw X).prob (fun w => ¬E w) := by
  letI : NeZero d := ⟨hd.ne'⟩
  refine hv.exceptional hL hsmall (fun _ hw _ => average_nonneg hX hx hfit R hw) ?_
  intro w hw he hbad
  obtain ⟨hfail, hpart⟩ := hrest w hw he hbad
  have hfull : θ.c1 < (2 : ℝ) ^ k * window b d k x (X.profile w) / d := by
    rw [lt_div_iff₀ (Nat.cast_pos.mpr hd), mul_comm ((2 : ℝ) ^ k)]
    exact (div_lt_iff₀ (by positivity)).mp hfail
  rw [← split_window X b d k x R w] at hfull
  linarith

/-- Fixed-origin probability bound in the notation of the transfer.
Taking t = m² gives the claimed Markov term. -/
theorem Data.Valid.window_failure
    (hv : Y.Valid (pilotLaw X) (selected X b d k x R) E stages D B C)
    (hd : 0 < d) (hX : TwoValuedOn θ N X) (hx : 0 ≤ x)
    (hfit : x + (windowSpan d k : ℤ) ≤ N)
    (hL : 0 < L) (hsmall : B * (∏ j ∈ stages, D j) * C ^ t ≤ L ^ t)
    (hc : 1 + 2 * L ≤ θ.c1)
    (hrest : ∀ w ∈ X.support, E w →
      average (selected X b d k x (fun i => ¬R i)) w ≤ 1) :
    X.prob (windowFailure θ b d k x) ≤
      ((2 : ℝ) ^ t)⁻¹ + (pilotLaw X).prob (fun w => ¬E w) := by
  rw [pilot_prob]
  exact hv.window_tail hd hX hx hfit hL hsmall hc
    (fun w hw he hb => ⟨hb, hrest w hw he⟩)

#print axioms split_window
#print axioms site_bounds
#print axioms window_small
#print axioms Data.Valid.window_tail
#print axioms Data.Valid.window_failure

end WindowMoment
