import WindowMomentSchedule
import WindowMomentTrigger

/-!
# The monitored prefix as a product of stage factors

The input from the individual row is a bound on a compensated score
Y at a record through stage j. Multiplication by the positive factor
2^D gives the prefix cap at that start. Only the supplied-marker case
has a triggered test. Its strict inequality concerns this same full
product, with the compensation removed.

The finite set of stages can include an arbitrary suffix beyond the
window's collision horizon. It need not be the same for other tests.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

namespace Schedule
variable {V Q : Type} {d k t : ℕ} (S : Schedule V Q d k)


/-- The allowed positions are present at every stage of the prefix.
Ineligible factors equal one in the signing application. -/
def pref (T : Finset ℕ) (g : Fin d → Fin k → ℕ → ℝ) (x : Fin d) (j : ℕ) : ℝ :=
  ∏ r ∈ T.filter (fun r => r ≤ j), ∏ l ∈ univ \ S.omitted x, g x l r

def prefixCap (x : Fin d) (j : ℕ) : ℝ :=
  if S.i₀ < j then S.late x j
  else if S.supply x then S.B x + S.v / 2 else S.B x - S.poor

/-- These are pointwise statements on the realized signing history.
Only the last field may require the no-deferral event. -/
structure Monitored (T : Finset ℕ) (g : Fin d → Fin k → ℕ → ℝ) : Prop where
  bound : S.main → ∀ x, S.regular x → ∀ j < S.i₁,
    S.pref T g x j ≤ (2 : ℝ) ^ S.prefixCap x j
  trigger : S.main → ∀ x, S.regular x → S.supply x → ∀ j < S.i₁, j ≤ S.i₀ →
    (2 : ℝ) ^ (S.B x - S.u) < S.pref T g x j →
    Monitor.Balanced (fun l => g x l S.test) (univ \ S.omitted x) S.ρ S.v

variable {T : Finset ℕ} {g : Fin d → Fin k → ℕ → ℝ}

/-- Transfer a product identity on the record letters to the actual
position factors. Equality is used only at allowed positions. -/
theorem pref_of_letters {L : Type} {x : Fin d} {j : ℕ} {Y D : ℝ}
    (letter : ℕ → Fin k → L) (f : ℕ → L → ℝ)
    (hf : ∀ r ≤ j, ∀ l ∈ univ \ S.omitted x, g x l r = f r (letter r l))
    (h : (∏ r ∈ T.filter (fun r => r ≤ j),
      ∏ l ∈ univ \ S.omitted x, f r (letter r l)) = Y * (2 : ℝ) ^ D) :
    S.pref T g x j = Y * (2 : ℝ) ^ D := by
  refine Eq.trans ?_ h
  exact prod_congr rfl fun r hr =>
    prod_congr rfl fun l hl => hf r (mem_filter.mp hr).2 l hl

/-- For the individual monitor, γ is the incoming through-sum
exponent plus three times the row allowance. -/
theorem pref_bound {x : Fin d} {j : ℕ} {Y D γ : ℝ}
    (hp : S.pref T g x j = Y * (2 : ℝ) ^ D)
    (hy : Y ≤ 2 ^ γ) (hγ : γ + D ≤ S.prefixCap x j) :
    S.pref T g x j ≤ (2 : ℝ) ^ S.prefixCap x j := by
  rw [hp]
  refine (mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ (2 : ℝ) ^ D)).trans ?_
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ

/-- Any record type and realized score can be used at each x and j. -/
theorem monitored_of_scores
    (h : S.main → ∀ x, S.regular x → ∀ j < S.i₁, ∃ Y D γ : ℝ,
      S.pref T g x j = Y * (2 : ℝ) ^ D ∧ Y ≤ 2 ^ γ ∧ γ + D ≤ S.prefixCap x j)
    (ht : S.main → ∀ x, S.regular x → S.supply x → ∀ j < S.i₁, j ≤ S.i₀ →
      (2 : ℝ) ^ (S.B x - S.u) < S.pref T g x j →
      Monitor.Balanced (fun l => g x l S.test) (univ \ S.omitted x) S.ρ S.v) :
    S.Monitored T g := by
  refine ⟨?_, ht⟩
  intro hm x hr j hj
  obtain ⟨_, _, _, hp, hy, hγ⟩ := h hm x hr j hj
  exact S.pref_bound hp hy hγ

#print axioms pref_of_letters
#print axioms pref_bound
#print axioms monitored_of_scores

end Schedule
end WindowMoment
