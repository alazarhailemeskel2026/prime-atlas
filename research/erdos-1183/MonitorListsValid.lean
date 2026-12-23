import MonitorListsCatalogue
import LabelPrefixFixed
import MonitorExpPoly

/-!
# Uniform bounds for the simultaneous catalogue

The initial count is the incidence estimate *after* placing the
markers. The weaker count before placing them suffices for the crude
maximum height of a through sum. These two estimates have different
roles and use the same realized words.
-/

set_option autoImplicit false
open Finset MonitorExp StageRaw LocalDeletion.Marker.Data
open GeoLabel LabelTree
open scoped Classical
noncomputable section
namespace MonitorLists

variable {V L σ γ : Type} [DecidableEq L] [LinearOrder V] [Fintype V] [Fintype σ]
  {E : MarkerReal.Experiment L} {K : LabelPrefix.Keys L V E.N} (hK : K.slow = E.slow)
  {J : L → ℕ} {B : ℕ → E.H → ℝ} {ρ : ℝ} {S : Schedule} {M : Table σ γ}
  {f : ∀ d, ↥(E.piece d).keep → Fin (E.piece d).M}
  {n₀ m : ℕ} {p : Constants} {e : ℕ → ℝ} {b β ℓ C Z : ℝ}

theorem valid_at
    (R : Realization (levels (fun r v => E.upper r (K.forget v))))
    (hu : Nested E.upper) (H : LabelPrefix.Meaning K E.upper S M)
    (ret : RealizedLabels.Retained E.c S M)
    (ha : Classes.Actual E M) (hM : M.Sized b)
    (slow : Slow E.word B E.exceptional p ℓ e n₀)
    (marked : Conclusion E.word E.piece B E.exceptional p β ℓ e n₀ J f)
    (hm : 2^250 ≤ m) (h₀ : n₀ ≤ m) (he : e m ≤ m) (her : e m ≤ r m)
    (hU : E.c.U m ≤ 2*m) (hs : Covers m) (hv : Late.Volume K)
    (hc : LabelPrefix.Frame.fixedRate (Fintype.card σ) ≤ C)
    (hb : LabelPrefix.Frame.earlyRate (Fintype.card σ) b ≤ C)
    (hC : 102/100 * p.c + 1 + 4620 ≤ C) (hC' : 3080 ≤ C)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (h : MonitorExp.Bounds C m)
    (hp : (LabelPrefix.poly m:ℝ) ≤ (2:ℝ)^r m) :
    (catalogue E K hK J B (repeatCost p ℓ) ρ).Valid R.p C Z m := by
  refine Classes.Choices.valid
    (cls := readClass E.upper K.forget m) (lim := LabelPrefix.limit C m)
    hm hC' hv h (E.full_distinct K hK) hp ?_ ?_ ?_ ?_ ?_ ?_
  · intro a
    change -1 < (if a then 1-2*ρ else 1/2) ∧ (if a then 1-2*ρ else 1/2) < 1
    cases a
    · norm_num
    · simp only [if_true]
      constructor <;> linarith
  · exact Nat.le_log_of_pow_le (by decide) (late_stage_bounds hm).2.1
  · exact fun _ => Nat.pow_log_le_self 2 (Nat.ne_of_gt h.one)
  · exact Classes.catalogue_bound E M ha h.one hU hC'
  · intro k _ t _ u
    refine ((LabelPrefix.aligned E K hK).incidence E.exceptional J m k t marked h₀ u).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (add_le_add le_rfl her)
  · intro k _ t _ i hi
    exact LabelPrefix.fixed E K hK J k t R hu H ret ha hM slow
      ((by decide : 16 ≤ 2^250) |>.trans hm) h₀ he hU hs hi (hv i) hc hb hC

#print axioms valid_at
end MonitorLists
