import StageLawRectangle
import ForcedWordWindow
import WindowMomentLocal
import WindowMomentFixed
import ForcedWordRest

/-!
# Joint stage and sentinel kernels on a prescribed rectangle

All random quantities refer to a single product of the sequential
stage law with the independent sentinel law. The terminal message
is the entire raw history. A product of stage factors gives the
adjusted site mean, including every inactive visit. The conclusion
is the stochastic premise of the window schedule. The branch,
price and replacement hypotheses are deterministic and separate.
-/

set_option autoImplicit false
open Finset WindowMoment
open ForcedWord (joint adjusted stageMean restrictedPilot Calibrated)
open PilotTransfer (windowSpan)
open StageRaw (stageBlocks tau)
open scoped Classical
noncomputable section

namespace StageLaw.Program

variable {V V' D Q B Y : Type} {x m M d k N : ℕ} (P : Program V)
  (S : WindowMoment.Schedule D Q d k)
  {μ : Law (History ℕ V)} {r : P.Ready} {ν : Law Y}
  {w : History ℕ V × Y} {p q : ℝ}

theorem projected (p q : ℝ) (b s : Bool) :
    MonitorLists.factor (1-2*adjusted p q) b (some s) = stageMean p q b s := by
  rw [ForcedWord.stageMean_eq]
  cases b <;> cases s <;> simp [MonitorLists.factor,ForcedWord.orientation]

theorem amplitude (hp : p < 1/2^100) (hq : 0 < q) (hqp : q < p) :
    -1 < 1-2*adjusted p q ∧ 1-2*adjusted p q < 1 := by
  have ht := ForcedWord.adjusted_tiny hp hq hqp
  have hu := ForcedWord.adjusted_pos (hq.trans hqp) hq
    (hqp.trans (hp.trans (by norm_num)))
  constructor <;> linarith

theorem mean_projected (p q : ℝ) (b : Bool)
    (hf : x + windowSpan d k ≤ N) (hr : ∀ n < N, P.Route w.1 n) (i : Fin d) (l : Fin k) :
    (∏ j ∈ P.stages, P.term (1-2*adjusted p q) b x j i l w) =
      stageMean p q b (P.signs w.1 (x+i.val+l.val*d)) :=
  (P.mean_terms (w := w) _ b hf hr i l).trans (projected _ _ _ _)

/-- Only the label, terminal and factor fields enter the separated
sentinel estimate. No branch choices are needed for that estimate. -/
private def projection (Y : Type) (x t : ℕ) (c : ℝ) (b : Bool) :
    WindowMoment.Plan (History ℕ V × Y) ℕ Unit (History ℕ V) (History ℕ V) D Q d k t where
  message := P.message
  terminal := Prod.fst
  upper := S.upper
  label := S.label
  factor := P.term c b x
  keep _ _ := True
  retain _ _ _ _ := ∅
  scalar _ _ _ := 0
  nonneg _ _ _ := le_rfl

variable [LinearOrder V] {partition : ℝ → V → B}
  {c : ForcedWord.Config} {cl : ℕ → V' → D} {ξ : Y → V' → Option Bool}

theorem kernels
    (h : P.Laws (fun j => stageBlocks partition (2^j)) (fun j => tau (2^j) M))
    (hr : P.Runs r μ)
    (hpaths : ∀ w ∈ μ.support, ∀ n < N, P.Route w n)
    (hs : P.Compatible S partition M m x)
    (hf : x + windowSpan d k ≤ N)
    (H : Calibrated c p cl ν ξ) (v : ℕ → V')
    (hstart : c.start ≤ m) (hp : p < 1/2^100) (hq : 0 < q) (hqp : q < p)
    (ha : S.ρ = adjusted p q)
    (hu : ∀ i l, S.upper i l = cl m (v (x+i.val+l.val*d))) (b : Bool) :
    S.Kernels (restrictedPilot μ ν P.signs v ξ q) b x (m^2) P.stages
      P.message Prod.fst (P.term (1-2*adjusted p q) b x)
      (P.survives m x d k) (ForcedWord.overhead c p m (m^2*k))
      (fun j => Real.exp (loss M m k j)) := by
  have ht := amplitude hp hq hqp
  have he : adjusted p q ≤ 1/2 := (ForcedWord.adjusted_tiny hp hq hqp).le.trans (by norm_num)
  have hw (w : History ℕ V × Y) (hw : w ∈ (joint μ ν).support) :
      ∀ n < N, P.Route w.1 n := hpaths _ (mem_product.mp hw).1
  refine ⟨(ForcedWord.overhead_pos _ _ _ _).le,fun _ _ => (Real.exp_pos _).le,
    P.observed μ ν m x d k,?_,?_,?_,?_,?_⟩
  · intro w hmem i l
    rw [ha,P.mean_projected (w := w) p q b hf (hw w hmem) i l]
    exact ForcedWord.stageMean_lower he _ _
  · intro a
    refine H.window_distinct μ P.signs v hstart (hq.trans hqp) hq.le
      (hqp.trans_le (hp.le.trans (by norm_num))).le b x
      (P.projection S Y x (m^2) (1-2*adjusted p q) b) P.stages
      (fun _ _ _ _ => Iff.rfl) hu ?_ a
    exact fun w hmem => P.mean_projected (w := w) p q b hf (hw w hmem)
  · intro j _ i l w _
    exact (P.toSigning.entry_bounds ht b j (x+i.val+l.val*d) w).1.le
  · intro j _ i _ hij a l
    exact P.toSigning.entry_known μ ν hij (1-2*adjusted p q) b (x+a.val+l.val*d)
  · intro a j hj U hU hi
    exact P.stage_entries S h hr ν hs ht b a j hj U hU hi

#print axioms mean_projected
#print axioms kernels
end StageLaw.Program

end

/-!
# A local window witness on the realized stage law

The local witness uses the actual finite law, the earlier-stage
messages and the exceptional event on the whole rectangle. Its
deterministic inputs are the label geometry, row products, the
incidence payment and the short exceptional-start count. The two
sentinel assumptions are calibration and the forced-word tests.
-/

set_option autoImplicit false
open Finset WindowMoment
open PilotTransfer (windowSpan Params)
open ForcedWord (joint adjusted restrictedPilot Calibrated AtScale Supports Strong)
open StageRaw (stageBlocks tau)
open scoped Classical
noncomputable section

namespace StageLaw.Program
variable {V V' L D Q B Y : Type} [LinearOrder V] {x m M d k N K : ℕ}
  (P : Program V) (S : WindowMoment.Schedule D Q d k)
  {μ : Law (History ℕ V)} {r : P.Ready} {ν : Law Y}
  {p a A C : ℝ} {partition : ℝ → V → B}
  {c : ForcedWord.Config} {cl : ℕ → V' → D} {ξ : Y → V' → Option Bool}
  {θ : Params} {slow : ℕ → L} {regular : ℕ → ℕ → ℕ → ℕ → Prop} {D₀ : ℕ → ℝ}

theorem short_length (hk : k < 2*c.t m) : k ≤ m := by
  have ht : (k:ℝ) < 2*c.t m := by exact_mod_cast hk
  apply (Nat.cast_le (α := ℝ)).mp
  linarith [c.t_le m,mul_le_mul_of_nonneg_right c.α_le (Nat.cast_nonneg m)]

def localWindow
    (h : P.Laws (fun j => stageBlocks partition (2^j)) (fun j => tau (2^j) M))
    (hr : P.Runs r μ)
    (hpaths : ∀ w ∈ μ.support, ∀ n < N, P.Route w n)
    (hc : Cheap M) (hm : M ≤ m) (hs : P.Compatible S partition M m x)
    (hprice : ForcedWord.overhead c p m (m^2*k) ≤ 2)
    (hdefer : P.Bounds a K) (hcut : Cut a (2*c.B+1) K m)
    (hf : x + windowSpan d k ≤ N) (hd : AtScale m d) (hk : k < 2*c.t m)
    (H : Calibrated c p cl ν ξ) (v : ℕ → V')
    (H' : Supports c N slow p ν (fun y n => ξ y (v n)))
    (hstart : c.start ≤ m) (hp : p < 1/2^100) (hq : 0 < θ.p) (hqp : θ.p < p)
    (ha : S.ρ = adjusted p θ.p)
    (hu : ∀ i l, S.upper i l = cl m (v (x+i.val+l.val*d)))
    (hstrong : Strong p θ.p A) (hA : 1 ≤ A)
    (hR : ∀ w ∈ μ.support, P.Catalog c N slow regular w)
    (heq : ∀ i : Fin d, regular m (x+i.val) d k → S.regular i)
    (hordinary : ∀ i < d, c.ordinary m (x+i) d k)
    (hshort : (k:ℝ) < c.lower*m →
      ((univ.filter fun i => ¬S.regular i).card:ℝ) * 2^k ≤ d)
    (hg : S.Geometry) (hscale : S.Scales m D₀) (hlarge : 2^250 ≤ m)
    (ht : ∀ j, 2^j ≤ m → j ∈ P.stages)
    (hC : 0 < C) (hcost : CostBound (S.price (t := m^2)) C)
    (hlevel : 1 + 4*C ≤ θ.c1) (b : Bool)
    (hmon : ∀ w ∈ μ.support, P.Clear m (rectangle x d k) w →
      S.Monitored P.stages (fun i l j =>
        MonitorLists.factor (1-2*adjusted p θ.p) b (P.read j (x+i.val+l.val*d) w))) :
    ForcedWord.LocalWindow θ (restrictedPilot μ ν P.signs v ξ θ.p) b m x d k
      (ForcedWord.exception 1 m) := by
  have he := P.kernels S h hr hpaths hs hf H v hstart hp hq hqp ha hu b
  have hh := short_length hk
  have hβ : S.ρ ≤ (2:ℝ)^(-99:ℝ) := by
    rw [ha,Real.rpow_neg (by norm_num),show (99:ℝ) = ((99:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,← one_div]
    exact (ForcedWord.adjusted_tiny hp hq hqp).le
  have hl : k ≤ 2*c.h m := hk.le.trans (Nat.mul_le_mul_left _ (c.main_le_h (c.t_main hstart)))
  have hlog := hprice.trans_eq (Real.exp_log (by norm_num : (0:ℝ)<2)).symm
  refine S.localWindow hg he hβ (hscale.star hlarge ht) ?_ ?_ hC hcost hlog
    (cost := loss M m k) (fun _ _ => le_rfl) (hc.total hm hh _) hlevel ?_
    (P.tail hr ν hdefer hcut hd hl x)
  · intro w hw i
    have hw' := (mem_product.mp (show w ∈ (joint μ ν).support from hw)).1
    exact P.locked_terms (w := w) (amplitude hp hq hqp) b hf (hpaths w.1 hw') i
  · intro w hw he'
    exact hmon w.1 (mem_product.mp (show w ∈ (joint μ ν).support from hw)).1 he'
  · intro w hw he'
    have hw' := (mem_product.mp (show w ∈ (joint μ ν).support from hw)).1
    have hp' : p^2 ≤ 1 := by
      have hu : p ≤ 1 := hp.le.trans (by norm_num)
      exact pow_le_one₀ (hq.trans hqp).le hu
    refine H'.rest (μ := μ) (θ := θ) (s := P.signs) (R := S.regular)
      hp' hstrong hA hstart hd hf hk hordinary hshort hw ?_ b
    intro hmain i hi
    exact P.rest (w := w) (hpaths w.1 hw') (hR w.1 hw') hstart hd hf hordinary
      he' hmain i (fun hreg => hi (heq i hreg))

#print axioms localWindow
end StageLaw.Program

end
