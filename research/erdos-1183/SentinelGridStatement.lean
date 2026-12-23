import SentinelGridSlow
import RealizedLabelsRead
import MonitorMergeCatalog

/-!
# Auxiliary bound on the schedules of a finite experiment

A main regular ordinary word in a fitted window is a full marker word.
A repeat at the finer segment cutoff would force a repeat in its regular
projection. Thus the marker experiment supplies the very same records
used to choose the grid. The resulting list bound holds simultaneously
for every schedule describing the realized coordinates and every list
of at most k m² upper classes. The required record count is supplied
through the finite marker word hypotheses.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelGrid
open Finset RealizedLabels
open scoped Classical

def realKey {σ γ : Type} (S : GeoLabel.Schedule) (M : GeoLabel.Table σ γ) [Fintype σ]
    (L : ℝ) (N m : ℕ) : Sites N (slow S M) → Set (Sites N (slow S M)) :=
  upper S M (index L m)

variable {σ γ V U : Type} [Fintype σ]
  {S : GeoLabel.Schedule} {M : GeoLabel.Table σ γ}
  {N d k m x₀ C M₀ : ℕ} {L a : ℝ}
  {E : MarkerReal.Experiment (Sites N (slow S M))}
  [DecidableEq (Sites N (slow S M))]
  {Q P : ℕ → ℕ} {W : WindowMoment.Schedule V U d k}
  {F : GeoLabel.Aux (Slow S M)} {hC : 9 ≤ C}
  {X : RealizedLabels.Draw S M N C}

omit [DecidableEq (Sites N (slow S M))] in
theorem no_repetition {x : ℕ} {u : ℝ}
    (hs : E.slow = site N (slow S M)) (hu : E.upper = upper S M)
    (hl : lowCut m ≤ u)
    (hr : Function.Injective (fun i : Fin k =>
      upper S M u (site N (slow S M) (x+i.val*d)))) :
    ¬ E.repeated ⟨m,x,d,k,0,k⟩ := by
  rintro ⟨i,j,hij,hj,he⟩
  have hi : i < k := hij.trans hj
  change E.upper (lowCut m) (E.slow (x+i*d)) =
    E.upper (lowCut m) (E.slow (x+j*d)) at he
  rw [hu,hs] at he
  have he' : (⟨i,hi⟩ : Fin k) = ⟨j,hj⟩ := hr (upper_mono S M hl he)
  exact hij.ne (congrArg Fin.val he')

theorem recorded (H : Matches S M F Q P N x₀ m L W)
    (hE : MonitorMerge.Complete E) (hN : E.N = N)
    (hs : E.slow = site N (slow S M)) (hu : E.upper = upper S M)
    (hm : E.M ≤ m) (hk : 2 ≤ k) (hd : ForcedWord.AtScale m d)
    (ho : ∀ x, W.regular x → E.c.ordinary m (x₀+x.val) d k)
    (hw : E.c.Main m k) :
    ∀ x, W.regular x → ∃ w : E.W, (E.word w).line.scale = m ∧
      ∀ i : Fin k, row S M N x₀ x i ∈ (E.word w).line.sites := by
  intro x hx
  let r : MarkerReal.Run := ⟨m,x₀+x.val,d,k,0,k⟩
  have hv : r.Valid E.c E.N E.M := by
    refine ⟨hm,hk,hw,hd,?_,ho x hx⟩
    rw [hN]
    exact fun z hz => position_lt H.fit x ⟨z,hz⟩
  have hn : ¬ E.repeated r :=
    no_repetition (x := x₀+x.val) (d := d) hs hu H.low (H.regular x hx)
  let r' : E.X := ⟨r,mem_filter.mpr ⟨hE r hv (Nat.zero_add k).le,hv,hn⟩⟩
  refine ⟨E.base r',rfl,fun i => ?_⟩
  change row S M N x₀ x i ∈ (range (E.base r').val.len).image (E.base r').val.letter
  refine mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,?_⟩
  exact (E.at_full r' i.isLt).trans (congrFun hs _)

theorem schedule_frequency (H : Matches S M (selected S M hC X) Q P N x₀ m L W)
    (hE : MonitorMerge.Complete E) (hN : E.N = N)
    (hs : E.slow = site N (slow S M)) (hu : E.upper = upper S M)
    (hm : E.M ≤ m) (hk : 2 ≤ k) (hd : ForcedWord.AtScale m d)
    (ho : ∀ x, W.regular x → E.c.ordinary m (x₀+x.val) d k)
    (hα : E.c.α ≤ 1/100000) (ha : E.c.lower = a)
    (hg : Uniform (fromWords E.word (realKey S M L N)) a L M₀ X) (hm' : M₀ ≤ m)
    (hdy : ((2^S.dy:ℕ):ℝ) ≤ RealizedLabels.threshold m)
    (hH : W.H = SentinelGrid.threshold m) (hw : W.main → E.c.Main m k) :
    W.main → FrequentBound W.regular W.upper m W.H := by
  intro h
  have hr := hw h
  have he : a*m ≤ k := by rw [← ha]; exact hr.1
  rw [hH]
  exact RealizedLabels.frequent (T := fromWords E.word (realKey S M L N))
    H (fun _ => rfl) hdy hg hm' hd he (cap_of_parameter hα hr.2)
    (recorded H hE hN hs hu hm hk hd ho hr)


def Controls (S : GeoLabel.Schedule) (M : GeoLabel.Table σ γ)
    (E : MarkerReal.Experiment (Sites N (slow S M))) (L : ℝ) (hC : 9 ≤ C)
    (X : RealizedLabels.Draw S M N C) : Prop :=
  ∀ {V U : Type} {Q P : ℕ → ℕ} {x₀ m d k : ℕ} {W : WindowMoment.Schedule V U d k},
    Matches S M (selected S M hC X) Q P N x₀ m L W →
    E.M ≤ m → 2 ≤ k → ForcedWord.AtScale m d → E.c.Main m k →
    (∀ x, W.regular x → E.c.ordinary m (x₀+x.val) d k) →
    FrequentBound W.regular W.upper m (SentinelGrid.threshold m)

theorem controls (hE : MonitorMerge.Complete E) (hN : E.N = N)
    (hs : E.slow = site N (slow S M)) (hu : E.upper = upper S M)
    (hα : E.c.α ≤ 1/100000) (ha : E.c.lower = a)
    (hg : Uniform (fromWords E.word (realKey S M L N)) a L E.M X)
    (hdy : ∀ m ≥ E.M, ((2^S.dy:ℕ):ℝ) ≤ RealizedLabels.threshold m) :
    Controls S M E L hC X := by
  intro V U Q P x₀ m d k W H hm hk hd hr ho
  have he : a*m ≤ k := by rw [← ha]; exact hr.1
  exact RealizedLabels.frequent (T := fromWords E.word (realKey S M L N))
    H (fun _ => rfl) (hdy _ hm) hg hm hd he (cap_of_parameter hα hr.2)
    (recorded H hE hN hs hu hm hk hd ho hr)

#print axioms no_repetition
#print axioms recorded
#print axioms schedule_frequency
#print axioms controls

end SentinelGrid
