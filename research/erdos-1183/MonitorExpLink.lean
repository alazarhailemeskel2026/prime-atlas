import MonitorExpServe
import MonitorExpPrepare
import MonitorListsStep
import LabelPrefixMarkers

/-!
# Linking the late tests to the maintained charges

The monitor at the test stage supplies the geometric information.
Only earlier charged sums determine inclusion in the late packet.
Keeping a site available at its initial stage is enough to verify
the marker-size condition after the omissions have been accounted for.
-/

set_option autoImplicit false
open Finset LabelPrefix StageRaw
open LocalDeletion.Marker.Data (Word target)
open LocalDeletion.Marker.Scale (need)
open scoped Classical
noncomputable section
namespace MonitorExp.Late

variable {V L W X β δ H₀ : Type} [Fintype X]
  {N m j i k lim : ℕ} {key : Keys L V N} {F : Family key W X} {G : LabelPrefix.Group F}
  {p : ℝ → V → β} {C E B : ℝ} {f : ℕ → V → ℝ} {cls : V → δ}

theorem from_charged (hm : 2 ^ 250 ≤ m) (hc : 3080 ≤ C)
    (hj : j ≤ triggerEnd m) (hi : lateStage m = i)
    (hv : Volume key) (hg : MonitorLists.Fixed G p i m C cls lim)
    (hpos : ∀ j v, 0 < f j v) (hy : MonitorLists.Charged G B m j f) :
    Ready G f B p C m i j :=
  ⟨hm,hc,hj,hi,hv,hg.short,hg.block,hpos,hy.total⟩

theorem same_stage (m : ℕ) : target m = lateStage m := by
  rw [target,lateStage,show (994/1000:ℝ) = 0.994 by norm_num]

variable [DecidableEq L] {A : W → Word L H₀}
  (P : Aligned F A) (R : W → Prop) (J : L → ℕ)

/-- The initial activation of every marker serves even after
omissions. No conditions on subsequent activations are needed. -/
theorem available {d : H₀} {w : F.Record i}
    (h : Ready (P.block R J m k (.supplied d)) f B p C m i j)
    (eligible : V → Prop) (hw : w ∈ (P.block R J m k (.supplied d)).R i)
    (he : ∀ v ∈ (P.block R J m k (.supplied d)).anchor w,
      J (key.forget v) = i → eligible v)
    (ho : ((A (F.root w)).omitted.card:ℝ) ≤ E * (m:ℝ) ^ (0.25:ℝ)) :
    (prepare h eligible).enough E w := by
  have hh := P.available R J m k hw eligible fun v hv hJ =>
    he v hv (hJ.trans ((same_stage m).trans h.stage))
  rw [need,show (998/1000:ℝ) = 0.998 by norm_num] at hh
  change (m:ℝ) ^ (0.998:ℝ) ≤ (((P.block R J m k (.supplied d)).sites eligible w).card:ℝ)
    + E * (m:ℝ) ^ (0.25:ℝ)
  linarith only [hh,ho]

#print axioms from_charged
#print axioms same_stage
#print axioms available
end MonitorExp.Late