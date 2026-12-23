import StageLawSigns
import StageRawDefs
import MonitorListsStage
import WindowMomentTrigger

/-!
# From raw balance to the realized product

A schedule may use any type of labels for collisions and a different
one for the actual site readings. The requested event only concerns
the latter. Inactive entries contribute a factor of one. On the active
set we require the no-deferral event at the current stage, without
conditioning the raw product law on that event.
-/

set_option autoImplicit false
open Finset WindowMoment PredictableSigns StageLaw
open scoped Classical
noncomputable section
namespace MonitorExp.Late

variable {V I P : Type} {ρ : ℝ}

theorem read_active (S : Signing ℕ V I) (w : History ℕ V) (s : Bool) (i : ℕ) (n : I)
    (ha : S.active i (before S.base i w) n) :
    MonitorLists.factor (1-2*ρ) s (S.read i n w) =
      1 + (if s then (1 : ℝ) else -1) * (1-2*ρ) *
        Z (S.decision i (before S.base i w)) (S.index i n) (w i) := by
  cases h : S.decision i (before S.base i w) (S.index i n) (w i) <;>
    cases he : w i (S.index i n) <;> cases s <;>
    simp [MonitorLists.factor,Signing.read,Signing.locked,ha,h,he,Z,raw]

theorem read_inactive (S : Signing ℕ V I) (w : History ℕ V) (s : Bool) (i : ℕ) (n : I)
    (ha : ¬S.active i (before S.base i w) n) :
    MonitorLists.factor (1-2*ρ) s (S.read i n w) = 1 := by
  simp [MonitorLists.factor,Signing.read,Signing.locked,ha]

variable [LinearOrder V]

theorem realized (S : Signing ℕ V I) (w : History ℕ V) (s : Bool) (i m : ℕ)
    (z : P → I) (W : Finset P) (eligible : V → Prop)
    (hI : Set.InjOn (fun l => S.index i (z l)) W)
    (ha : ∀ l ∈ W, S.active i (before S.base i w) (z l) ↔ eligible (S.index i (z l)))
    (hl : ∀ l ∈ W, S.active i (before S.base i w) (z l) →
      S.decision i (before S.base i w) (S.index i (z l)) (w i) = true)
    {U : Finset V} (hu : U = (W.image fun l => S.index i (z l)).filter eligible)
    (hb : StageRaw.Balanced U (w i))
    (hn : (m:ℝ) ^ (0.998:ℝ) ≤ 2 * U.card) (hm : 1 ≤ m)
    {f : P → ℝ} (hf : ∀ l ∈ W,
      f l = MonitorLists.factor (1-2*ρ) s (S.read i (z l) w)) :
    Monitor.Balanced f W ρ ((m:ℝ) ^ (0.992:ℝ)) := by
  let idx (l : P) := S.index i (z l)
  let A := W.filter fun l => eligible (idx l)
  have hs : A ⊆ W := filter_subset _ _
  have hi : Set.InjOn idx (↑A : Set P) := hI.mono hs
  have he : U = A.image idx := hu.trans filter_image
  have hact (l : P) (he : l ∈ A) : S.active i (before S.base i w) (z l) :=
    (ha l (hs he)).mpr (mem_filter.mp he).2

  rw [he] at hb hn
  rw [card_image_of_injOn hi] at hn
  apply Monitor.balanced_of_raw idx (S.decision i (before S.base i w)) (w i) s hs
  · intro l hw hne
    rw [hf l hw]
    exact read_inactive S w s i (z l) (fun h => hne (mem_filter.mpr ⟨hw,(ha l hw).mp h⟩))
  · intro l h
    rw [hf l (hs h)]
    exact read_active S w s i (z l) (hact l h)
  · exact fun l h => hl l (hs h) (hact l h)
  · exact Monitor.counts_of_sites idx (w i) hi hb
  · exact Monitor.marker_supply (by exact_mod_cast hm) hn

#print axioms read_active
#print axioms realized
end MonitorExp.Late
