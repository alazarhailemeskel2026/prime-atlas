import MonitorListsTrace
import MonitorListsStep
import MonitorListsSlice

/-!
# A fixed collection of charges requested through different stages

The common interface is a stage bound together with the last stage on
which it is required. Requests of different lengths and on different
record types can share the same table.
-/

set_option autoImplicit false
open Finset StageLaw MonitorMerge MonitorExp
open scoped Classical
noncomputable section
namespace MonitorLists

variable {V δ : Type} {p : ℝ → V → δ} {m i j : ℕ} {C : ℝ}

structure Demand (V : Type) where
  last : ℕ
  goal : ℕ → Trace V → Prop

namespace Demand

def Feasible (d : Demand V) (p : ℝ → V → δ) (m : ℕ) (C : ℝ) : Prop :=
  ∀ i ≤ d.last, ∀ u : Trace V, (∀ j, i = j+1 → d.goal j u) →
    ∀ e : V → Prop, ∃ B : Batch p i m C, ∀ z, B.Pass z →
      ∀ w, StageLaw.Append u i e z w → d.goal i w

def factors (c : ℝ) (s : Bool) (w : Trace V) (j : ℕ) (v : V) :=
  factor c s (w j v)

variable {L W X β : Type} {N : ℕ} {K : LabelPrefix.Keys L V N}
  {F : LabelPrefix.Family K W X} [Fintype X] (G : LabelPrefix.Group F)
  {c B : ℝ} {stop : ℕ}

def records (B c : ℝ) (s : Bool) (m stop : ℕ) : Demand V where
  last := stop
  goal j u := Charged G B m j (factors c s u)

theorem feasible [Fintype W] [Fintype V]
    {cls : ℕ → V → β} {lim : ℕ}
    (he : MonitorExp.Bounds C m)
    (hc : -1 < c ∧ c < 1) (s : Bool)
    (hd : F.Distinct)
    (h0 : ∀ v, ((G.initial v).card : ℝ) ≤ (2:ℝ) ^ (B + r m))
    (hp : (LabelPrefix.poly m : ℝ) ≤ (2:ℝ) ^ r m)
    (hf : ∀ i ≤ stop, Fixed G p i m C (cls i) lim) :
    (records G B c s m stop).Feasible p m C := by
  intro i hi u prev e
  have hg : ∀ j v, 0 < factors c s u j v := fun j v => (factor_bounds hc s _).1
  have hw := prepare (i := i) hd (hf i hi).short h0 hp hg prev
  obtain ⟨D,hD⟩ := (hf i hi).step he hc hw e s
  refine ⟨D,?_⟩
  intro z hz w huv
  refine hD z hz (factors c s w) ⟨?_,?_,?_⟩
  · intro j hj
    funext v
    simp only [factors,huv.prior j hj]
  · intro v hv
    rw [factors,huv.now v,if_neg hv,factor]
  · intro v hv
    rw [factors,huv.now v,if_pos hv]

#print axioms feasible
end Demand

structure Requests (p : ℝ → V → δ) (m : ℕ) (C : ℝ) where
  U : Finset (Demand V)
  count : (U.card : ℝ) ≤ classCount C m
  feasible : ∀ d ∈ U, d.Feasible p m C
  stop : ∀ d ∈ U, 2^d.last ≤ m

namespace Requests
variable (D : Requests p m C)
def holds (i : ℕ) (u : Trace V) : Prop :=
  ∀ d ∈ D.U, i ≤ d.last → d.goal i u

theorem empty (h : m < 2^i) (u : Trace V) : D.holds i u := by
  intro d hd hi
  exact (h.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans (D.stop d hd))).elim

variable [LinearOrder V] {α : Type}

theorem choose_slice (hC : 1 ≤ C) (he : Bounds C m)
    (F : LightFamily α V) (hf : F.Bounds p m C)
    (u : Trace V) (e : V → Prop) (prev : ∀ j < i, D.holds j u) :
    ∃ R : RowSlice p i m (4*C), R.light = F.light i m ∧
      ∀ z, PassAll R.ordinary z → PassAll R.sheets z → ∀ w,
        StageLaw.Append u i e z w → D.holds i w := by
  let T := D.U.filter fun d => i ≤ d.last
  have hT : (T.card : ℝ) ≤ classCount C m :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans D.count
  let ok := fun (d : Demand V) (z : V → Option Bool) =>
    ∀ w : Trace V, StageLaw.Append u i e z w → d.goal i w
  have one : ∀ d ∈ T, ∃ B : Batch p i m C, ∀ z, B.Pass z → ok d z := by
    intro d hd
    obtain ⟨hd,hi⟩ := mem_filter.mp hd
    exact D.feasible d hd i hi u (fun j hj => prev j (by omega) d hd (by omega)) e
  obtain ⟨R,hl,hR⟩ := Collection.all_rows T hT ok one hC he F hf
  exact ⟨R,hl,fun z ho hs w app d hd hi =>
    hR z ho hs d (mem_filter.mpr ⟨hd,hi⟩) w app⟩

#print axioms choose_slice
end Requests
end MonitorLists
