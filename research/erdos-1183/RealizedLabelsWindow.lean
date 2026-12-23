import RealizedLabelsCubic
import WindowMomentSchedule

/-!
# Refinement in an ordered window

The early potential classes come from a fixed projection of the slow
alphabet. From the first later stage onward they are the successive
cubic prefixes. This gives a single potential-class type throughout
the experiment. The refinement lemma applies to every pair of draws,
including starts that do not themselves contribute to the moment.
-/

set_option autoImplicit false

open Finset
open scoped Classical
noncomputable section

namespace RealizedLabels

variable {β D R V U : Type} {N d k x y j l : ℕ}
variable (f : ℕ → β) (Q P : ℕ → ℕ) (lo : Sites N f → D) (cut : ℝ)

/-- Potential equivalence at stage j, before testing eligibility. -/
def potential (j n : ℕ) : D ⊕ StageSites N f :=
  if (j:ℝ) ≤ cut then Sum.inl (lo (site N f n)) else Sum.inr (stage N f Q P j n)

theorem potential_early (hj : (j:ℝ) ≤ cut) (x y : ℕ) :
    potential f Q P lo cut j x = potential f Q P lo cut j y ↔
      lo (site N f x) = lo (site N f y) := by
  simp [potential, hj]

theorem potential_late (hj : cut < (j:ℝ)) (x y : ℕ) :
    potential f Q P lo cut j x = potential f Q P lo cut j y ↔
      stage N f Q P j x = stage N f Q P j y := by
  simp [potential, hj.not_ge]

theorem potential_lo (h : potential f Q P lo cut j x = potential f Q P lo cut j y) :
    lo (site N f x) = lo (site N f y) := by
  rcases le_or_gt (j:ℝ) cut with hj|hj
  · exact (potential_early f Q P lo cut hj x y).mp h
  · have he := (potential_late f Q P lo cut hj x y).mp h
    exact congrArg lo (congrArg Prod.fst he)

theorem potential_refines (hx : x < N) (hy : y < N) (hjl : j ≤ l)
    (h : potential f Q P lo cut l x = potential f Q P lo cut l y) :
    potential f Q P lo cut j x = potential f Q P lo cut j y := by
  rcases le_or_gt (j:ℝ) cut with hj|hj
  · exact (potential_early f Q P lo cut hj x y).mpr (potential_lo f Q P lo cut h)
  · have hl : cut < (l:ℝ) := hj.trans_le (Nat.cast_le.mpr hjl)
    have he := (potential_late f Q P lo cut hl x y).mp h
    obtain ⟨hs,hp⟩ := (stage_eq f Q P l hx hy).mp he
    apply (potential_late f Q P lo cut hj x y).mpr
    apply (stage_eq f Q P j hx hy).mpr
    refine ⟨hs, ?_⟩
    intro i hi
    have hm := mem_Icc.mp hi
    exact hp i (mem_Icc.mpr ⟨hm.1, hm.2.trans hjl⟩)

/-- Position of a letter counted from the window origin. -/
def position (x : ℕ) (s : Fin d) (i : Fin k) := x + s.val + i.val*d

/-- It suffices to identify the equivalence relations of the schedule.
This accommodates encodings which use representatives for each class. -/
theorem schedule_geometry (W : WindowMoment.Schedule V U d k) (origin : ℕ)
    (reg : ℕ → R)
    (hfit : ∀ s : Fin d, ∀ a : Fin k, position origin s a < N)
    (hreg : ∀ s, W.regular s → Function.Injective (fun a : Fin k => reg (position origin s a)))
    (hlo : ∀ x < N, ∀ y < N, lo (site N f x) = lo (site N f y) → reg x = reg y)
    (hu : ∀ s a b, W.upper s a = W.upper s b →
      reg (position origin s a) = reg (position origin s b))
    (hw : ∀ j s t a b, W.label j s a = W.label j t b ↔
      potential f Q P lo cut j (position origin s a) =
      potential f Q P lo cut j (position origin t b)) :
    W.Geometry := by
  constructor
  · intro s hs a b he
    exact hreg s hs (hu s a b he)
  · intro s hs j a b he
    have h := potential_lo f Q P lo cut ((hw j s s a b).mp he)
    exact hreg s hs (hlo _ (hfit s a) _ (hfit s b) h)
  · intro j l hj s t a b he
    apply (hw j s t a b).mpr
    exact potential_refines f Q P lo cut (hfit s a) (hfit t b) hj ((hw l s t a b).mp he)

#print axioms potential_early
#print axioms potential_late
#print axioms potential_refines
#print axioms schedule_geometry

end RealizedLabels
