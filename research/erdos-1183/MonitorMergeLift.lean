import MonitorMergeFamily
import LocalDeletionSection

/-!
# Active light families from lifted segment records

Start with one row assignment for each underlying slow segment.
At scale m keep just the rows of records at that scale, and for
each such row keep only the eligible sites. A subset of eligible
sites forces the same subset in the original lifted row. The
one-site and four-site costs therefore count the full family,
independently of the earlier sign decisions.
-/

set_option autoImplicit false
open Finset LocalDeletion LocalDeletion.Marker.Data
open scoped Classical
noncomputable section

namespace MonitorMerge
namespace Lifted

variable {L V β D E : Type} [DecidableEq L] [LinearOrder V]
  {S : D → Segment L} {i m : ℕ} {Q : Fin i → ℕ}
  (G : Lift S Q E V) (f : ∀ d, ↥(S d).keep → Fin (S d).M)
  (eligible : V → Prop)

abbrev Row := Σ e : E, Fin (S (G.base e)).M

variable [Fintype E]

def family (m : ℕ) : LightFamily (Row G) V where
  R := G.rows f ∅ m
  sites w := (G.row f w).filter eligible

theorem mem {w : Row G} :
    w ∈ (family G f eligible m).R ↔ G.extent w.1 = m := by
  simp [family,Lift.rows]

theorem sub (T : Finset V) :
    ((family G f eligible m).R.filter fun w => T ⊆ (family G f eligible m).sites w) ⊆
      G.rows f T m := by
  intro w hw
  obtain ⟨hw,hT⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hT.trans (filter_subset _ _)⟩,
    (mem G f eligible).mp hw⟩

theorem width {w : Row G} :
    ((family G f eligible m).sites w).card ≤ Fintype.card (S (G.base w.1)).I := by
  refine (card_le_card (filter_subset _ _)).trans (card_image_le.trans ?_)
  apply (card_le_univ _).trans
  rw [Fintype.card_coe]
  exact card_le_univ _

/-- A sufficient set of deterministic conditions for the current scale. -/
structure Inputs (p : ℝ → V → β) (m : ℕ) (C : ℝ) : Prop where
  size : ∀ d, (S d).scale = m → Fintype.card (S d).I ≤ m
  block : ∀ e, G.extent e = m → ∀ u v,
    p (2 * (m:ℝ) ^ (1.001:ℝ)) (G.label e u) =
      p (2 * (m:ℝ) ^ (1.001:ℝ)) (G.label e v)
  one : ∀ v, ((G.rows f {v} m).card:ℝ) ≤ bits (C * (m:ℝ) ^ (0.90:ℝ))
  four : ∀ T : Finset V, T.card = 4 →
    ((G.rows f T m).card:ℝ) ≤ bits (C * (m:ℝ) ^ (0.30:ℝ))

theorem bounds {p : ℝ → V → β} {C : ℝ} (h : Inputs G f p m C) :
    (family G f eligible m).Bounds p m C where
  size w hw := (width G f eligible (w := w) (m := m)).trans
    (h.size _ ((mem G f eligible).mp hw))
  block w hw u hu v hv := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    obtain ⟨b,_,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
    exact h.block _ ((mem G f eligible).mp hw) a b
  one v := by
    have hs := sub G f eligible (m := m) {v}
    simp only [singleton_subset_iff] at hs
    exact (Nat.cast_le.mpr (card_le_card hs)).trans (h.one v)
  four T hT := (Nat.cast_le.mpr (card_le_card (sub G f eligible (m := m) T))).trans
    (h.four T hT)

theorem phase_bound {m i : ℕ} (hm : 1 ≤ (m:ℝ)) (hi : i ≤ balance m) :
    (2:ℝ)^i ≤ (m:ℝ)^(0.90:ℝ) := by
  have hp : 0 < (m:ℝ) := zero_lt_one.trans_le hm
  have hl := Real.logb_nonneg (by norm_num : (1:ℝ)<2) hm
  have hfloor : (balance m:ℝ) ≤ (90/100:ℝ)*Real.logb 2 m :=
    Nat.floor_le (mul_nonneg (by norm_num) hl)
  rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le (by norm_num) (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos hp]
  exact (Nat.cast_le.mpr hi).trans (hfloor.trans (by norm_num))

variable [Fintype D]

theorem inputs {p : ℝ → V → β} {C B K : ℝ} {c : Constants} {N : ℕ}
    (h : Segments S c N)
    (hm : 1 ≤ (m:ℝ)) (hi : i ≤ balance m)
    (hq : ∀ l, 0 < Q l) (hb : 0 ≤ B)
    (hpath : ∑ l, Real.logb 2 (Q l) ≤ B * (2:ℝ)^i)
    (hcost : c.K + 1 / Real.log 2 + 6*B ≤ C) (hcost' : K + 1 / Real.log 2 ≤ C)
    (h4 : ∀ T : Finset V, T.card = 4 →
      ((G.records T m).card : ℝ) ≤ bits (K * (m:ℝ) ^ (0.30:ℝ)))
    (hsize : ∀ d, (S d).scale = m → Fintype.card (S d).I ≤ m)
    (hblock : ∀ e, G.extent e = m → ∀ u v,
      p (2 * (m:ℝ) ^ (1.001:ℝ)) (G.label e u) =
        p (2 * (m:ℝ) ^ (1.001:ℝ)) (G.label e v)) :
    Inputs G f p m C where
  size := hsize
  block := hblock
  one v := by
    apply (G.one f h v hm hq hpath).trans
    apply bits_mono
    have hl : 0 ≤ 1 / Real.log 2 := by
      exact div_nonneg zero_le_one (Real.log_pos (by norm_num)).le
    have hs : segment m ≤ (m:ℝ) ^ (0.90:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm (by norm_num : (8/10:ℝ) ≤ 0.90)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcost (by positivity))
    rw [add_mul (c.K + 1 / Real.log 2) (6 * B)]
    exact add_le_add (mul_le_mul_of_nonneg_left hs (add_nonneg c.hK hl))
      (mul_le_mul_of_nonneg_left (phase_bound hm hi) (by positivity))
  four T hT := by
    have hb : ∀ R : Finset V, R.card = 4 →
        ((G.records R m).card:ℝ) ≤ bits (K * (m:ℝ) ^ (30/100:ℝ)) := by
      rw [show (30/100:ℝ) = 0.30 by norm_num]
      exact h4
    apply (G.four f hm hT hb).trans
    rw [show (30/100:ℝ) = 0.30 by norm_num]
    exact bits_mono (mul_le_mul_of_nonneg_right hcost' (by positivity))

#print axioms bounds
#print axioms inputs
end Lifted
end MonitorMerge
