import LabelPrefixActual
import LabelPrefixRealize
import LabelPrefixTemplate
import LabelTreeGroup
import LabelTreeSlow

/-!
# Realized slow letters, upper classes and initial counts

The equality tests of the two slow alphabets agree on the interval.
An ordinary progression therefore lies inside its introduction block.
Its nonrepetition condition gives the separate upper classes, and
the unrestricted one-letter count applies before placing markers.
-/

set_option autoImplicit false
open Finset Real GeoLabel LabelTree MarkerReal LocalDeletion.Marker.Data
open scoped Classical
noncomputable section
namespace LabelPrefix

variable {L V U W X σ γ δ : Type} {N m : ℕ}
  {K : Keys L V N} {F : Family K W X} {S : Schedule} {M : Table σ γ} [Fintype σ]
  {up : ℝ → L → U} {c : ForcedWord.Config} {tag : W → δ}
  {G : Group F}

def Keys.cube (K : Keys L V N) (i : ℕ) : Cubics i where
  Q := K.slot i
  R s := Erdos1183.CubicLabel.mesh (K.slot i s)
  squarefree _ := (K.valid _).sq
  positive _ := Erdos1183.CubicLabel.mesh_pos _

/-- Equivalence is used only on realized input positions. -/
structure Meaning (K : Keys L V N) (up : ℝ → L → U) (S : Schedule) (M : Table σ γ) : Prop where
  slow : ∀ x y, x < N → y < N → (K.slow x = K.slow y ↔
    RealizedLabels.slow S M x = RealizedLabels.slow S M y)
  high : ∀ r x y, x < N → y < N → (up r (K.slow x) = up r (K.slow y) ↔
    RealizedLabels.high S M r x = RealizedLabels.high S M r y)

theorem realized_meaning (S : Schedule) (M : Table σ γ)
    (N : ℕ) (Q : ℕ → ℕ) (hv : ∀ j, Erdos1183.CubicLabel.Valid (Q j)) :
    Meaning (realized N (RealizedLabels.slow S M) Q hv) (RealizedLabels.upper S M) S M :=
  ⟨fun _ _ hx hy => RealizedLabels.site_eq _ hx hy,
    fun r _ _ hx hy => RealizedLabels.upper_eq S M r hx hy⟩

theorem confined (B : Frame F G.select tag c m) (H : Meaning K up S M)
    (ret : RealizedLabels.Retained c S M) (hm : 1 ≤ m) : Confined G up m := by
  intro a ha z hz t ht
  have hz' := (G.mem_placed.mp hz).1
  have ht' := (G.mem_placed.mp ht).1
  rw [← F.agrees a z hz',← F.agrees a t ht']
  apply (H.high _ _ _ (F.fits a _ hz') (F.fits a _ ht')).mpr
  exact ret.high_of_agree (RealizedLabels.ordinary_agree (B.ordinary a ha) hz' ht' (intro_strict hm))

variable [DecidableEq L] (E : Experiment L) (K₀ : Keys L V E.N) (hK : K₀.slow = E.slow)
  (J : L → ℕ) (k : ℕ) (t : Tier E.H) {p : Constants}
  {B : ℕ → E.H → ℝ} {ε : ℕ → ℝ} {ℓ : ℝ} {n₀ : ℕ}

theorem distinct : LabelTree.Distinct (block E K₀ hK J m k t) E.upper m := by
  intro a ha
  have hx : ¬ E.repeatedAt (E.base a) ((m:ℝ)^(0.80:ℝ)) := by
    have h := (selected_scale E K₀ hK J m k t ha).1
    change a.val.m = m at h
    rw [E.repeatedAt_base,← h,show (0.80:ℝ) = 8/10 by norm_num]
    exact (E.word_ok a).2
  exact (distinct_of_not_coincides hx).mono (fun _ hz =>
    mem_range.mpr (((block E K₀ hK J m k t).mem_placed.mp hz).1))

theorem unrestricted_initial (u : L) :
    (block E K₀ hK J m k t).initial u ⊆ singles E.word u m := by
  let D := block E K₀ hK J m k t
  intro w hw
  obtain ⟨hm,z,hz,he⟩ := (mem_filter.mp hw).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hm.1⟩
  rw [← (aligned E K₀ hK).sites]
  exact mem_image.mpr ⟨z,mem_range.mpr (D.mem_placed.mp hz).1,he⟩

theorem initial_bits (h : Slow E.word B E.exceptional p ℓ ε n₀)
    (hm : n₀ ≤ m) (he : ε m ≤ m) (u : L) :
    (((block E K₀ hK J m k t).initial u).card:ℝ) ≤
      (2:ℝ)^((102/100 * p.c + 1)*m) := by
  refine (Nat.cast_le.mpr (card_le_card (unrestricted_initial E K₀ hK J k t u))).trans ?_
  apply (h.one u m hm).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [he]

#print axioms realized_meaning
#print axioms confined
#print axioms distinct
#print axioms initial_bits
end LabelPrefix
