import LabelPrefixBound

/-!
# The realized rows meet the fixed monitor inputs

Every scale, length and marker tier uses the same constants. The
one-letter volume uses the unrestricted slow count. Class separation
uses the absence of repetitions of the designated upper slow key,
and block containment follows from ordinary rounding.
-/

set_option autoImplicit false
open Finset Real GeoLabel LabelTree MarkerReal LocalDeletion.Marker.Data
open scoped Classical
noncomputable section
namespace LabelPrefix

variable {L V σ γ : Type} {i m : ℕ} [DecidableEq L]
  {S : Schedule} {M : Table σ γ} [Fintype σ] {C b : ℝ}
  (E : Experiment L) (K₀ : Keys L V E.N) (hK : K₀.slow = E.slow)
  (J : L → ℕ) (k : ℕ) (t : Tier E.H) {p : Constants}
  {B : ℕ → E.H → ℝ} {ε : ℕ → ℝ} {ℓ : ℝ} {n₀ : ℕ}

theorem fixed [LinearOrder V]
    (R : Realization (levels (fun r v => E.upper r (K₀.forget v))))
    (hu : StageRaw.Nested E.upper) (H : Meaning K₀ E.upper S M)
    (ret : RealizedLabels.Retained E.c S M)
    (ha : MonitorExp.Classes.Actual E M) (hM : M.Sized b)
    (h : Slow E.word B E.exceptional p ℓ ε n₀)
    (hm : 16 ≤ m) (h₀ : n₀ ≤ m) (he : ε m ≤ m)
    (hU : E.c.U m ≤ 2*m) (hs : Covers m) (hi : 2^i ≤ m)
    (hv : ∑ l ∈ Icc 1 i, logb 2 (K₀.Q l) ≤ 770 * (2:ℝ)^i)
    (hc : Frame.fixedRate (Fintype.card σ) ≤ C)
    (hb : Frame.earlyRate (Fintype.card σ) b ≤ C)
    (hC : 102/100 * p.c + 1 + 4620 ≤ C) :
    MonitorLists.Fixed (block E K₀ hK J m k t) R.p i m C
      (readClass E.upper K₀.forget m i) (limit C m) := by
  have h₁ : 1 ≤ m := by omega
  have hp := block_frame E K₀ hK M ha h₁ hU J k t
  exact (block E K₀ hK J m k t).fixed hp H ret hm hU hs hi hc hM hb hv R hu
    (confined hp H ret h₁) (distinct E K₀ hK J k t)
    (initial_bits E K₀ hK J k t h h₀ he) hC

theorem side_four [DecidableEq V] (H : Meaning K₀ E.upper S M)
    (ret : RealizedLabels.Retained E.c S M)
    (hm : 16 ≤ m) (h₀ : E.c.start ≤ m)
    (hU : E.c.U m ≤ 2*m) (hs : Covers m) (hi : 2^i ≤ m)
    (hc : Frame.fixedRate (Fintype.card σ) ≤ C)
    (T : Finset V) (ht : T.card = 4) :
    ((Layout.extended (F := E.cutFamily K₀ hK) (S := E.piece) i m T).card:ℝ) ≤
      bits (C * (m:ℝ)^(0.30:ℝ)) := by
  have h₄ := (side_frame E K₀ hK (by omega : 1 ≤ m) h₀).full_bound
    H ret hm hU hs hi hc id (fun _ _ e => e) ht (e := 0.30) (by norm_num)
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans h₄
  intro w hw
  obtain ⟨hu,hs',hT⟩ := mem_filter.mp hw
  let F := E.cutFamily K₀ hK
  have haux (v) (hv : v ∈ T) :
      ∃ z ∈ range (F.len (F.root w)), F.value w z = v := mem_image.mp (hT hv)
  letI : DecidableEq V := fun a b => Classical.propDecidable (a = b)
  refine mem_filter.mpr ⟨hu,hs',?_⟩
  intro v hv
  obtain ⟨z,hz,he⟩ := haux v hv
  exact mem_image.mpr ⟨z,hz,he⟩

#print axioms fixed
#print axioms side_four
end LabelPrefix
