import MarkerRealActual
import MarkerRealLate

/-!
# Markers for actual realized words and light segments

All thresholds are chosen before the interval, the finite test family
or the frequencies. The two scale parameters in the class are the
fourth-power cutoff U and the common offset bound Bm. The output
includes the same upper bound on late positions in both families,
the cyclic order formula, and the actual omission cardinality bound.
-/

set_option autoImplicit false
open Finset Real GeoLabel MatrixLabel Filter LocalDeletion.Marker LocalDeletion.Marker.Data
open scoped Classical
noncomputable section
namespace MarkerReal

def required (s first : ℕ) (c : ℝ) :=
  2 + normalConstant s + bottomError s first c

theorem required_pos (s first : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < required s first c := by
  unfold required
  linarith only [normal_pos s,bottomError_nonneg s first hc]

structure Threshold (p : Constants) (β ℓ : ℝ) (s shift block cutoff : ℕ) : Prop where
  scale : AtScale p β ℓ (error s) cutoff
  ready : ∀ m, cutoff ≤ m → Ready s shift m
  tiny : ∀ m, cutoff ≤ m → error s m ≤ remTerm m
  length : block ≤ cutoff
  ratio : ℓ ≤ cutoff

theorem eventually_threshold (p : Constants) {β : ℝ} (hβ : 0 < β)
    (ℓ : ℝ) (s shift block : ℕ) :
    ∀ᶠ cutoff : ℕ in atTop, Threshold p β ℓ s shift block cutoff := by
  obtain ⟨n₁,h₁⟩ := markers_of_slow_records p ℓ hβ (error_little s) (error_nonneg s)
  obtain ⟨n₂,h₂⟩ := eventually_atTop.mp (eventually_ready s shift)
  obtain ⟨n₃,h₃⟩ := error_bound (error_little s)
  filter_upwards [eventually_ge_atTop n₃,eventually_ge_atTop n₁,eventually_ge_atTop n₂,eventually_ge_atTop block,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ℓ)] with n h₃' h₁' h₂' hb h₄
  exact ⟨h₁ n h₁',fun m hm => h₂ m (h₂'.trans hm),fun m hm => h₃ m (h₃'.trans hm),hb,h₄⟩

namespace Compatible

variable {σ γ : Type} [Fintype σ] {N : ℕ} {p : Constants} {β : ℝ}
  {S : GeoLabel.Schedule} {M : GeoLabel.Table σ γ}
  {E : Experiment (Alphabet S M N)} (hE : Compatible S M N E)

include hE

theorem tally (h : Calibrated M p.c) (hr : RealizedLabels.Retained E.c S M)
    (hK : required (Fintype.card σ) M.first p.c ≤ p.K) (hℓ : 1 ≤ E.ratio)
    (hM : Threshold p β E.ratio (Fintype.card σ) E.c.shift E.c.B E.M)
    (m : ℕ) (hm : E.M ≤ m) :
    E.Tally (B M E.c) p (error (Fintype.card σ)) m := by
  have ht := hM.ready m hm
  have h1 : 1 ≤ m := (by decide : 1 ≤ 16).trans ht.large
  have hU : Window m (E.c.U m) := ht.edge
  have hb : E.c.h m ≤ m^2 := by
    rw [ForcedWord.Config.h,sq]
    exact Nat.mul_le_mul_right _ (hM.length.trans hm)
  have h₁ : bottomError (Fintype.card σ) M.first p.c ≤ p.K := by
    unfold required at hK
    linarith only [normal_pos (Fintype.card σ),hK]
  have h₂ : 2 + normalConstant (Fintype.card σ) ≤ p.K := by
    unfold required at hK
    linarith only [bottomError_nonneg (Fintype.card σ) M.first h.pos,hK]
  have hh := hE.budget h hr ht.large hb ht.cover
  have h₃ := full_level h1
  have hℓ0 := zero_lt_one.trans_le hℓ
  have hu : 1 ≤ (m:ℝ)/E.ratio := (one_le_div hℓ0).mpr
    (hM.ratio.trans (by exact_mod_cast hm))
  have hu' : (m:ℝ)/E.ratio ≤ m := div_le_self (Nat.cast_nonneg _) hℓ
  refine ⟨(by decide : 2 ≤ 16).trans ht.large,?_,⟨_,hh .one h₃,one_cost h h1 hU⟩,
    ⟨_,hh .two h₃,two_cost h h1 hU⟩,?_,?_,?_⟩
  · intro f
    apply le_trans _ (h.fixed_ge h1 hU.low f)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right h₁ (by positivity)) _
  · exact fun f => ⟨_,hh (.fixed f) h₃,fixed_cost M h1 hU f⟩
  · refine ⟨_,hh (.high (m/E.ratio)) hu,?_⟩
    rw [repeatCost,mul_div_assoc (102/100*p.c) (m:ℝ) E.ratio]
    exact repeated_cost h h1 hU hu hu'
  · refine ⟨_,hh (.high (segment m)) (segment_range h1).1,?_⟩
    exact (segment_cost h h1 hU).trans
      (mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans (segment_range h1).1))

theorem words (h : Calibrated M p.c) (hr : RealizedLabels.Retained E.c S M)
    (hw : p.b*p.c = E.c.lower) (hK : required (Fintype.card σ) M.first p.c ≤ p.K)
    (hℓ : 1 ≤ E.ratio)
    (hM : Threshold p β E.ratio (Fintype.card σ) E.c.shift E.c.B E.M) :
    Words E.word (E.account (B M E.c)) p E.M :=
  (E.slow_counts hw (hE.tally h hr hK hℓ hM)).words hM.tiny

theorem segments (h : Calibrated M p.c) (hr : RealizedLabels.Retained E.c S M)
    (hw : p.b*p.c = E.c.lower) (hK : required (Fintype.card σ) M.first p.c ≤ p.K)
    (hℓ : 1 ≤ E.ratio)
    (hM : Threshold p β E.ratio (Fintype.card σ) E.c.shift E.c.B E.M) :
    Segments E.piece p E.M :=
  E.segment_counts hw (hE.tally h hr hK hℓ hM)

theorem markers (h : Calibrated M p.c) (hr : RealizedLabels.Retained E.c S M)
    (hw : p.b*p.c = E.c.lower) (hK : required (Fintype.card σ) M.first p.c ≤ p.K)
    (hℓ : 1 ≤ E.ratio)
    (hM : Threshold p β E.ratio (Fintype.card σ) E.c.shift E.c.B E.M) :
    ∃ (J : Alphabet S M N → ℕ) (f : ∀ i, ↥(E.piece i).keep → Fin (E.piece i).M),
      Conclusion E.word E.piece (E.account (B M E.c)) E.exceptional
        p β E.ratio (error (Fintype.card σ)) E.M J f ∧
      ∀ i j, (f i j).val = (LocalDeletion.Partition.Cyclic.order (E.piece i).label
        (E.position i) j).val % (E.piece i).M :=
  E.assign hw (hE.tally h hr hK hℓ hM) hM.scale

theorem concrete (h : Calibrated M p.c) (hr : RealizedLabels.Retained E.c S M)
    (hw : p.b*p.c = E.c.lower) (hK : required (Fintype.card σ) M.first p.c ≤ p.K)
    (hℓ : 1 ≤ E.ratio)
    (hM : Threshold p β E.ratio (Fintype.card σ) E.c.shift E.c.B E.M) :
    ∃ (J : Alphabet S M N → ℕ) (f : ∀ i, ↥(E.piece i).keep → Fin (E.piece i).M),
      Conclusion E.word E.piece (E.account (B M E.c)) E.exceptional
        p β E.ratio (error (Fintype.card σ)) E.M J f ∧
      (∀ i j, (f i j).val = (LocalDeletion.Partition.Cyclic.order (E.piece i).label
        (E.position i) j).val % (E.piece i).M) ∧
      (∀ a : E.X, (∑ z ∈ range a.val.k, ForcedWord.mark
        (balance a.val.m < J (E.slow (a.val.x + z*a.val.d)))) ≤ β * (range a.val.k).card) ∧
      (∀ a : E.Y, (∑ z ∈ E.lightAt a, ForcedWord.mark
        (balance a.val.m < J (E.slow (a.val.start+z*a.val.d)))) ≤ β * (E.lightAt a).card) ∧
      (∀ m, E.M ≤ m → ∀ k f, ((E.omitted m k f).card : ℝ) ≤ 2*(m:ℝ)^(0.25:ℝ)) := by
  obtain ⟨J,f,hf,horder⟩ := hE.markers h hr hw hK hℓ hM
  exact ⟨J,f,hf,horder,E.word_late hf,E.piece_late hf,fun m hm =>
    hE.omit_bound (m:=m) (hM.ready m hm).edge⟩

#print axioms eventually_threshold
#print axioms tally
#print axioms words
#print axioms segments
#print axioms markers
#print axioms concrete

end Compatible
end MarkerReal
end