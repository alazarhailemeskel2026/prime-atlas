import RealizedLabelsChoice
import RealizedLabelsAssembly

/-!
# Reduction to choosing a table and signing the marked records

Each scale cutoff is fixed before the length of the interval. At that
cutoff, every calibrated matrix table admits initial markers, a single
grid valid for all the regular windows, and the two counting bounds.
The only extra input on the chosen table in this reduction is a
signing for the marked words and selected grid. A signing may depend
on both, but its cost bound must be uniform over the interval lengths.
-/

set_option autoImplicit false
open GeoLabel ForcedWord
open PilotTransfer (Params)
open scoped Classical
noncomputable section

namespace RealizedLabels

variable {ε A : ℝ} {D : Dimensions ε}

theorem supply (h : Construction D A) : ForcedWord.Supply ε A := by
  have hC : 0 ≤ incidenceRate gridSize := by unfold incidenceRate; positivity
  refine ⟨D.lower,D.α,incidenceRate gridSize,D.lower_pos,D.lower_le,D.α_half,hC,D.twice,?_⟩
  intro u M₀
  obtain ⟨S,j,h⟩ := h u
  have hbudget : 10000 * SentinelGrid.completionRate
      (Fintype.card (Fin D.s)) D.matrixRate ≤ ratio := by
    rw [Fintype.card_fin]
    exact D.completion
  obtain ⟨M₁,h₁⟩ := early_after D j u.B u.shift
  obtain ⟨M₂,h₂⟩ := choice (σ:=Fin D.s) (p:=parameters D j) S u.B u.shift u.p_pos
    grid_nine ratio_large grid_room hbudget D.c_bound
  obtain ⟨t,ht,h₃⟩ := h (max M₀ (max M₁ M₂))
  simp only [max_le_iff] at ht
  refine ⟨t,ht.1,indices j S.geo S.dy,?_⟩
  intro c hl ha hB hs ht' hret hroom
  have he : Early D j c.B c.shift c.start := by
    rw [hB,hs,ht']
    exact h₁ t ht.2.1
  obtain ⟨H,hH⟩ := h₃ c hl ha hB hs ht' hret he
  have hb : M₂ ≤ c.start := ht.2.2.trans_eq ht'.symm
  have hN (N : ℕ) : ∃ E : Input c u.n (incidenceRate gridSize) 1 N,
      ∀ θ : Params, θ.p = u.q → H ≤ θ.c1 → E.Windows θ := by
    obtain ⟨γ,M,hj,hcal,hbuild⟩ := hH N
    have hr : Retained c S M := retained_of_indices S M (by rw [hret,hj])
    obtain ⟨v⟩ := marked he hr hcal hl hj (Fintype.card_fin _) N
    obtain ⟨X,hX,hdy,hg,hv,hw,hh⟩ := h₂ c hB hs hl hb M
      (sized (D:=D) hcal (Fintype.card_fin _)) hr hcal (v.words he)
    obtain ⟨Z⟩ := hbuild hr v X hX hdy hg
    exact Z.to_input (n:=u.n) hr hg hroom hv hw hh
  choose E hE using hN
  exact ⟨1,H,zero_lt_one,E,fun θ hq hh n => hE n θ hq hh⟩

theorem Assembly.supply (h : Assembly D A) (hA : 1 ≤ A) (hf : Frequencies D) :
    ForcedWord.Supply ε A :=
  RealizedLabels.supply (h.construction hA hf)

theorem experiments (h : ∀ ε A : ℝ, 0 < ε → ε < 1 → 100 < A →
    ∀ D : Dimensions ε, Construction D A) : PilotTransfer.Experiments := by
  apply ForcedWord.experiments
  intro ε A he he' hA
  obtain ⟨D⟩ := dimensions he
  exact supply (h ε A he he' hA D)

#print axioms Assembly.supply
#print axioms supply
#print axioms experiments

end RealizedLabels
