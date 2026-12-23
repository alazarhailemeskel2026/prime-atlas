import CarrierCountTail

/-!
# Restricting to genuine short factors

ShortSum allows empty index sets and singleton factors to simplify
restriction arguments. For actual test sets above the cutoff these
allowances have no effect. Removing every singleton factor gives a
representation satisfying the exact size restrictions in Section 4.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real Filter
open scoped Classical Pointwise
noncomputable section

variable {X H : ℕ} {U : Finset ℤ}

/-- Precisely the family of translated short supports with at least one
factor, each having between two and X^(1/50) elements. -/
def StrictSupport (X : ℕ) (U : Finset ℤ) : Prop :=
  ∃ (ι : Type) (I : Finset ι) (E : ι → Finset ℕ) (u : ℤ),
    1 ≤ I.card ∧ I.card ≤ X ∧
    (∀ i ∈ I, 0 ∈ E i ∧ 2 ≤ (E i).card ∧ ((E i).card:ℝ) ≤ (X:ℝ)^((1:ℝ)/50)) ∧
    U = translate u (∑ i ∈ I, E i)

theorem StrictSupport.short (h : StrictSupport X U) : ShortSum X (factorCut X) U := by
  obtain ⟨ι,I,E,u,_,hs,hE,hu⟩ := h
  exact ⟨ι,I,E,u,hs,fun i hi => ⟨(hE i hi).1,Nat.le_floor (hE i hi).2.2⟩,hu⟩

/-- The exact family of the counting lemma, including m=0 and X=0. -/
def supports (A : Finset ℤ) (X m : ℕ) : Finset (Finset ℤ) :=
  A.powerset.filter fun U => U.card = m ∧ StrictSupport X U

theorem support_count {A : Finset ℤ} (hA : A.card ≤ 2^X) (m : ℕ) :
    ((supports A X m).card:ℝ) ≤
      (2:ℝ)^(5 * (X:ℝ)^((51:ℝ)/50) * logb 2 (m+1)) := by
  rcases (supports A X m).eq_empty_or_nonempty with he | ⟨V,hV⟩
  · rw [he,card_empty,Nat.cast_zero]
    exact rpow_nonneg (by norm_num) _
  obtain ⟨hm,ι,I,E,u,h₁,h₂,hE,rfl⟩ := (mem_filter.mp hV).2
  have hpos : 0 < m := by
    rw [← hm,translate_card]
    exact card_pos.mpr ⟨0,zero_sum (fun i hi => (hE i hi).1)⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (family_card_exp (h₁.trans h₂) hA hpos)
  intro W hW
  obtain ⟨hsub,hsize,hw⟩ := mem_filter.mp hW
  exact mem_family.mpr ⟨mem_powerset.mp hsub,hsize,hw.short⟩

theorem support_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (A : Finset ℤ) (m : ℕ), A.card ≤ 2^X →
      (X:ℝ)^((26:ℝ)/25) < m → ((supports A X m).card:ℝ) ≤ (2:ℝ)^(ε*m) := by
  filter_upwards [eventual_exponent he] with X hX
  intro A m hA hm
  have hs : supportCut X < m := Nat.cast_lt.mp ((supportCut_le X).trans_lt hm)
  exact (support_count hA m).trans (rpow_le_rpow_of_exponent_le (by norm_num) (hX m hs))

theorem ShortSum.strict (h : ShortSum X (factorCut X) U) (hm : 1 < U.card) :
    StrictSupport X U := by
  obtain ⟨ι,I,E,u,hi,hE,hu⟩ := h
  let J := I.filter fun i => 2 ≤ (E i).card
  have hJ : J ⊆ I := filter_subset _ _
  have hsum : ∑ i ∈ J, E i = ∑ i ∈ I, E i := by
    apply sum_subset hJ
    intro i hI hnot
    have hsize : (E i).card ≤ 1 := by
      by_contra! he
      exact hnot (mem_filter.mpr ⟨hI,he⟩)
    exact (eq_of_subset_of_card_le (zero_subset.mpr (hE i hI).1)
      (by simpa using hsize)).symm
  rw [← hsum] at hu
  refine ⟨ι,J,E,u,?_,(card_le_card hJ).trans hi,?_,hu⟩
  · by_contra! hzero
    have he : J = ∅ := card_eq_zero.mp (by omega)
    rw [hu,translate_card,he,sum_empty] at hm
    simp at hm
  · intro i h
    obtain ⟨hI,hsize⟩ := mem_filter.mp h
    exact ⟨(hE i hI).1,hsize,le_trans (by exact_mod_cast (hE i hI).2) (factorCut_le X)⟩

theorem strict_iff (hx : 1 ≤ X) (hm : supportCut X < U.card) :
    ShortSum X (factorCut X) U ↔ StrictSupport X U := by
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hy := (one_le_rpow hx' (by norm_num : (0:ℝ) ≤ 26/25)).trans_lt (supportCut_lt hm)
  exact ⟨fun h => h.strict (by exact_mod_cast hy),fun h => h.short⟩

theorem failure_mono {M ℓ r : ℕ} {Y Z : Finset ℤ} (h : Y ⊆ Z)
    (hf : Failure X H M ℓ r Y) : Failure X H M ℓ r Z := by
  rcases hf with ⟨U,hU,ht⟩ | ⟨U,hU,ht⟩ | ⟨U,hU,ht⟩
  · exact .inl ⟨U,hU.trans h,ht⟩
  · exact .inr (.inl ⟨U,hU.trans h,ht⟩)
  · exact .inr (.inr ⟨U,hU.trans h,ht⟩)

variable {Ω : Type} {A : Finset ℤ} {ℓ r : ℕ} {piBound θ : ℝ}

/-- A formulation using only the three containment hypotheses of the
probability lemma, for any event which the deterministic argument
excludes in the absence of the three tests. Simultaneous restrictions to
arbitrary subsets are included by monotonicity. -/
theorem Sample.event_probability (W : Sample Ω A) (p : Finset ℤ → Prop)
    (hx : Scale X (decay θ)) (hA : A.card ≤ 2^X) (hl : 2 ≤ ℓ)
    (hp : 0 ≤ piBound) (ht : 0 < θ) (ht' : θ < 1)
    (ha : ∀ U ⊆ A, IsProgression ℓ U → W.contains U ≤ piBound)
    (hs : ∀ U ⊆ A, (X:ℝ)^((26:ℝ)/25) < U.card →
      StrictSupport X U → W.contains U ≤ θ^U.card)
    (hr : ∀ U ⊆ A, FullPair r U → W.contains U ≤ θ^U.card)
    (he : ∀ Y ⊆ A, ¬Failure X (factorCut X) (supportCut X) ℓ r Y → ¬p Y) :
    W.prob (fun Y => ∃ Z ⊆ Y, p Z) ≤
      (A.card:ℝ)^2 * piBound + (2:ℝ)^(-2 * decay θ * (X:ℝ)^((26:ℝ)/25)) +
        (A.card:ℝ)^(4*r+1) * θ^(r^2) := by
  have h : W.Tests X (factorCut X) (supportCut X) ℓ r piBound θ :=
    ⟨ha,fun U hU hm g => hs U hU (supportCut_lt hm) ((strict_iff hx.1 hm).mp g),hr⟩
  refine le_trans (W.mono ?_) (h.probability hx hA hl hp ht ht')
  rintro Y hY ⟨Z,hZ,hpZ⟩
  exact failure_mono hZ (Classical.byContradiction fun hn => he Z (hZ.trans hY) hn hpZ)

end
end CarrierCount

#print axioms CarrierCount.support_count
#print axioms CarrierCount.support_uniform
#print axioms CarrierCount.strict_iff
#print axioms CarrierCount.Sample.event_probability