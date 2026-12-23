import SumsetModerateExceptional
import SumsetModerateContacts

/-!
# Recovering the isolation and loss bounds on a central factor

Here F is a finite weighted poset containing the common antichain
certified by a larger small-excess factor H. The transfer uses only
the antichain in F, its size and weight, and the two support size
comparisons. All atoms of weights different from D are charged,
which includes all higher bands when D belongs to the chosen band.
The final estimate uses d/g ≤ 2v. No chosen band is required to
obtain the isolation estimates.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
open scoped Classical
noncomputable section
namespace SumsetModerate

variable {T : Finset ℤ} {H F : Candidate} {a : ℤ} {k d D v n : ℕ}
  {U : Finset H.carrier} {V : Finset F.carrier}

def off (F : Candidate) (D : ℕ) := univ.filter (fun p => F.weight p ≠ D)

theorem atoms_lt (F : Candidate) : Fintype.card F.carrier < (supp F).card := by
  rw [supp_card]
  exact (WeightedPoset.support_bounds F.weight F.positive).1

theorem off_bound (hV : ∀ x ∈ V, F.weight x = D) :
    (off F D).card + V.card < (supp F).card := by
  have hd : Disjoint (off F D) V := disjoint_left.mpr fun _ hx hy =>
    (mem_filter.mp hx).2 (hV _ hy)
  rw [← card_union_of_disjoint hd]
  exact (card_le_univ _).trans_lt (atoms_lt F)

/-- Information carried by the old antichain into the central factor. -/
structure Core (T : Finset ℤ) (F : Candidate) (d k : ℕ)
    (V : Finset F.carrier) (D v : ℕ) : Prop where
  chain : WeightEqual.AC V
  uniform : ∀ x ∈ V, F.weight x = D
  positive : 0 < D
  many : 9999*(supp F).card ≤ 10000*V.card
  scale : d = v*D
  den : 0 < v
  ratio : 100*(v-1) ≤ V.card
  dense : 99*(maskSum T (supp F)).card < 100*(V.card+1+(k-1)*v)

theorem Dominance.core (h : Dominance T H a d k U D v) (hk : 2 ≤ k)
    (hV : WeightEqual.AC V) (hw : ∀ x ∈ V, F.weight x = D) (hc : V.card = U.card)
    (hz : (supp F).card ≤ (supp H).card)
    (hZ : (maskSum T (supp F)).card ≤ (maskSum T (supp H)).card) :
    Core T F d k V D v := by
  have hr := h.ratio
  have hm := h.many
  have hd := h.dense
  have hh := Nat.le_mul_of_pos_right (v-1) (show 0 < k-1 by omega)
  exact ⟨hV, hw, h.equal.positive, by omega, h.scale, h.positive, by omega, by omega⟩

theorem Core.run (h : Core T F d k V D v) (ht : Run T k a d) (hk : 0 < k) :
    Run (maskSum T (supp F)) (V.card+1+(k-1)*v) (a+base F V) D := by
  have hs : Run (supp F) (V.card+1) (base F V) D := by
    refine ⟨h.positive, ?_⟩
    intro i hi
    have he := WeightEqual.equal_progression h.chain h.uniform
    exact mem_image.mpr ⟨_, he (WeightEqual.mem_prog.mpr ⟨i, hi, rfl⟩), by simp [base]⟩
  apply gapless ht hs hk h.scale
  have := h.ratio
  omega

theorem Core.isolated (h : Core T F d k V D v) (ht : Run T k a d)
    (hk : 0 < k) (hn : n ≤ D) :
    ∃ R, Isolated R (maskSum T (supp F)) n ∧ 97*k < 100*R.card := by
  obtain ⟨R, hi, hr⟩ := run_isolated (h.run ht hk) hn
  have := Nat.le_mul_of_pos_right (k-1) h.den
  have := h.dense
  exact ⟨R, hi, by omega⟩

theorem small_support_isolated (ht : Run T k a d) (hn : n ≤ d)
    (hs : 100*(maskSum T (supp F)).card < 102*k) :
    ∃ R, Isolated R (maskSum T (supp F)) n ∧ 96*k < 100*R.card := by
  have hr : Run (maskSum T (supp F)) k a d := by
    rw [sum_commute]
    simpa using sum_run (supp_zero F) ht
  obtain ⟨R, hi, hh⟩ := run_isolated hr hn
  exact ⟨R, hi, by omega⟩

/-- A fresh large antichain in F has a common point with the old
one, hence the same weight. Its size is controlled by F's own deficit. -/
theorem Core.refresh (h : Core T F d k V D v) :
    ∃ W : Finset F.carrier, WeightEqual.EqualWeights F.weight W D ∧
      ((supp F).card : ℝ) - 12*deficit F ≤ (W.card : ℝ) ∧ v ≤ W.card+1 := by
  have he : WeightEqual.deficit F.weight = deficit F := by rw [deficit, supp_card]; rfl
  have hz := atoms_lt F
  have hm := h.many
  have hm' : 9999*((supp F).card : ℝ) ≤ 10000*V.card := by exact_mod_cast hm
  have hz' : (0 : ℝ) < (supp F).card := Nat.cast_pos.mpr (by omega)
  have hδ : 10000*deficit F ≤ (supp F).card := by
    unfold deficit
    linarith only [hm', subset_height (H := F) h.chain]
  have hs : 12*WeightEqual.deficit F.weight < (WeightedPoset.support F.weight).card := by
    rw [he, ← supp_card]
    linarith only [hδ, hz']
  obtain ⟨W, d', hw⟩ := WeightEqual.equal_weights_and_overlap F.weight F.positive hs
  have hb := hw.large
  rw [he, ← supp_card] at hb
  have hw' : 99*(supp F).card ≤ 100*W.card := by
    have ht : 99*((supp F).card : ℝ) ≤ 100*W.card := by linarith only [hz', hδ, hb]
    exact_mod_cast ht
  have hD : d' = D := by
    by_contra hn
    have hd : Disjoint W V := disjoint_left.mpr fun x hx hy =>
      hn ((hw.uniform x hx).symm.trans (h.uniform x hy))
    have hh := card_le_univ (W ∪ V)
    rw [card_union_of_disjoint hd] at hh
    omega
  subst d'
  have := card_le_univ V
  have := h.ratio
  exact ⟨W, hw, hb, by omega⟩

theorem Core.loss (h : Core T F d k V D v) (ht : Run T k a d) (hk : 2 ≤ k) :
    2*(v : ℝ)+(off F D).card ≤ 38*(1+excess T F k) := by
  obtain ⟨W, hw, hb, hv⟩ := h.refresh
  have hrun := gapless ht (support_run (H := F) hw) (by omega) h.scale hv
  have hp := Nat.le_mul_of_pos_left (v-1) (show 0 < k-1 by omega)
  have heq : (k-1)*v = (k-1)*(v-1)+(k-1) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h.den]
  have hc := hrun.card
  have hZ : (W.card : ℝ)+k+v ≤ (maskSum T (supp F)).card + (1 : ℝ) := by
    exact_mod_cast (show W.card+k+v ≤ (maskSum T (supp F)).card+1 by omega)
  have ho : ((off F D).card : ℝ)+W.card < (supp F).card := by
    exact_mod_cast off_bound (F := F) hw.uniform
  have hg := (excess_bound ht (by omega) F).1
  have hδ := deficit_ge_one F
  unfold excess deficit at *
  linarith only [ho, hZ, hg, hδ, hb, Nat.cast_nonneg (α := ℝ) (T.card-k)]

theorem Core.band_loss (h : Core T F d k V D v) (ht : Run T k a d) (hk : 2 ≤ k)
    (g : ℝ) (hg : (d : ℝ)/g ≤ 2*v)
    (A : Finset F.carrier) (ha : ∀ x ∈ A, D < F.weight x) :
    (d : ℝ)/g+A.card ≤ 38*(1+excess T F k) := by
  have hs : A ⊆ off F D := fun x hx => mem_filter.mpr ⟨mem_univ x, (ha x hx).ne'⟩
  exact (add_le_add hg (Nat.cast_le.mpr (card_le_card hs))).trans (h.loss ht hk)

#print axioms Dominance.core
#print axioms Core.isolated
#print axioms small_support_isolated
#print axioms Core.refresh
#print axioms Core.band_loss
end SumsetModerate
