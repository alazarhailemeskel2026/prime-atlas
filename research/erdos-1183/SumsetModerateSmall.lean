import SumsetModerateHeavy
import SumsetModerateRectangle

/-!
# Structure at small excess

The dichotomy uses only the progression in T and a positive-integer
weighted poset H. If z ≤ k/100, all weights are multiples of d.
Otherwise a common-weight antichain forces d=vD, a quantitative
bound on v, and a progression occupying more than 99 percent of
the enlarged mask. The result retains the common antichain and
the incomparability and assignment bounds of WeightEqual. No
assumptions on a particular band selection or partition are made.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
noncomputable section
namespace SumsetModerate

variable {T : Finset ℤ} {H : Candidate} {a b : ℤ} {k d D v : ℕ}
  {U : Finset H.carrier}

/-- The exact small-excess condition 10^8 E < Z. -/
def Small (T : Finset ℤ) (H : Candidate) (k : ℕ) : Prop :=
  100000000 * excess T H k < ((maskSum T (supp H)).card : ℝ)

theorem small_size (h : Small T H k) :
    99999999*(maskSum T (supp H)).card < 100000000*(k+(supp H).card) := by
  have hδ := deficit_ge_one H
  unfold deficit at hδ
  unfold Small excess at h
  have h' : 99999999*((maskSum T (supp H)).card : ℝ) <
      100000000*((k : ℝ)+(supp H).card) := by linarith only [hδ, h]
  exact_mod_cast h'

theorem weights_divisible (ht : Run T k a d) (hk : 0 < k)
    (hsmall : (maskSum T (supp H)).card < 2*k) (p : H.carrier) : d ∣ H.weight p := by
  obtain ⟨y, hr⟩ := atom_pair H p
  obtain ⟨g, u, v, r⟩ := reduced_exists ht.1 hr.1
  have hv : v = 1 := by
    by_contra hn
    have := r.den
    have hg := (r.residues ht hr hk (by decide)).2
    rw [min_eq_left (by omega)] at hg
    have := hr.card
    omega
  rw [r.step, hv, one_mul, r.other]
  exact dvd_mul_left _ _

private theorem small_deficit (hk : 100000000 ≤ k) (ht : Run T k a d)
    (h : Small T H k) (hz : k < 100*(supp H).card) :
    1000000*deficit H ≤ 3*(supp H).card := by
  have hs := small_size h
  have hZ : ((maskSum T (supp H)).card : ℝ) < 102*(supp H).card := by
    exact_mod_cast (show (maskSum T (supp H)).card < 102*(supp H).card by omega)
  have hz' : (1000000 : ℝ) ≤ (supp H).card := by
    exact_mod_cast (show 1000000 ≤ (supp H).card by omega)
  have he := (excess_bound ht (by omega) H).1
  have hb := Nat.cast_nonneg (α := ℝ) (T.card-k)
  unfold Small at h
  linarith only [hZ, hz', he, hb, h]

def base (H : Candidate) (U : Finset H.carrier) : ℤ :=
  WeightedPoset.mass H.weight (WeightEqual.lower U)

/-- The antichain and step recovered in the large-support case. -/
structure Dominance (T : Finset ℤ) (H : Candidate) (a : ℤ) (d k : ℕ)
    (U : Finset H.carrier) (D v : ℕ) : Prop where
  equal : WeightEqual.EqualWeights H.weight U D
  many : 9999*(supp H).card ≤ 10000*U.card
  scale : d = v*D
  positive : 0 < v
  overlap : v ≤ U.card + 1
  ratio : 1000*((v-1)*(k-1)) ≤ (supp H).card
  run : Run (maskSum T (supp H)) (U.card+1+(k-1)*v) (a+base H U) D
  dense : 99*(maskSum T (supp H)).card < 100*(U.card+1+(k-1)*v)

theorem support_run (he : WeightEqual.EqualWeights H.weight U D) :
    Run (supp H) (U.card+1) (base H U) D := by
  refine ⟨he.positive, ?_⟩
  intro i hi
  exact mem_image.mpr ⟨_, he.progression (WeightEqual.mem_prog.mpr ⟨i, hi, rfl⟩), by simp [base]⟩

private theorem large_antichain (hk : 100000000 ≤ k) (ht : Run T k a d)
    (h : Small T H k) (hz : k < 100*(supp H).card) :
    ∃ U : Finset H.carrier, ∃ D, WeightEqual.EqualWeights H.weight U D ∧
      9999*(supp H).card ≤ 10000*U.card := by
  have he : WeightEqual.deficit H.weight = deficit H := by rw [deficit, supp_card]; rfl
  have hδ := small_deficit hk ht h hz
  have hz' : (0 : ℝ) < (supp H).card := Nat.cast_pos.mpr (by omega)
  have hsmall : 12*WeightEqual.deficit H.weight < (WeightedPoset.support H.weight).card := by
    rw [he, ← supp_card]
    linarith only [hδ, hz']
  obtain ⟨U, D, hu⟩ := WeightEqual.equal_weights_and_overlap H.weight H.positive hsmall
  have hb := hu.large
  rw [he, ← supp_card] at hb
  have hm : 9999*((supp H).card : ℝ) ≤ 10000*(U.card : ℝ) := by
    linarith only [hb, hδ, hz']
  exact ⟨U, D, hu, by exact_mod_cast hm⟩

/-- The residue bounds already force u=1, so the entire no-gap
progression is available at the sum of the original starting points. -/
theorem dominant_structure (hk : 100000000 ≤ k) (ht : Run T k a d)
    (h : Small T H k) (hz : k < 100*(supp H).card) :
    ∃ U : Finset H.carrier, ∃ D v, Dominance T H a d k U D v := by
  obtain ⟨U, D, he, hm⟩ := large_antichain hk ht h hz
  have hs := support_run he
  have hs' := small_size h
  have hgap : 1000*(maskSum T (supp H)).card ≤ 1000*(k+U.card)+(supp H).card := by omega
  obtain ⟨g, u, v, r⟩ := reduced_exists ht.1 he.positive
  obtain ⟨hg, hg'⟩ := r.residues ht hs (by omega) (Nat.succ_pos _)
  have hu : u = 1 := by
    by_contra! hn
    have hp := r.num
    have hh := Nat.mul_le_mul_right U.card (show 2 ≤ min k u by omega)
    rw [Nat.add_sub_cancel] at hg
    have := ht.card
    omega
  have hstep : d = v*D := by rw [r.step, r.other, hu, one_mul]
  have hv := r.den
  have hz' := hs.card
  have hbound : 1000*((min (U.card+1) v-1)*(k-1)) ≤ (supp H).card := by
    have heq : min (U.card+1) v * (k-1) = (min (U.card+1) v-1)*(k-1)+(k-1) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [heq] at hg'
    omega
  have hvl : v ≤ U.card+1 := by
    by_contra! hlt
    rw [min_eq_left hlt.le, Nat.add_sub_cancel] at hbound
    have := Nat.le_mul_of_pos_right U.card (show 0 < k-1 by omega)
    omega
  rw [min_eq_right hvl] at hbound
  have hlen := Nat.le_mul_of_pos_right (k-1) hv
  exact ⟨U, D, v, he, hm, hstep, hv, hvl, hbound,
    gapless ht hs (by omega) hstep hvl, by omega⟩

theorem small_structure (hk : 100000000 ≤ k) (ht : Run T k a d) (h : Small T H k) :
    (100*(supp H).card ≤ k ∧ 100*(maskSum T (supp H)).card < 102*k ∧
      ∀ p, d ∣ H.weight p) ∨
    (k < 100*(supp H).card ∧ (maskSum T (supp H)).card < 102*(supp H).card ∧
      ∃ U : Finset H.carrier, ∃ D v, Dominance T H a d k U D v) := by
  have hs := small_size h
  rcases le_or_gt (100*(supp H).card) k with hz | hz
  · exact .inl ⟨hz, by omega, weights_divisible ht (by omega) (by omega)⟩
  · exact .inr ⟨hz, by omega, dominant_structure hk ht h hz⟩

#print axioms weights_divisible
#print axioms dominant_structure
#print axioms small_structure
end SumsetModerate
