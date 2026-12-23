import PredictableSigns
import Mathlib.Data.Finset.Prod

/-!
# Local lemma for the raw conditioning law

This file discharges the conditional charge hypothesis of the deferred-sign
product estimates from the finite asymmetric local lemma. Disjoint-support
independence is proved by exchanging coordinates of two configurations.
The product space can have a different finite uniform alphabet at each site.

For raw binary signs the final theorem starts with unconditional failure
counts, a support size bound B, a per-site charge bound τ and the numerical
inequality 1 ≤ 2 exp(-2τB). It proves positivity, the conditional bounds
and the unrestricted tilted estimate. Establishing the numerical hypotheses
for a specified family of rows is outside this theorem.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PredictableSigns

variable {V Ω ι : Type} {F : Finset ι} {c : ι → ℝ}

/-- A product of numbers in [0,1] decreases as factors are added. -/
private theorem survival_antitone [DecidableEq ι] {D E : Finset ι}
    (h : D ⊆ E) (hc : ∀ j ∈ E, 0 ≤ c j ∧ c j ≤ 1) :
    (∏ j ∈ E, (1 - c j)) ≤ ∏ j ∈ D, (1 - c j) := by
  have he : (∏ j ∈ E \ D, (1 - c j)) ≤ 1 := by
    apply prod_le_one
    · exact fun j hj => sub_nonneg.mpr (hc j (mem_sdiff.mp hj).1).2
    · exact fun j hj => sub_le_self _ (hc j (mem_sdiff.mp hj).1).1
  have hd : 0 ≤ ∏ j ∈ D, (1 - c j) :=
    prod_nonneg fun j hj => sub_nonneg.mpr (hc j (h hj)).2
  rw [← prod_sdiff h]
  exact (mul_le_mul_of_nonneg_right he hd).trans_eq (one_mul _)

/-- Asymmetric local lemma with a bound on nonneighbor conditioning.
At the induction step only strict subsets of the current conditioning
family occur in the survival product. -/
theorem charges_of_nonneighbors [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    {bad : ι → Finset Ω} (N : ι → Finset ι) (hN : ∀ i ∈ F, N i ⊆ F)
    (hc : ∀ i ∈ F, 0 ≤ c i ∧ c i ≤ 1)
    (hbase : ∀ i ∈ F, ∀ Q ⊆ F, i ∉ Q → Disjoint (N i) Q →
      ((avoid bad Q ∩ bad i).card : ℝ) ≤
        c i * (∏ j ∈ N i, (1 - c j)) * (avoid bad Q).card) :
    Charges bad F c := by
  intro R
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro hR i hi hn
    have hold : Charges bad R c := by
      intro D hD j hj hjD
      have hlt : D ⊂ R := (ssubset_iff_of_subset hD).mpr ⟨j, hj, hjD⟩
      exact ih D hlt (hD.trans hR) j (hR hj) hjD
    let Q := R \ N i
    have hQ : Q ⊆ R := sdiff_subset
    have hnew : R \ Q ⊆ N i := by
      intro j hj
      obtain ⟨hjR, hjQ⟩ := mem_sdiff.mp hj
      by_contra h
      exact hjQ (mem_sdiff.mpr ⟨hjR, h⟩)
    have hsur := hold.survive hQ (fun j hj => (hc j (hR hj)).2)
    have hprod := survival_antitone hnew (fun j hj => hc j (hN i hi hj))
    have hsize : (∏ j ∈ N i, (1 - c j)) * (avoid bad Q).card ≤
        (avoid bad R).card :=
      (mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _)).trans hsur
    have hsub : avoid bad R ∩ bad i ⊆ avoid bad Q ∩ bad i := by
      intro x hx
      exact mem_inter.mpr ⟨avoid_anti hQ (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
    calc
      _ ≤ ((avoid bad Q ∩ bad i).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ _ := hbase i hi Q (hQ.trans hR) (fun h => hn (hQ h)) disjoint_sdiff
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsize (hc i hi).1

section Independent

variable [Fintype V] [DecidableEq V] {α : V → Type}
  [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]

/-- Exact independence of events read on opposite sides of a coordinate
cut. The exchange map is its own inverse. -/
theorem independent_card (K : Finset V) (A B : Finset (∀ v, α v))
    (hA : ∀ x y : (∀ v, α v), (∀ v, v ∉ K → x v = y v) → (x ∈ A ↔ y ∈ A))
    (hB : ∀ x y : (∀ v, α v), (∀ v ∈ K, x v = y v) → (x ∈ B ↔ y ∈ B)) :
    ((A ∩ B).card : ℝ) * Fintype.card (∀ v, α v) = (A.card : ℝ) * B.card := by
  let r : ((∀ v, α v) × (∀ v, α v)) → ((∀ v, α v) × (∀ v, α v)) := fun p =>
    (fun v => if v ∈ K then p.2 v else p.1 v, fun v => if v ∈ K then p.1 v else p.2 v)
  have hr : Function.Involutive r := by
    intro p
    apply Prod.ext <;> funext v <;> by_cases h : v ∈ K <;> simp [r, h]
  let L := (A ∩ B) ×ˢ (univ : Finset (∀ v, α v))
  let M := A ×ˢ B
  have he : ∀ p, p ∈ L ↔ r p ∈ M := by
    intro p
    simp only [L, M, mem_product, mem_inter, mem_univ, and_true]
    apply and_congr
    · exact hA p.1 (r p).1 fun v hv => (if_neg hv).symm
    · exact hB p.1 (r p).2 fun v hv => (if_pos hv).symm
  have hcard : L.card = M.card := by
    refine card_nbij' r r (fun p hp => (he p).mp hp) ?_
      (fun p _ => hr p) (fun p _ => hr p)
    intro p hp
    exact (he (r p)).mpr (by rwa [hr p])
  simp only [L, M, card_product, card_univ] at hcard
  exact_mod_cast hcard

variable {bad : ι → Finset (∀ v, α v)} {S : ι → Finset V}

/-- Joint avoidance of supported nonneighbors is independent of the event. -/
theorem Localized.independent (hs : Localized bad F S) {i : ι} (hi : i ∈ F)
    {Q : Finset ι} (hQ : Q ⊆ F) (hd : ∀ j ∈ Q, Disjoint (S j) (S i)) :
    ((avoid bad Q ∩ bad i).card : ℝ) * Fintype.card (∀ v, α v) =
      ((avoid bad Q).card : ℝ) * (bad i).card := by
  apply independent_card (S i)
  · intro x y h
    simp only [mem_avoid]
    constructor
    · intro hx j hj hy
      exact hx j hj (hs j (hQ hj) y x (fun v hv =>
        (h v (Finset.disjoint_left.mp (hd j hj) hv)).symm) hy)
    · intro hy j hj hx
      exact hy j hj (hs j (hQ hj) x y (fun v hv =>
        h v (Finset.disjoint_left.mp (hd j hj) hv)) hx)
  · intro x y h
    exact ⟨hs i hi x y h, hs i hi y x (fun v hv => (h v hv).symm)⟩

end Independent

/-- The support intersection graph without loops. -/
def neighbors [DecidableEq V] [DecidableEq ι] (F : Finset ι) (S : ι → Finset V)
    (i : ι) : Finset ι :=
  (F.erase i).filter fun j => ¬Disjoint (S j) (S i)

theorem neighbors_subset [DecidableEq V] [DecidableEq ι] {S : ι → Finset V} {i : ι} :
    neighbors F S i ⊆ F := (filter_subset _ _).trans (erase_subset _ _)

section Product

variable [Fintype V] [DecidableEq V] [DecidableEq ι] {α : V → Type}
  [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] [∀ v, Nonempty (α v)]
  {bad : ι → Finset (∀ v, α v)} {S : ι → Finset V}

/-- Local lemma in a finite product of independent uniform alphabets.
The probability hypothesis is written with its denominator cleared. -/
theorem Localized.charges (hs : Localized bad F S)
    (hc : ∀ i ∈ F, 0 ≤ c i ∧ c i ≤ 1)
    (hbase : ∀ i ∈ F, ((bad i).card : ℝ) ≤
      c i * (∏ j ∈ neighbors F S i, (1 - c j)) * Fintype.card (∀ v, α v)) :
    Charges bad F c := by
  refine charges_of_nonneighbors (neighbors F S) (fun _ _ => neighbors_subset) hc ?_
  intro i hi Q hQ hn hd
  have hdis : ∀ j ∈ Q, Disjoint (S j) (S i) := by
    intro j hj
    have hne : j ≠ i := fun e => hn (e ▸ hj)
    by_contra h
    exact Finset.disjoint_left.mp hd
      (mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hQ hj⟩, h⟩) hj
  have hp : 0 < (Fintype.card (∀ v, α v) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [hs.independent hi hQ hdis]
  refine (mul_le_mul_of_nonneg_left (hbase i hi) (Nat.cast_nonneg _)).trans_eq ?_
  ring

/-- The usual twice-the-failure charge satisfies the local lemma when the
total incident charge is small. Larger charges are allowed if they still
obey the same incidence and half-charge bounds. -/
theorem Localized.charges_of_incidence {τ : ℝ} {B : ℕ} (hs : Localized bad F S)
    (hc : ∀ i ∈ F, 0 ≤ c i ∧ c i ≤ 1 / 2)
    (hbase : ∀ i ∈ F, 2 * ((bad i).card : ℝ) ≤ c i * Fintype.card (∀ v, α v))
    (hsize : ∀ i ∈ F, (S i).card ≤ B)
    (hτ : ∀ v, (∑ i ∈ F with v ∈ S i, c i) ≤ τ)
    (hτ0 : 0 ≤ τ) (hsmall : 1 ≤ 2 * Real.exp (-(2 * τ * B))) :
    Charges bad F c := by
  apply hs.charges (fun i hi => ⟨(hc i hi).1, by linarith [(hc i hi).2]⟩)
  intro i hi
  have hsub : neighbors F S i ⊆ F \ away F S (S i) := by
    intro j hj
    refine mem_sdiff.mpr ⟨neighbors_subset hj, fun hm => ?_⟩
    exact (mem_filter.mp hj).2 (mem_filter.mp hm).2
  have hsum : (∑ j ∈ neighbors F S i, c j) ≤ τ * B := by
    calc
      _ ≤ ∑ j ∈ F \ away F S (S i), c j :=
        sum_le_sum_of_subset_of_nonneg hsub
          (fun j hj _ => (hc j (mem_sdiff.mp hj).1).1)
      _ ≤ τ * (S i).card := omitted_le (fun j hj => (hc j hj).1) (fun v _ => hτ v)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hsize i hi)) hτ0
  have he : Real.exp (-(2 * τ * B)) ≤ ∏ j ∈ neighbors F S i, (1 - c j) := by
    refine (Real.exp_monotone ?_).trans
      (exp_survival (D := neighbors F S i) (fun j hj => hc j (neighbors_subset hj)))
    rw [mul_assoc]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hsum (by norm_num))
  have hl := hsmall.trans (mul_le_mul_of_nonneg_left he (by norm_num))
  have hpos := mul_nonneg (hc i hi).1 (Nat.cast_nonneg (Fintype.card (∀ v, α v)) (α := ℝ))
  have hh := mul_le_mul_of_nonneg_left hl hpos
  linarith [hbase i hi]


end Product

/-- Twice the unconditional failure probability on a finite uniform space. -/
def fairCharge [Fintype Ω] (bad : ι → Finset Ω) (i : ι) : ℝ :=
  2 * (bad i).card / Fintype.card Ω

/-- Unconditional probability bound for a raw product and the corresponding
charge. Taking r = cap/2 gives a probability at most 2/cap. -/
theorem witness_charge [Fintype V] [LinearOrder V]
    {bad : ι → Finset (Config V)} {i : ι} {a : V → ℝ} {T : Finset V} {r : ℝ}
    (hr : 0 < r) (ha : ∀ v ∈ T, -1 ≤ a v ∧ a v ≤ 1)
    (hw : ∀ x ∈ bad i, r ≤ ∏ v ∈ T, (1 + a v * raw v x)) :
    fairCharge bad i ≤ 2 / r := by
  have hp : 0 < (Fintype.card (Config V) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_div_iff₀ hp hr).mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (raw_witness_bound ha _ hw) (by norm_num)

/-- The fair cube conditioned on avoidance exists and controls every
predictable product with amplitudes in [-1,1]. The middle conclusion
supplies the bounds used in the mixed-block estimate. -/
theorem raw_stage [Fintype V] [LinearOrder V] [DecidableEq ι]
    {bad : ι → Finset (Config V)} {S : ι → Finset V} {τ : ℝ} {B : ℕ}
    (hs : Localized bad F S)
    (hc : ∀ i ∈ F, fairCharge bad i ≤ 1 / 2)
    (hsize : ∀ i ∈ F, (S i).card ≤ B)
    (hτ : ∀ v, (∑ i ∈ F with v ∈ S i, fairCharge bad i) ≤ τ)
    (hτ0 : 0 ≤ τ) (hsmall : 1 ≤ 2 * Real.exp (-(2 * τ * B))) :
    (avoid bad F).Nonempty ∧ Charges bad F (fairCharge bad) ∧
      ∀ g : Decision V, Predictable g → ∀ (T : Finset V) (a : V → ℝ),
        (∀ v ∈ T, -1 ≤ a v ∧ a v ≤ 1) →
        mean (avoid bad F) (gain g a T) ≤ Real.exp (2 * τ * T.card) := by
  have hp : 0 < (Fintype.card (Config V) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hb : ∀ i ∈ F, 0 ≤ fairCharge bad i ∧ fairCharge bad i ≤ 1 / 2 := by
    intro i hi
    exact ⟨div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hp.le, hc i hi⟩
  have h := hs.charges_of_incidence hb
    (fun i _ => (div_mul_cancel₀ _ hp.ne').symm.le) hsize hτ hτ0 hsmall
  refine ⟨h.nonempty (fun i hi => by linarith [hc i hi]), h, ?_⟩
  intro g hg T a ha
  exact tilted_mean hg hs h hb (fun v _ => hτ v) ha


#print axioms charges_of_nonneighbors
#print axioms independent_card
#print axioms Localized.charges
#print axioms Localized.charges_of_incidence
#print axioms witness_charge
#print axioms raw_stage

end PredictableSigns
