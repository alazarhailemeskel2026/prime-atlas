import MaskInduction
import MaskInductionCells
import PilotRegularSelection
import WeightEqual

/-!
# Packing and switch hypotheses from selected products

An unpadded piece is a terminal cell with its actual persistent factor
and moving interval. When the group index reaches the support size,
all persistent atoms may be set aside. In the other groups, the equal
weight theorem supplies the large class at the progression step. Only
the short-span and small-step conditions for such a class are needed.

The results construct the grouped packing and the two numerical charge
estimates in the induction from the geometry of the selected products.
No weighted projection bound is required as a hypothesis here.
-/

set_option autoImplicit false
open Finset PilotTransfer LevelProduct
open scoped Classical
noncomputable section

namespace MaskInduction

variable {H : Candidate} {V : Finset H.carrier} {I : Window} {A : ℤ → Prop}
    {θ : Params} {c : Scale} {d r g b : ℕ}

/-- The unshifted candidate induced by the persistent atoms of a product. -/
def persistent (H : Candidate) (V : Finset H.carrier) : Candidate where
  carrier := ↥V
  weight := fun x => H.weight x.val
  positive := fun x => H.positive x.val
  shift := 0

theorem supp_persistent (H : Candidate) (V : Finset H.carrier) :
    supp (persistent H V) = supportZ H.weight V := (supportZ_eq _ _).symm

theorem endpoints (h : H.Admissible I.l I.n A) :
    I.l ≤ H.shift ∧ H.shift + WeightedPoset.mass H.weight univ < I.l + I.n := by
  exact ⟨by simpa [Candidate.rank, WeightedPoset.rank, WeightedPoset.mass] using
    (h ∅ WeightedPoset.empty_ideal).1, (h univ WeightedPoset.full_ideal).2.1⟩

namespace Factor
variable (F : MaskInduction.Factor)

theorem group_large (c : Scale) (h : F.group c < F.z) :
    2000 * deficit F.H ≤ (F.group c : ℝ) := by
  unfold group at *
  split at h
  · omega
  · rename_i hn
    rw [if_neg hn]
    exact Nat.le_ceil _

/-- A small deficit forces a large class of atoms of exactly the
    longest progression's step. -/
theorem common_step (hs : 2000 * deficit F.H < (F.z : ℝ)) :
    ∃ U : Finset F.H.carrier, (F.z : ℝ) - 12 * deficit F.H ≤ U.card ∧
      ∀ x ∈ U, F.H.weight x = F.d := by
  have dz : F.z = (WeightedPoset.support F.H.weight).card := supp_card _
  have de : deficit F.H = WeightEqual.deficit F.H.weight := by
    rw [deficit, supp_card]
    rfl
  have h₀ := deficit_ge_one F.H
  rw [de,dz] at hs
  rw [de] at h₀
  obtain ⟨U,e,hu⟩ := WeightEqual.equal_weights_and_overlap F.H.weight F.H.positive
    (by linarith only [hs, h₀])
  have large := hu.large
  have hlen : 5 * (WeightedPoset.support F.H.weight).card < 6 * (U.card+1) := by
    have hh : 5 * ((WeightedPoset.support F.H.weight).card : ℝ) < 6 * ((U.card:ℝ)+1) := by
      linarith only [hs, h₀, large]
    exact_mod_cast hh
  obtain ⟨a, ha⟩ := F.natural
  have he := hu.longest hlen a F.d F.l ha
  refine ⟨U, ?_, fun x hx => (hu.uniform x hx).trans he⟩
  rwa [de, dz]

/-- The same exceptional atoms pay for the overlap count and the
    local length inequality in the small-deficit groups. -/
theorem aside (ha : F.H = persistent H V)
    (hs : b < F.z → 2000 * deficit F.H ≤ b ∧ F.d < g ∧ F.z * F.d ≤ r) :
    ∃ E : Finset H.carrier, E.card ≤ b ∧ WeightedPoset.mass H.weight (V \ E) ≤ r ∧
      ∀ x ∈ V, g ≤ H.weight x → x ∈ E := by
  have hz : V.card ≤ F.z := by
    have h := (supportZ_bounds H.weight H.positive V).1
    rw [z, ha, supp_persistent]
    omega
  rcases le_or_gt F.z b with h | h
  · refine ⟨V, hz.trans h, ?_, fun _ hx _ => hx⟩
    simp [WeightedPoset.mass]
  obtain ⟨hd, hg, hr⟩ := hs h
  have hclass : ∃ U : Finset ↥V, (F.z : ℝ) - 12 * deficit F.H ≤ U.card ∧
      ∀ x ∈ U, H.weight x.val = F.d := by
    have hc := F.common_step (hd.trans_lt (by exact_mod_cast h))
    rw [ha] at hc ⊢
    exact hc
  obtain ⟨U, hu, hw⟩ := hclass
  let E := V \ spread U
  have hU : (spread U).card = U.card := spread_card _
  have hsU : spread U ⊆ V := spread_subset _
  refine ⟨E, ?_, ?_, ?_⟩
  · have h₁ : (V.card : ℝ) ≤ F.z := by exact_mod_cast hz
    have h₂ : (V.card : ℝ) ≤ b + (U.card : ℝ) := by
      linarith only [h₁, hu, hd, deficit_ge_one F.H]
    have h₃ : V.card ≤ b + U.card := by exact_mod_cast h₂
    unfold E
    rw [card_sdiff_of_subset hsU, hU]
    omega
  · have hu' : U.card ≤ F.z := hU.ge.trans ((card_le_card hsU).trans hz)
    unfold E
    rw [Finset.sdiff_sdiff_eq_self hsU, spread_mass, WeightedPoset.mass]
    calc
      _ = ∑ _x ∈ U, F.d := sum_congr rfl hw
      _ = U.card * F.d := by rw [sum_const, Nat.nsmul_eq_mul]
      _ ≤ _ := (Nat.mul_le_mul_right _ hu').trans hr
  · intro x hx hhigh
    apply mem_sdiff.mpr
    refine ⟨hx, ?_⟩
    intro hmem
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hmem
    exact hg.not_ge (hhigh.trans (hw y hy).le)

end Factor

namespace Selection
open PilotRegular

variable {B : MaskInduction.Cells H d} {S : Finset ℕ} {R : Selection B S}
    {L : Family} {F G : Profile → ℝ} {P : Profile} {label : ℕ → ℕ}

/-- Geometry common to the two unpadded estimates. -/
structure Geometry (R : Selection B S) (L : Family) (c : Scale) : Prop where
  selected : L.ids ⊆ S
  terminal : ∀ i ∈ L.ids, (R.choice i).isSome = true
  factor : ∀ i ∈ L.ids, (L.atId i).F.H = persistent H (R.cell i).H
  interval : ∀ i ∈ L.ids, (L.atId i).J = PilotRegular.Cells.moving H.weight H.shift (R.cell i)
  moves : ∀ i ∈ L.ids, (R.cell i).Q.Nonempty
  cover : ∀ i ∈ L.ids, Cover (L.atId i).slots (L.atId i).W (L.atId i).J c.C
  positive : ∀ i ∈ L.ids, ∀ j ∈ (L.atId i).slots, 0 < ((L.atId i).W j).n

def SmallSpan (R : Selection B S) (L : Family) (label : ℕ → ℕ) : Prop :=
  ∀ i ∈ L.ids, label i < (L.atId i).F.z →
    2000 * deficit (L.atId i).F.H ≤ (label i : ℝ) ∧
    (L.atId i).F.d < 2^(R.band i + 1) ∧
    (L.atId i).F.z * (L.atId i).F.d ≤ (L.atId i).J.n

theorem Geometry.support (h : R.Geometry L c) (i : ℕ) (hi : i ∈ L.ids) :
    supp (L.atId i).F.H ⊆ supportZ H.weight (R.cell i).H := by
  rw [h.factor i hi, supp_persistent]

theorem Geometry.inside (h : R.Geometry L c) (ha : H.Admissible I.l I.n A)
    (i : ℕ) (hi : i ∈ L.ids) : (L.atId i).Inside c I := by
  obtain ⟨hl,hu⟩ := endpoints ha
  refine ⟨?_, ?_, h.cover _ hi, h.positive _ hi⟩
  · rw [h.interval i hi]
    exact Nat.succ_pos _
  intro x hx
  rw [h.interval i hi]
  exact PilotRegular.Cells.projection_inside hl hu (h.support i hi hx)

theorem Geometry.grouped (h : R.Geometry L c) (hs : R.SmallSpan L label)
    (ha : H.Admissible I.l I.n A) (hg : RegularAt F G (r₀ θ) P) (hC : 21172 ≤ c.C) :
    L.grouped θ c I (orbit G P) label := by
  have hx (i : ℕ) (hi : i ∈ L.ids) :
      ∃ E : Finset H.carrier, E.card ≤ label i ∧
        WeightedPoset.mass H.weight ((R.cell i).H \ E) ≤
          PilotRegular.Cells.len H.weight (R.cell i) ∧
        ∀ x ∈ (R.cell i).H, 2^(R.band i+1) ≤ H.weight x → x ∈ E := by
    apply (L.atId i).F.aside (h.factor i hi)
    intro hlt
    obtain ⟨h₁,h₂,h₃⟩ := hs i hi hlt
    rw [h.interval i hi] at h₃
    exact ⟨h₁,h₂,h₃⟩
  apply PilotRegular.Cells.grouped_selection R h.selected ha hg hC h.interval
    h.support h.terminal h.moves
  · intro i hi
    obtain ⟨E,he,hm,_⟩ := hx i hi
    exact ⟨E,he,hm⟩
  intro b
  right
  intro i hi t ht
  obtain ⟨hi, heq⟩ := mem_filter.mp hi
  obtain ⟨E,he,_,hm⟩ := hx i hi
  refine (card_le_card ?_).trans (he.trans heq.le)
  intro x hmem
  exact hm x (R.higher_subset (h.selected hi) ht hmem) (mem_filter.mp hmem).2

theorem Geometry.recursive (h : R.Geometry L c)
    (ha : H.Admissible I.l I.n A) (hg : RegularAt F G (r₀ θ) P) (hC : 21172 ≤ c.C)
    (hl : ∀ i ∈ L.ids, (L.atId i).F.l < c.threshold) :
    L.Recursive θ c I (orbit G P) := by
  refine ⟨h.inside ha, hl, h.grouped ?_ ha hg hC⟩
  intro i _ hlt
  exact (Nat.lt_irrefl _ hlt).elim

theorem Geometry.weighted (h : R.Geometry L c)
    (ha : H.Admissible I.l I.n A) (hg : RegularAt F G (r₀ θ) P) (hC : 21172 ≤ c.C)
    (hl : ∀ i ∈ L.ids, c.threshold ≤ (L.atId i).F.l)
    (hd : ∀ i ∈ L.ids, ∀ j ∈ (L.atId i).slots, (L.atId i).F.d ≤ ((L.atId i).W j).n)
    (hspan : ∀ i ∈ L.ids, L.longLabel c i < (L.atId i).F.z →
      (L.atId i).F.d < 2^(R.band i + 1) ∧
      (L.atId i).F.z * (L.atId i).F.d ≤ (L.atId i).J.n) :
    L.Weighted θ c I (orbit G P) := by
  refine ⟨h.inside ha, hl, hd, h.grouped ?_ ha hg hC⟩
  intro i hi hlt
  exact ⟨(L.atId i).F.group_large c hlt, hspan i hi hlt⟩

end Selection

open PilotRegular

variable {B : MaskInduction.Cells H d} {S : Finset ℕ} {R : Selection B S}
    {F G : Profile → ℝ} {P : Profile} {color : Bool} {E : Exceptions} {t : ℝ}
    {w : Signs} {T D : Finset ℤ} {L : Allocation H}

/-- The local data involve individual products, signs and geometry.
    The two lists of charges are given before summing, with their
    natural respective label bounds. -/
structure Products (L : Allocation H) (R : Selection B S) (θ : Params) (c : Scale)
    (t : ℝ) (T : Finset ℤ) (P : Profile) (color : Bool) (E : Exceptions) (w : Signs) :
    Prop where
  covered : E.kept H c.K w ⊆ L.errors.ids.biUnion L.assigned
  product : ∀ i ∈ L.errors.ids, ((L.assigned i).card : ℝ) ≤ L.price θ c t P color T i
  products : L.errors.ids ⊆ S
  errors : ∀ i ∈ L.errors.ids, L.errors.moving i ⊆ (R.cell i).Q ∧
    L.errors.fixed i ≤ 1 + 2 * R.pad i ∧ R.band i ≤ L.errors.label i
  padding : ∀ i ∈ L.padded.ids, L.padded.moving i ⊆ (R.cell i).Q ∧
    L.padded.fixed i ≤ 1 + 2 * R.pad i ∧
      ∀ u, (R.cell i).At u → (higher H (R.band i) u).card ≤ L.padded.label i
  rec_geom : R.Geometry L.recursive c
  short : ∀ i ∈ L.recursive.ids, (L.recursive.atId i).F.l < c.threshold
  weighted_geom : R.Geometry L.weighted c
  long : ∀ i ∈ L.weighted.ids, c.threshold ≤ (L.weighted.atId i).F.l
  step : ∀ i ∈ L.weighted.ids, ∀ j ∈ (L.weighted.atId i).slots,
    (L.weighted.atId i).F.d ≤ ((L.weighted.atId i).W j).n
  span : ∀ i ∈ L.weighted.ids, L.weighted.longLabel c i < (L.weighted.atId i).F.z →
    (L.weighted.atId i).F.d < 2^(R.band i + 1) ∧
    (L.weighted.atId i).F.z * (L.weighted.atId i).F.d ≤ (L.weighted.atId i).J.n

theorem Products.allocation (h : Products L R θ c t T P color E w)
    (ha : H.Admissible I.l I.n (masked T color w))
    (hg : RegularAt F G (r₀ θ) P) (hC : 21172 ≤ c.C) (hh : 2 + 96 * (d : ℝ) ≤ c.C) :
    L.Local θ c t I T P (orbit G P) color E w := by
  refine ⟨h.covered, h.product, ?_, ?_,
    h.weighted_geom.weighted ha hg hC h.long h.step h.span,
    h.rec_geom.recursive ha hg hC h.short⟩
  · apply R.local_charges L.errors h.products ha (fun i hi => (h.errors i hi).1)
      (fun i hi => (h.errors i hi).2.1) _ hh
    intro j
    left
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact (h.errors i hi).2.2.trans he.le
  · apply R.local_charges L.padded (L.pad_ids.trans h.products) ha
      (fun i hi => (h.padding i hi).1) (fun i hi => (h.padding i hi).2.1) _ hh
    intro j
    right
    intro i hi u hu
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact ((h.padding i hi).2.2 u hu).trans he.le

/-- Earlier sign estimates and assignment to individual products.
    Regularity is available separately from the finite pilot tests. -/
structure TerminalInputs (θ : Params) (c : Scale) (d : ℕ) (t : ℝ) (D : Finset ℤ)
    (P : Profile) (G : Profile → ℝ) (color : Bool) : Prop where
  progressions : Progressions θ c D P (orbit G P) color
  exposed : Exposed θ c D P color
  decompose : ∀ I : Window, ∀ T : Finset ℤ, I.valid D T →
    c.cutoff < I.n → ¬ HasRun T c.K →
      ∃ E : Exceptions, E.Local θ c I T P (orbit G P) color ∧
        ∀ w (H : Candidate), H.Admissible I.l I.n (masked T color w) →
          ∃ (B : MaskInduction.Cells H d) (S : Finset ℕ) (R : Selection B S)
            (L : Allocation H), Products L R θ c t T P color E w

theorem TerminalInputs.inputs (h : TerminalInputs θ c d t D P G color)
    (hg : RegularAt F G (r₀ θ) P) (hC : 21172 ≤ c.C) (hh : 2 + 96 * (d : ℝ) ≤ c.C) :
    Inputs θ c t D P (orbit G P) color := by
  refine ⟨fun x => (hg.one x).trans (hg.dominates x), h.progressions, h.exposed, ?_⟩
  intro I T hi hl hn
  obtain ⟨E,he,hL⟩ := h.decompose I T hi hl hn
  refine ⟨E, he, ?_⟩
  intro w H ha
  obtain ⟨B,S,R,L,hP⟩ := hL w H ha
  exact ⟨L,hP.allocation ha hg hC hh⟩

/-- A version for a truncated defect weight. Only the earlier estimates
    and the selection of cases are inputs. There is no separate bound
    assumed on the mean of the weight. -/
def GeometricHypotheses (ε A : ℝ) (θ : Params) : Prop :=
  ∃ (he : 0 < ε) (he' : ε ≤ 1) (c : Scale) (d : ℕ) (t : ℝ),
    0 < t ∧ 21172 ≤ c.C ∧ 2 + 96 * (d : ℝ) ≤ c.C ∧
    ∀ n : ℕ, ∃ R ≥ n, ∀ (X : Pilot) (color : Bool),
      X.Stationary → InRange θ X → Tests ε A θ R color X →
      ∃ J : Finset ℕ, (∀ j ∈ J, θ.c0 ≤ (2 : ℝ)^j) ∧
        ∀ ω ∈ X.support,
          TerminalInputs θ c d t (sites 0 (n+1)) (X.profile ω)
            (cost ((DefectSystem.mk ε A θ R color he he').weight J) (r₀ θ)) color

variable {ε α : ℝ}

theorem GeometricHypotheses.sufficient (h : GeometricHypotheses ε α θ) :
    Hypotheses ε α θ := by
  obtain ⟨he,he',c,d,t,ht,hC,hh,h⟩ := h
  refine ⟨c,t,meanCost ε θ (r₀ θ),ht,meanCost_nonneg _ _ _,?_⟩
  intro n
  obtain ⟨R,hR,hX⟩ := h n
  refine ⟨R,hR,?_⟩
  intro X color hs hv hw
  obtain ⟨J,hJ,hp⟩ := hX X color hs hv hw
  let M : DefectSystem := ⟨ε,α,θ,R,color,he,he'⟩
  obtain ⟨hg,hr⟩ := mask_weight (S := M) (J := J) hs hw hJ
  exact ⟨cost (M.weight J) (r₀ θ),hg,
    fun ω hω => (hp ω hω).inputs (hr (X.profile ω)) hC hh⟩

theorem GeometricHypotheses.transfer (h : GeometricHypotheses ε α θ) :
    TransferAt ε α θ := MaskInduction.transfer h.sufficient

#print axioms Factor.common_step
#print axioms Factor.aside
#print axioms Selection.Geometry.grouped
#print axioms Products.allocation
#print axioms TerminalInputs.inputs
#print axioms GeometricHypotheses.sufficient
#print axioms GeometricHypotheses.transfer
end MaskInduction
