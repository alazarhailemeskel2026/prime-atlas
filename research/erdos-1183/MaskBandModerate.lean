import MaskBandModerateCharges

/-!
# Deterministic summation of both moderate partitions

Assign an active level of weight above one eighth of the scale to
the largest eligible row, breaking ties by taking the larger band.
The selection depends only on the level, so projected ideals of
the same cardinality use the same cell.

The primary theorem assumes a bound for the selected ideals in one
cell. The secondary theorem assumes the analogous estimate on one
cell inside the moving central factor. Each bound is summed using
the actual mass of the ambient factor. One thousandth of a power of
the original scale pays for all the dyadic exponents at either stage.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel LevelProduct MaskInduction
open scoped Classical
noncomputable section

namespace SumsetModerate.Bands

variable {α : Type} {P : Candidate} {d r t j b b' g : ℕ} {κ τ C w u : ℝ}

def Preferred (P : Candidate) (d t j : ℕ) : Prop :=
  Best P d t j ∧ ∀ y, Best P d t y → y ≤ j

theorem preferred_exists (hd : 0 < d)
    (hm : d < 8 * WeightedPoset.mass P.weight (U P.carrier t)) :
    ∃ j, Preferred P d t j := by
  obtain ⟨a,ha⟩ := best_exists hd hm
  let Y := (range (Nat.log 2 d + 1)).filter (Best P d t)
  have hy (y : ℕ) (h : Best P d t y) : y ∈ Y :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h.eligible.index hd)),h⟩
  have hn : Y.Nonempty := ⟨a,hy a ha⟩
  exact ⟨Y.max' hn,(mem_filter.mp (Y.max'_mem hn)).2,fun y h => Y.le_max' y (hy y h)⟩

namespace Table
variable (A : Table P d r) (X : Finset α) (lev : α → ℕ)

def assigned (i : ℕ) :=
  X.filter fun x => (A.cells.base i).At (lev x) ∧ Preferred P d (lev x) (A.cells.band i)

theorem cover (ht : ∀ x ∈ X, lev x ≤ Fintype.card P.carrier)
    (hm : ∀ x ∈ X, d < 8 * WeightedPoset.mass P.weight (U P.carrier (lev x))) :
    X ⊆ A.cells.ids.biUnion (A.assigned X lev) := by
  intro x hx
  obtain ⟨j,hj⟩ := preferred_exists A.scale (hm x hx)
  obtain ⟨i,⟨hi,he,hat⟩,_⟩ := A.complete j (lev x) (ht x hx)
    (hj.1.eligible.occupied A.scale)
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hat,by rwa [he]⟩⟩

theorem unique {i j : ℕ} (hi : i ∈ A.cells.ids) (hj : j ∈ A.cells.ids)
    {x y : α} (hx : x ∈ A.assigned X lev i) (hy : y ∈ A.assigned X lev j)
    (he : lev x = lev y) : i = j := by
  obtain ⟨_,hxi,hpi⟩ := mem_filter.mp hx
  obtain ⟨_,hyj,hpj⟩ := mem_filter.mp hy
  rw [he] at hxi hpi
  exact A.cells.unique i hi j hj
    (le_antisymm (hpj.2 _ hpi.1) (hpi.2 _ hpj.1)) _ hxi hyj

theorem aggregate (hτ : 0 < τ) (hc : 0 ≤ C) (hw : 0 ≤ w) (hu : 0 ≤ u)
    (ht : ∀ x ∈ X, lev x ≤ Fintype.card P.carrier)
    (hm : ∀ x ∈ X, d < 8 * WeightedPoset.mass P.weight (U P.carrier (lev x)))
    (hprice : ∀ i ∈ A.cells.ids, ∀ V ⊆ X, V.Nonempty →
      (∀ x ∈ V, (A.cells.base i).At (lev x)) →
      (∀ x ∈ V, Best P d (lev x) (A.cells.band i)) →
      (V.card:ℝ) ≤ C*w*A.spanCost i *
        ((decay τ (A.above i) + decay 0.001 (A.cells.band i))*u)) :
    (X.card:ℝ) ≤ C*w*chargeFactor r τ * WeightedPoset.mass P.weight univ * u := by
  have h₀ := (card_le_card (A.cover X lev ht hm)).trans card_biUnion_le
  have h₁ := (Nat.cast_le (α := ℝ)).mpr h₀
  rw [Nat.cast_sum] at h₁
  refine h₁.trans ((sum_le_sum ?_).trans (A.charges hτ hc hw hu))
  intro i hi
  rcases (A.assigned X lev i).eq_empty_or_nonempty with he | he
  · rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hc hw) (A.spanCost_nonneg i))
      (mul_nonneg (add_nonneg (decay_pos _ _).le (decay_pos _ _).le) hu)
  exact hprice i hi _ (filter_subset _ _) he (fun _ hx => (mem_filter.mp hx).2.1)
    (fun _ hx => (mem_filter.mp hx).2.2.1)

end Table

theorem error_band (hj : 2^j ≤ d) :
    (d:ℝ)^(-0.001:ℝ) ≤ decay 0.001 j := by
  have hl : (2:ℝ)^j ≤ d := by exact_mod_cast hj
  have hh := Real.rpow_le_rpow_of_nonpos (by positivity) hl
    (by norm_num : (-0.001:ℝ) ≤ 0)
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (j:ℝ)] at hh
  exact hh

theorem secondary_error (hj : 2^j ≤ d) (τ : ℝ) :
    decay τ b * decay τ b' + (d:ℝ)^(-0.008:ℝ) ≤
      (decay τ b' + decay 0.001 j) * (decay τ b + (d:ℝ)^(-0.007:ℝ)) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr ((by positivity : 0 < (2:ℕ)^j).trans_le hj)
  have hp : (d:ℝ)^(-0.008:ℝ) = (d:ℝ)^(-0.001:ℝ) * (d:ℝ)^(-0.007:ℝ) := by
    rw [← Real.rpow_add hd]
    norm_num
  have hq := Real.rpow_nonneg hd.le (-0.007:ℝ)
  rw [hp]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (error_band hj) hq)).trans ?_
  linarith only [mul_nonneg (decay_pos τ b').le hq,
    mul_nonneg (decay_pos 0.001 j).le (decay_pos τ b).le]

/-- Sum the primary terminal and pooled charges, once per initial cell. -/
theorem primary {X : Finset (Finset P.carrier)}
    (hd : 0 < d) (hr : 0 < r) (hcut : 800 ≤ κ * Real.sqrt r)
    (hτ : 0 < τ) (hc : 0 ≤ C) (hw : 0 ≤ w)
    (hm : ∀ J ∈ X, d < 8 * activeMass P J)
    (hprice : ∀ V ⊆ X, ∀ c g m b, Primary P d r κ V c g m b →
      (V.card:ℝ) ≤ C*w*((g:ℝ)+WeightedPoset.mass P.weight c.Q) *
        (decay τ b + (d:ℝ)^(-0.007:ℝ))) :
    (X.card:ℝ) ≤ C*w*chargeFactor r τ * WeightedPoset.mass P.weight univ := by
  obtain ⟨A⟩ := Table.exists_table P hd hr
  rw [← mul_one (C*w*chargeFactor r τ * WeightedPoset.mass P.weight univ)]
  apply A.aggregate X Finset.card hτ hc hw zero_le_one (fun J _ => J.card_le_univ) hm
  intro i hi V hv hn ht he
  have hx := hprice V hv _ _ _ _ (A.primary hi hn ht he hcut)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hx
  have herr : (d:ℝ)^(-0.007:ℝ) ≤ decay 0.001 (A.cells.band i) :=
    (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (d:ℝ) by exact_mod_cast hd)
      (by norm_num : (-0.007:ℝ) ≤ -0.001)).trans (error_band (A.band_le hi))
  rw [mul_one]
  exact hx.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl herr)
    (mul_nonneg (mul_nonneg hc hw) (A.spanCost_nonneg i)))

/-- Secondary levels use the scale g, the original error scale d,
and the original higher-band label b. -/
theorem secondary {X : Finset α} {lev : α → ℕ}
    (hg : 0 < g) (hgd : g ≤ d) (hτ : 0 < τ) (hc : 0 ≤ C) (hw : 0 ≤ w)
    (ht : ∀ x ∈ X, lev x ≤ Fintype.card P.carrier)
    (hm : ∀ x ∈ X, g < 8 * WeightedPoset.mass P.weight (U P.carrier (lev x)))
    (hprice : ∀ V ⊆ X, ∀ c y m b', Cluster P g 1 V lev c y m b' →
      (V.card:ℝ) ≤ C*w*((y:ℝ)+WeightedPoset.mass P.weight c.Q) *
        (decay τ b * decay τ b' + (d:ℝ)^(-0.008:ℝ))) :
    (X.card:ℝ) ≤ C*w*chargeFactor 1 τ * WeightedPoset.mass P.weight univ *
      (decay τ b + (d:ℝ)^(-0.007:ℝ)) := by
  obtain ⟨A⟩ := Table.exists_table P hg Nat.zero_lt_one
  apply A.aggregate X lev hτ hc hw
    (add_nonneg (decay_pos _ _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ht hm
  intro i hi V hv hn ht' he
  have hx := hprice V hv _ _ _ _ (A.cluster (lev := lev) hi hn ht' he)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left
    (secondary_error ((A.band_le hi).trans hgd) τ)
    (mul_nonneg (mul_nonneg hc hw) (A.spanCost_nonneg i)))

#print axioms Table.cover
#print axioms Table.unique
#print axioms Table.aggregate
#print axioms primary
#print axioms secondary
end SumsetModerate.Bands
