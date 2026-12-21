import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity

open Filter Topology
namespace GJ

/-! # From bounded sums of binary powers to density zero

For each dimension k, every count t comes with an exposure cost B. At
relative size at least 2^(-d), this cost is bounded solely in terms of d.
Such counts thus have only polynomially many choices in k. No uniqueness
of a binary expansion or structure of the ambient family is required.
-/

/-- One slot can contribute nothing or a single binary power from 1 to 2^k. -/
private def choices (k : ℕ) : Finset ℕ :=
  insert 0 ((Finset.range (k + 1)).image (fun e : ℕ => 2 ^ e))

/-- All totals from C slots. Multiple encodings may give the same total. -/
private noncomputable def totals (k : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | C + 1 => ((choices k) ×ˢ (totals k C)).image (fun p => p.1 + p.2)

private theorem totals_card (k C : ℕ) : (totals k C).card ≤ (k + 2) ^ C := by
  have hc : (choices k).card ≤ k + 2 := by
    unfold choices
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact Finset.card_image_le.trans (Finset.card_range (k + 1)).le
  induction C with
  | zero => simp [totals]
  | succ C ih =>
    rw [totals, pow_succ']
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul hc ih

private theorem mem_totals {k C : ℕ} (L : List ℕ) (hlen : L.length ≤ C)
    (hmax : (L.map (fun e => 2 ^ e)).sum ≤ 2 ^ k) :
    (L.map (fun e => 2 ^ e)).sum ∈ totals k C := by
  induction C generalizing L with
  | zero =>
    have h : L = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    simp [h, totals]
  | succ C ih =>
    rw [totals]
    cases L with
    | nil =>
      have hz := ih [] (Nat.zero_le _) (by simp)
      exact Finset.mem_image.mpr ⟨(0, 0),
        Finset.mem_product.mpr ⟨by simp [choices], hz⟩, rfl⟩
    | cons e L =>
      simp only [List.map_cons, List.sum_cons] at hmax ⊢
      have he : 2 ^ e ≤ 2 ^ k := (Nat.le_add_right _ _).trans hmax
      have he' : e ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
      have hm : 2 ^ e ∈ choices k :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨e, Finset.mem_range.mpr (Nat.lt_succ_of_le he'), rfl⟩)
      have ht := ih L (Nat.le_of_succ_le_succ hlen) ((Nat.le_add_left _ _).trans hmax)
      exact Finset.mem_image.mpr ⟨(2 ^ e, (L.map (fun i => 2 ^ i)).sum),
        Finset.mem_product.mpr ⟨hm, ht⟩, rfl⟩

/-- A feasible size never exceeds the number of inputs. -/
theorem size_le_cube {k B t : ℕ} (h : (B + 4) * t ^ 2 ≤ 4 * (2 ^ k) ^ 2) :
    t ≤ 2 ^ k := by
  have h' : 4 * t ^ 2 ≤ 4 * (2 ^ k) ^ 2 :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left 4 B)).trans h
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_left h' (by decide))

/-- Above a fixed dyadic threshold there are only polynomially many possible sizes. -/
theorem upper_sizes_card {k d : ℕ} (hd : d ≤ k) (H : Finset ℕ)
    (hH : ∀ t ∈ H, ∃ B : ℕ, (B + 4) * t ^ 2 ≤ 4 * (2 ^ k) ^ 2 ∧
      ∃ powers : List ℕ, powers.length ≤ 2 ^ B ∧
        (powers.map (fun e => 2 ^ e)).sum = t) :
    (H.filter fun t => 2 ^ (k - d) ≤ t).card ≤ (k + 2) ^ (2 ^ (4 * (2 ^ d) ^ 2)) := by
  refine (Finset.card_le_card ?_).trans (totals_card k _)
  intro t ht
  obtain ⟨hmem, ht⟩ := Finset.mem_filter.mp ht
  obtain ⟨B, hb, L, hlength, hsum⟩ := hH t hmem
  have hB : B ≤ 4 * (2 ^ d) ^ 2 := by
    apply Nat.le_of_mul_le_mul_right (c := (2 ^ (k - d)) ^ 2) _ (by positivity)
    calc
      B * (2 ^ (k - d)) ^ 2 ≤ (B + 4) * t ^ 2 :=
          Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left ht 2)
      _ ≤ 4 * (2 ^ k) ^ 2 := hb
      _ = 4 * (2 ^ d) ^ 2 * (2 ^ (k - d)) ^ 2 := by
          rw [Nat.mul_assoc, ← mul_pow, ← pow_add, Nat.add_sub_of_le hd]
  have hu := size_le_cube hb
  rw [← hsum] at hu ⊢
  exact mem_totals L (hlength.trans (Nat.pow_le_pow_right (by decide) hB)) hu

/-- Counts below the threshold are bounded by the entire initial interval. -/
theorem sizes_card {k d : ℕ} (hd : d ≤ k) (H : Finset ℕ)
    (hH : ∀ t ∈ H, ∃ B : ℕ, (B + 4) * t ^ 2 ≤ 4 * (2 ^ k) ^ 2 ∧
      ∃ powers : List ℕ, powers.length ≤ 2 ^ B ∧
        (powers.map (fun e => 2 ^ e)).sum = t) :
    H.card ≤ 2 ^ (k - d) + (k + 2) ^ (2 ^ (4 * (2 ^ d) ^ 2)) := by
  have hsub : H ⊆ Finset.range (2 ^ (k - d)) ∪ (H.filter fun t => 2 ^ (k - d) ≤ t) := by
    intro t ht
    rcases lt_or_ge t (2 ^ (k - d)) with h | h
    · exact Finset.mem_union.mpr (.inl (Finset.mem_range.mpr h))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨ht, h⟩))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_range _).le (upper_sizes_card hd H hH)))

private theorem shifted_poly_div_pow (C : ℕ) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 2) ^ C / 2 ^ k) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt C
    (by exact one_lt_two : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 2)).mul_const (2 ^ 2)
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards with k
  change ((↑(k + 2) : ℝ) ^ C / 2 ^ (k + 2)) * 2 ^ 2 = _
  rw [Nat.cast_add, Nat.cast_ofNat, pow_add, div_mul_eq_div_div, div_mul_cancel₀ _ (by positivity)]

private theorem cutoff_ratio {d k : ℕ} (h : d ≤ k) :
    (2 : ℝ) ^ (k - d) / 2 ^ k = (1 / 2 : ℝ) ^ d := by
  calc
    (2 : ℝ) ^ (k - d) / 2 ^ k = 2 ^ (k - d) / (2 ^ (k - d) * 2 ^ d) := by
      rw [← pow_add, Nat.sub_add_cancel h]
    _ = (1 / 2 : ℝ) ^ d := by
      rw [div_mul_cancel_left₀ (by positivity), div_pow, one_pow, one_div]

/-- Density zero for an arbitrary family, uniformly over whatever ambient
dimensions or index sets produced its members. -/
theorem density_zero (H : ℕ → Finset ℕ)
    (hH : ∀ k t, t ∈ H k → ∃ B : ℕ, (B + 4) * t ^ 2 ≤ 4 * (2 ^ k) ^ 2 ∧
      ∃ powers : List ℕ, powers.length ≤ 2 ^ B ∧
        (powers.map (fun e => 2 ^ e)).sum = t) :
    Tendsto (fun k : ℕ => ((H k).card : ℝ) / 2 ^ k) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro x hx
    filter_upwards with k
    exact hx.trans_le (by positivity)
  · intro ε hε
    obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hε (one_half_lt_one : (1 : ℝ) / 2 < 1)
    have hp := (shifted_poly_div_pow (2 ^ (4 * (2 ^ d) ^ 2))).eventually_lt_const
      (sub_pos.mpr hd)
    filter_upwards [eventually_ge_atTop d, hp] with k hk hp'
    have hcard : ((H k).card : ℝ) ≤ 2 ^ (k - d) + ((k : ℝ) + 2) ^ (2 ^ (4 * (2 ^ d) ^ 2)) := by
      exact_mod_cast sizes_card hk (H k) (hH k)
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ 2 ^ k))
    rw [add_div, cutoff_ratio hk]
    exact lt_sub_iff_add_lt'.mp hp'

#print axioms density_zero

end GJ
