import GeoLabelGrowth
import GeoLabelScale
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Ring.Pow

/-!
# A finite encoding of the nonuniform mesh

Each half of the centered interval has grid distances
`a * ((1+δ)^s - 1)` from the cut. The next step is exactly δ times
the preceding distance plus the offset a, with δ = ℓ⁻¹². Clipping at
zero and comparing by weak inequalities gives the paper's half-open
cells. Repeated endpoints cause no extra distinctions. At most
4ℓ¹³ subdivisions on either half suffice. A pair in one cell has
distance at most δ times the first point's distance to the cut plus a,
and in particular at most δ.
-/

set_option autoImplicit false

namespace GeoLabel

open Real

noncomputable section

def offset (ℓ : ℕ) : ℝ := (2 : ℝ)^(-(7*(ℓ:ℝ)/2))

def steps (ℓ : ℕ) : ℕ := ℓ^12 * (4 * ℓ)

def mark (ℓ s : ℕ) : ℝ := offset ℓ * ((1 + width ℓ)^s - 1)

abbrev Test (ℓ : ℕ) := Option (Bool × Fin (steps ℓ + 1))

/-- Thresholds in the actual half-open interval, with excess steps clipped. -/
def cut (ℓ : ℕ) : Test ℓ → ℝ
  | none => 0
  | some (false, s) => min 0 (mark ℓ s.val - 1/2)
  | some (true, s) => max 0 (1/2 - mark ℓ s.val)

/-- All comparisons with half-open mesh boundaries specify exactly one cell. -/
def yCell (ℓ : ℕ) (y : ℝ) : Test ℓ → Prop := fun t => cut ℓ t ≤ y

theorem test_count (ℓ : ℕ) :
    Fintype.card (Test ℓ) = 8 * ℓ^13 + 3 := by
  simp [Test, steps]
  ring

theorem width_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < width ℓ := by
  have h : 0 < ℓ := hℓ
  unfold width
  positivity

theorem offset_pos (ℓ : ℕ) : 0 < offset ℓ := by unfold offset; positivity

theorem offset_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : offset ℓ ≤ 1/2 := by
  have h : 1 ≤ (ℓ:ℝ) := by exact_mod_cast hℓ
  calc
    _ ≤ (2:ℝ)^(-(1:ℝ)) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 1/2 := by rw [rpow_neg (by norm_num), rpow_one, one_div]

@[simp] theorem mark_zero (ℓ : ℕ) : mark ℓ 0 = 0 := by simp [mark]

theorem mark_succ (ℓ s : ℕ) :
    mark ℓ (s+1) = mark ℓ s + width ℓ * (mark ℓ s + offset ℓ) := by
  unfold mark
  rw [pow_succ]
  ring

/-- A block of ℓ¹² steps at least doubles distance plus offset. -/
private theorem block_growth {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    2 ≤ (1 + width ℓ)^(ℓ^12) := by
  have hp := width_pos hℓ
  have hl : 0 < ℓ := hℓ
  have he : ((ℓ^12:ℕ):ℝ) * width ℓ = 1 := by
    unfold width
    rw [Nat.cast_pow, mul_div_cancel₀ _ (by positivity)]
  linarith only [he, one_add_mul_le_pow (a := width ℓ) (by linarith) (ℓ^12)]

theorem mark_reaches {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 1/2 ≤ mark ℓ (steps ℓ) := by
  have h : 1 ≤ offset ℓ * (2:ℝ)^(4 * ℓ) := by
    unfold offset
    rw [← rpow_natCast (2:ℝ) (4*ℓ), ← rpow_add (by norm_num : (0:ℝ)<2)]
    apply one_le_rpow (by norm_num)
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) ℓ]
  have h' := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (block_growth hℓ) (4*ℓ))
    (offset_pos ℓ).le
  unfold mark steps
  rw [pow_mul]
  linarith only [h, h', offset_le hℓ]

/-- Distances from the cut, covering the two endpoint conventions. -/
private theorem common_interval {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {u v : ℝ}
    (h : (0 ≤ u ∧ u < 1/2 ∧ ∀ s ≤ steps ℓ, mark ℓ s ≤ u ↔ mark ℓ s ≤ v) ∨
      (0 < u ∧ u ≤ 1/2 ∧ ∀ s ≤ steps ℓ, u ≤ mark ℓ s ↔ v ≤ mark ℓ s)) :
    ∃ i < steps ℓ, mark ℓ i ≤ u ∧ u ≤ mark ℓ (i+1) ∧
      mark ℓ i ≤ v ∧ v ≤ mark ℓ (i+1) := by
  classical
  rcases h with ⟨hu, hv, he⟩ | ⟨hu, hv, he⟩
  · have hl := hv.trans_le (mark_reaches hℓ)
    have hex : ∃ i, u < mark ℓ i := ⟨_, hl⟩
    have hpos : 0 < Nat.find hex := by
      by_contra! hn
      have := Nat.find_spec hex
      rw [show Nat.find hex = 0 by omega, mark_zero] at this
      exact this.not_ge hu
    let i := Nat.find hex - 1
    have hi : i+1 = Nat.find hex := by unfold i; omega
    have hs : Nat.find hex ≤ steps ℓ := Nat.find_min' hex hl
    have hu' : mark ℓ i ≤ u := le_of_not_gt (Nat.find_min hex (show i < Nat.find hex by omega))
    have hv' : u < mark ℓ (i+1) := hi.symm ▸ Nat.find_spec hex
    exact ⟨i, by omega, hu', hv'.le, (he i (by omega)).mp hu',
      (lt_of_not_ge (fun h => hv'.not_ge ((he (i+1) (by omega)).mpr h))).le⟩
  · have hl := hv.trans (mark_reaches hℓ)
    have hex : ∃ i, u ≤ mark ℓ i := ⟨_, hl⟩
    have hpos : 0 < Nat.find hex := by
      by_contra! hn
      have := Nat.find_spec hex
      rw [show Nat.find hex = 0 by omega, mark_zero] at this
      exact hu.not_ge this
    let i := Nat.find hex - 1
    have hi : i+1 = Nat.find hex := by unfold i; omega
    have hs : Nat.find hex ≤ steps ℓ := Nat.find_min' hex hl
    have hu' : mark ℓ i < u := lt_of_not_ge (Nat.find_min hex (show i < Nat.find hex by omega))
    have hv' : u ≤ mark ℓ (i+1) := hi.symm ▸ Nat.find_spec hex
    exact ⟨i, by omega, hu'.le, hv',
      (lt_of_not_ge (fun h => hu'.not_ge ((he i (by omega)).mpr h))).le,
      (he (i+1) (by omega)).mp hv'⟩

private theorem interval_diameter {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {u v : ℝ}
    (h : ∃ i < steps ℓ, mark ℓ i ≤ u ∧ u ≤ mark ℓ (i+1) ∧
      mark ℓ i ≤ v ∧ v ≤ mark ℓ (i+1)) :
    |u - v| ≤ width ℓ * (u + offset ℓ) := by
  obtain ⟨i, _, ha, hb, hc, hd⟩ := h
  have hmul := mul_le_mul_of_nonneg_left
    (show mark ℓ i + offset ℓ ≤ u + offset ℓ by linarith) (width_pos hℓ).le
  rw [mark_succ] at hb hd
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem cell_diameter_at {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x y : ℝ}
    (hx : -(1/2) ≤ x ∧ x < 1/2) (he : yCell ℓ x = yCell ℓ y) :
    |x-y| ≤ width ℓ * (1/2 - |x| + offset ℓ) := by
  have same (i : Test ℓ) : cut ℓ i ≤ x ↔ cut ℓ i ≤ y := Iff.of_eq (congrFun he i)
  have hs : 0 ≤ x ↔ 0 ≤ y := same none
  by_cases h : 0 ≤ x
  · have hy := hs.mp h
    have ht : ∀ s ≤ steps ℓ, 1/2 - x ≤ mark ℓ s ↔ 1/2 - y ≤ mark ℓ s := by
      intro s hq
      have hh := same (some (true, ⟨s, by omega⟩))
      change max 0 (1/2 - mark ℓ s) ≤ x ↔ max 0 (1/2 - mark ℓ s) ≤ y at hh
      rw [max_le_iff, max_le_iff, and_iff_right h, and_iff_right hy] at hh
      constructor
      · intro hu
        have := hh.mp (by linarith only [hu])
        linarith only [this]
      · intro hu
        have := hh.mpr (by linarith only [hu])
        linarith only [this]
    have h' := interval_diameter hℓ (common_interval (u := 1/2-x) (v := 1/2-y) hℓ
      (Or.inr ⟨by linarith [hx.2], by linarith, ht⟩))
    rw [abs_of_nonneg h]
    rwa [show 1/2 - x - (1/2 - y) = -(x-y) by ring, abs_neg] at h'
  · have hy : ¬0 ≤ y := mt hs.mpr h
    have ht : ∀ s ≤ steps ℓ, mark ℓ s ≤ 1/2 + x ↔ mark ℓ s ≤ 1/2 + y := by
      intro s hq
      have hh := same (some (false, ⟨s, by omega⟩))
      change min 0 (mark ℓ s - 1/2) ≤ x ↔ min 0 (mark ℓ s - 1/2) ≤ y at hh
      rw [min_le_iff, min_le_iff, or_iff_right h, or_iff_right hy] at hh
      constructor
      · intro hu
        have := hh.mp (by linarith only [hu])
        linarith only [this]
      · intro hu
        have := hh.mpr (by linarith only [hu])
        linarith only [this]
    have h' := interval_diameter hℓ (common_interval (u := 1/2+x) (v := 1/2+y) hℓ
      (Or.inl ⟨by linarith [hx.1], by linarith, ht⟩))
    rw [abs_of_neg (lt_of_not_ge h), sub_neg_eq_add]
    rwa [show 1/2 + x - (1/2 + y) = x-y by ring] at h'

theorem cell_diameter {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x y : ℝ}
    (hx : -(1/2) ≤ x ∧ x < 1/2) (he : yCell ℓ x = yCell ℓ y) :
    |x-y| ≤ width ℓ :=
  (cell_diameter_at hℓ hx he).trans
    (mul_le_of_le_one_right (width_pos hℓ).le (by linarith [abs_nonneg x, offset_le hℓ]))

#print axioms test_count
#print axioms mark_reaches
#print axioms cell_diameter_at
#print axioms cell_diameter

end
end GeoLabel
