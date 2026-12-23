import GeoLabelUniform
import GeoLabelMesh

/-!
# Counting centered mesh words

After the common carry word is chosen, each phase has two real
parameters modulo one. A centered sample is at least a threshold
if and only if the floor after subtracting the threshold reaches
the rounding integer. We count these floors together, using arbitrary
fixed centers for the offsets. The resulting cost is polynomial in k
and ℓ, including exact hits on mesh boundaries.
-/

set_option autoImplicit false

namespace GeoLabel

open MatrixLabel

noncomputable section

def adaptivePrice (k ℓ : ℕ) :=
  carryPrice k * floorPrice (k * (8 * ℓ^13 + 4)) (2*k+3) 2

private def residues (G : Grid) (u : ℝ) : ℝ × ℝ :=
  (Int.fract (u * ⌊G.a⌋), Int.fract (u * ⌊G.d⌋))

private def reduced (j p : ℤ) (u : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1 + j * z.2 + u * p

private theorem reduced_center (G : Grid) (u : ℝ) (j : ℤ) :
    center (u * G.ticks j) =
      center (reduced j (G.carry j) u (residues G u)) := by
  let b := ⌊u * ⌊G.a⌋⌋ + j * ⌊u * ⌊G.d⌋⌋
  have h : reduced j (G.carry j) u (residues G u) = u * G.ticks j - b := by
    rw [G.ticks_eq]
    simp only [reduced, residues, Int.fract, b]
    push_cast
    ring
  rw [h, center_sub_int]

private theorem reduced_size {k : ℕ} (G : Grid) {u : ℝ} (hu : |u| ≤ 1)
    (i : Fin k) :
    |reduced (atPos i) (G.carry (atPos i)) u (residues G u)| ≤ 2*k + 2 := by
  have hj := abs_offset (atPos_le i)
  have hc := abs_offset (G.carry_bound _ (atPos_le i))
  have h₁ := mul_le_mul hj (abs_fract_le (u * ⌊G.d⌋)) (abs_nonneg _) (Nat.cast_nonneg _)
  have h₂ := mul_le_mul hu hc (abs_nonneg _) zero_le_one
  unfold reduced residues
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_mul, abs_mul]
  push_cast at h₂
  linarith only [h₁, h₂, abs_fract_le (u * ⌊G.a⌋)]

private def shift {ℓ : ℕ} : Option (Test ℓ) → ℝ
  | none => 1/2
  | some t => -cut ℓ t

private theorem tests_determine {ℓ : ℕ} {x y : ℝ}
    (h : ∀ t : Option (Test ℓ), ⌊x + shift t⌋ = ⌊y + shift t⌋) :
    yCell ℓ (center x) = yCell ℓ (center y) := by
  have test (t : Test ℓ) (z : ℝ) :
      cut ℓ t ≤ center z ↔ ⌊z + shift (ℓ:=ℓ) none⌋ ≤ ⌊z + shift (some t)⌋ := by
    rw [Int.le_floor]
    simp only [center, nearest, shift]
    constructor <;> intro h' <;> linarith
  funext t
  apply propext
  change cut ℓ t ≤ center x ↔ cut ℓ t ≤ center y
  rw [test, test, h none, h (some t)]

variable {α : Type*} {P : α → Prop} {k : ℕ} {u : ℝ}

private theorem fixed_carries (ℓ : ℕ) (G : α → Grid) (hu : |u| ≤ 1)
    (p : Fin k → ℤ) (hp : ∀ a, P a → ∀ i, (G a).carry (atPos i) = p i) :
    Cost P (fun a (i : Fin k) => yCell ℓ (center (u * (G a).ticks (atPos i))))
      (floorPrice (k * (8 * ℓ^13 + 4)) (2*k+3) 2) := by
  let F (i : Fin k × Option (Test ℓ)) (z : ℝ × ℝ) :=
    reduced (atPos i.1) (p i.1) u z + shift i.2
  have hF (i) : IsAffine (F i) := by
    intro x y t
    simp [F, reduced]
    ring
  let x (a : α) := residues (G a) u
  let b (i : Fin k × Option (Test ℓ)) := ⌊shift i.2⌋
  have hw (a : α) (ha : P a) (i) :
      |⌊F i (x a)⌋ - b i| ≤ ((2*k+3:ℕ):ℤ) := by
    apply abs_floor_sub_le
    unfold F b x
    rw [← hp a ha]
    push_cast
    have hv := abs_le.mp (reduced_size (G a) hu i.1)
    apply abs_le.mpr
    constructor <;> linarith only [hv, Int.floor_le (shift i.2), Int.lt_floor_add_one (shift i.2)]
  have h := Cost.floor_formulas (P:=P) (v := fun a i => ⌊F i (x a)⌋)
    F hF x b (2*k+3) (fun _ _ _ => rfl) hw
  have hcard : Fintype.card (Fin k × Option (Test ℓ)) = k * (8 * ℓ^13 + 4) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, test_count]
  rw [hcard, Module.finrank_prod, Module.finrank_self] at h
  apply h.determines
  intro a ha a' ha' he
  funext i
  rw [reduced_center, reduced_center, hp a ha, hp a' ha']
  exact tests_determine (fun t => congrFun he (i,t))

/-- The adaptive mesh needs no prescribed cell at all. -/
theorem adaptive_word (ℓ : ℕ) (G : α → Grid) (hu : |u| ≤ 1) :
    Cost P (fun a (i : Fin k) => yCell ℓ (center (u * (G a).ticks (atPos i))))
      (adaptivePrice k ℓ) := by
  refine (carries (k:=k) G).branch ?_
  intro p
  exact fixed_carries ℓ G hu p (fun _ h => congrFun h.2)

#print axioms adaptive_word

end
end GeoLabel
