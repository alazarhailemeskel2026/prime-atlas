import MatrixLabelRounding

/-!
# Dyadic grid boundaries

On an interval shorter than 2^U, there is at most one future index at
which the rounded value changes. This proof allows arbitrary real endpoints
and uses strict inequality at the left endpoint of a crossing, so ties in
the nearest-integer convention are included.
-/

set_option autoImplicit false

namespace MatrixLabel
noncomputable section

/-- Signed offsets based at a site in the word. -/
def offset {k : ℕ} (a i : Fin k) : ℤ := (i.val : ℤ) - a.val

@[simp] theorem offset_self {k : ℕ} (a : Fin k) : offset a a = 0 := sub_self _

theorem offset_bound {k : ℕ} (a i : Fin k) : |offset a i| ≤ (k : ℤ) := by
  unfold offset
  rw [abs_le]
  omega

theorem offset_inj {k : ℕ} (a : Fin k) : Function.Injective (offset a) := by
  intro i j h
  unfold offset at h
  exact Fin.ext (by omega)

namespace Grid

def actual (n d : ℝ) (l : ℕ) : Grid := ⟨n / 2^l + 1/2,d / 2^l⟩

def nearest (l : ℕ) (x : ℝ) : ℤ := ⌊x / 2^l + 1/2⌋

theorem actual_ticks (n d : ℝ) (l : ℕ) (j : ℤ) :
    (actual n d l).ticks j = nearest l (n + j*d) := by
  unfold ticks actual nearest
  dsimp
  rw [add_div,mul_div_assoc]
  congr 1
  ring

theorem nearest_mono (l : ℕ) : Monotone (nearest l) := by
  intro a b h
  exact Int.floor_mono (add_le_add (div_le_div_of_nonneg_right h (by positivity)) le_rfl)

theorem nearest_step {a b : ℝ} {l : ℕ} (h : b-a < (2 : ℝ)^l) :
    nearest l b ≤ nearest l a + 1 := by
  have hs : b / (2 : ℝ)^l - a / (2 : ℝ)^l < 1 := by
    rw [← sub_div, div_lt_iff₀ (by positivity), one_mul]
    exact h
  unfold nearest
  rw [← Int.floor_add_one]
  exact Int.floor_mono (by linarith)

/-- A boundary of grid p+1 is an odd multiple of 2^p. -/
def boundary (p : ℕ) (z : ℤ) := (2*z - 1) * 2^p

theorem crossed {a b : ℝ} {p : ℕ} (hab : a ≤ b)
    (h : nearest (p+1) a ≠ nearest (p+1) b) :
    ∃ z : ℤ, a < boundary p z ∧ (boundary p z : ℝ) ≤ b := by
  let z := nearest (p+1) b
  have hlt : a / 2^(p+1) + 1/2 < (z : ℝ) :=
    Int.floor_lt.mp (lt_of_le_of_ne (nearest_mono _ hab) h)
  have hle : (z : ℝ) ≤ b / 2^(p+1) + 1/2 := Int.floor_le _
  have hl := (div_lt_iff₀ (show 0 < (2 : ℝ)^(p+1) by positivity)).mp
    (lt_sub_iff_add_lt.mpr hlt)
  have hu := (le_div_iff₀ (show 0 < (2 : ℝ)^(p+1) by positivity)).mp
    (sub_le_iff_le_add.mpr hle)
  refine ⟨z,?_⟩
  rw [pow_succ] at hl hu
  unfold boundary
  push_cast
  constructor <;> linarith

private theorem distinct {p q : ℕ} (h : p < q) (z w : ℤ) :
    boundary p z ≠ boundary q w := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  intro he
  have he' : (2*z-1)*2^p = 2*((2*w-1)*2^d)*2^p := by
    rw [show (2*z-1)*2^p = boundary p z by rfl,he,boundary,pow_add,pow_succ]
    ring
  have hc := mul_right_cancel₀ (show (2 : ℤ)^p ≠ 0 by positivity) he'
  omega

private theorem nearby_multiples {x y : ℤ} {a b : ℝ} {U : ℕ}
    (hs : b-a < (2 : ℝ)^U)
    (hx : (2 : ℤ)^U ∣ x) (hy : (2 : ℤ)^U ∣ y)
    (h₁ : a < x ∧ (x : ℝ) ≤ b) (h₂ : a < y ∧ (y : ℝ) ≤ b) : x = y := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  push_cast at h₁ h₂
  have hp : 0 ≤ (2 : ℝ)^U := by positivity
  rcases lt_trichotomy u v with h | h | h
  · have h' : (u : ℝ)+1 ≤ v := by exact_mod_cast (show u+1 ≤ v by omega)
    linarith [mul_le_mul_of_nonneg_left h' hp]
  · rw [h]
  · have h' : (v : ℝ)+1 ≤ u := by exact_mod_cast (show v+1 ≤ u by omega)
    linarith [mul_le_mul_of_nonneg_left h' hp]

theorem crossing_unique {a b : ℝ} {U l k : ℕ} (hab : a ≤ b)
    (hs : b-a < (2 : ℝ)^U) (hl : U < l) (hk : U < k)
    (h₁ : nearest l a ≠ nearest l b) (h₂ : nearest k a ≠ nearest k b) : l = k := by
  cases l with
  | zero => omega
  | succ p =>
    cases k with
    | zero => omega
    | succ q =>
      obtain ⟨z,hz⟩ := crossed hab h₁
      obtain ⟨w,hw⟩ := crossed hab h₂
      have hp : (2 : ℤ)^U ∣ boundary p z :=
        dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : U ≤ p)) _
      have hq : (2 : ℤ)^U ∣ boundary q w :=
        dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : U ≤ q)) _
      have he := nearby_multiples hs hp hq hz hw
      rcases lt_trichotomy p q with h | h | h
      · exact (distinct h z w he).elim
      · rw [h]
      · exact (distinct h w z he.symm).elim

theorem nearest_eq_inside {a b x : ℝ} {l : ℕ} (h : nearest l a = nearest l b)
    (hx : a ≤ x ∧ x ≤ b) : nearest l x = nearest l a :=
  le_antisymm ((nearest_mono l hx.2).trans h.ge) (nearest_mono l hx.1)

theorem ticks_shift {k : ℕ} (i j : Fin k) (x d : ℝ) (l : ℕ) :
    (actual (x + i.val * d) d l).ticks (offset i j) = nearest l (x + j.val * d) := by
  rw [actual_ticks,offset]
  push_cast
  congr 1
  ring

end Grid
#print axioms Grid.crossing_unique
#print axioms Grid.ticks_shift
end
end MatrixLabel
