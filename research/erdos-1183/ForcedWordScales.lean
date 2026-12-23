import ForcedWordCount

/-!
# Dyadic scales and the choice of a half

The cut at U = m + ceil(log₂ m) + shift separates the future
roundings. Any subset of positive integer rounding indices can be
retained. No positions, labels, or signs are sampled in this choice.
The growth condition on U and size of the initial scale are explicit
inputs below.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace ForcedWord

/-- The scale convention, including the strict lower endpoint. -/
def AtScale (m d : ℕ) : Prop := 2^(m-1) < d ∧ d ≤ 2^m

variable {m d u x k N : ℕ}

theorem AtScale.pos (h : AtScale m d) : 0 < m := by
  by_contra! hzero
  have : m = 0 := by omega
  simp [AtScale, this] at h
  omega

theorem AtScale.step_pos (h : AtScale m d) : 0 < d :=
  (show 0 < 2^(m-1) by positivity).trans h.1

theorem AtScale.log_le (h : AtScale m d) :
    (m:ℝ) ≤ Real.logb 2 (2 * d) := by
  have hh : 2^m ≤ 2*d := by
    calc
      _ = 2^((m-1)+1) := congrArg (fun n : ℕ => 2^n) (Nat.sub_add_cancel h.pos).symm
      _ = 2 * 2^(m-1) := pow_succ' _ _
      _ ≤ _ := Nat.mul_le_mul_left _ h.1.le
  have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity : (0:ℝ) < 2^m) (by exact_mod_cast hh : (2:ℝ)^m ≤ 2*d)
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one] at he

theorem scale_of_large {m₀ : ℕ} (hm : 0 < m₀) (hd : 2^(m₀-1) < d) :
    m₀ ≤ Nat.clog 2 d ∧ AtScale (Nat.clog 2 d) d := by
  have h₁ : m₀-1 < Nat.clog 2 d := (Nat.lt_clog_iff_pow_lt (by decide)).mpr hd
  have h₂ : (Nat.clog 2 d - 1) < Nat.clog 2 d := by omega
  exact ⟨by omega, (Nat.lt_clog_iff_pow_lt (by decide)).mp h₂, Nat.le_pow_clog (by decide) _⟩

/-- The rounded multiple of 2^(l+1), divided by 2^(l+1). -/
def cell (l n : ℕ) : ℕ := (n / 2^l + 1) / 2

theorem cell_eq {n j l U : ℕ} (h : n / 2^U = j / 2^U) (hl : U ≤ l) :
    cell l n = cell l j := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hl
  simp only [cell, pow_add, ← Nat.div_div_eq_div_mul, h]

def edge (shift m : ℕ) : ℕ := m + Nat.clog 2 m + shift

/-- Scale constants. The product b*c is denoted by lower. -/
structure Config where
  lower : ℝ
  α : ℝ
  B : ℕ
  start : ℕ
  shift : ℕ
  lower_pos : 0 < lower
  lower_le : lower ≤ α / 2
  α_le : α ≤ 1/2
  B_large : 1 < B
  start_large : 1 < start
  floor_room : 2 ≤ α * start
  room : 4 * B ≤ 2^shift
  growth : ∀ j ≥ start, (edge shift j : ℝ) ≤ (j:ℝ) ^ (1001 / 1000 : ℝ)
  retained : ℕ → Prop

namespace Config

variable (c : Config)

def t (m : ℕ) : ℕ := ⌊c.α * m⌋₊
def h (m : ℕ) : ℕ := c.B * m
def U (m : ℕ) : ℕ := edge c.shift m
def Main (m k : ℕ) : Prop := c.lower * m ≤ k ∧ (k:ℝ) ≤ 2 * c.α * m
def Middle (m k : ℕ) : Prop := c.lower * m / 2 ≤ k ∧ (k:ℝ) ≤ 2 * c.α * m
def ordinary (m x d k : ℕ) : Prop :=
  ∀ j < k, ∀ l : ℕ, c.retained (l+1) → (m:ℝ) ^ (1001 / 1000 : ℝ) < (l:ℝ)+1 →
    cell l (x + j*d) = cell l x
def internal (m x d k : ℕ) : Prop :=
  ∀ j < k, ∀ l : ℕ, c.retained (l+1) → c.U m ≤ l → cell l (x + j*d) = cell l x

theorem internal_ordinary (hm : c.start ≤ m) (hi : c.internal m x d k) :
    c.ordinary m x d k := by
  intro j hj l hr hl
  have hU : (c.U m:ℝ) < ↑l+1 := (c.growth m hm).trans_lt hl
  have hU' : c.U m < l+1 := by exact_mod_cast hU
  exact hi j hj l hr (by omega)

theorem α_pos : 0 < c.α := by linarith [c.lower_pos, c.lower_le]

theorem t_le (m : ℕ) : (c.t m:ℝ) ≤ c.α * m :=
  Nat.floor_le (mul_nonneg c.α_pos.le (Nat.cast_nonneg _))

theorem t_lower (hm : c.start ≤ m) : c.α * m / 2 ≤ c.t m := by
  have hsize := c.floor_room.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) c.α_pos.le)
  unfold t
  linarith [Nat.lt_floor_add_one (c.α * m)]

theorem t_main (hm : c.start ≤ m) : c.Main m (c.t m) := by
  constructor
  · linarith [mul_le_mul_of_nonneg_right c.lower_le (Nat.cast_nonneg m), c.t_lower hm]
  · linarith [c.t_le m, mul_nonneg c.α_pos.le (Nat.cast_nonneg m)]

theorem t_pos (hm : c.start ≤ m) : 0 < c.t m := by
  have hsize := c.floor_room.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) c.α_pos.le)
  have h : (0:ℝ) < c.t m := by linarith [c.t_lower hm]
  exact Nat.cast_pos.mp h

theorem h_pos (hm : c.start ≤ m) : 0 < c.h m :=
  Nat.mul_pos (by have := c.B_large; omega) (by have := c.start_large; omega)

theorem main_le_h (hk : c.Main m k) : k ≤ c.h m := by
  have ht : (k:ℝ) ≤ m := by
    linarith [hk.2, mul_le_mul_of_nonneg_right c.α_le (Nat.cast_nonneg m)]
  exact (Nat.cast_le.mp ht).trans (Nat.le_mul_of_pos_left m (by have := c.B_large; omega))

theorem span (hd : AtScale m d) (hu : u ≤ c.h m) :
    2*u*d ≤ 2 ^ c.U m := by
  have hu' : u ≤ c.B * m := hu
  calc
    _ ≤ 2 * (c.B * m) * 2^m := Nat.mul_le_mul (Nat.mul_le_mul_left _ hu') hd.2
    _ = 2^m * m * (2*c.B) := by ring
    _ ≤ 2^m * 2^(Nat.clog 2 m) * 2^c.shift :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _))
        (by have := c.room; omega)
    _ = _ := by rw [U, edge, pow_add, pow_add]

/-- Sharing a coarse cell forces agreement of every future rounding. -/
theorem shared (he : ∀ j < u, (x + j*d) / 2^c.U m = x / 2^c.U m) :
    c.internal m x d u :=
  fun j hj _ _ hl => cell_eq (he j hj) hl

/-- A block crosses at most one coarse boundary. -/
theorem one_half (hd : AtScale m d) (hu : u ≤ c.h m) :
    c.internal m x d u ∨ c.internal m (x + u*d) d u := by
  let P := 2^c.U m
  have hp : 0 < P := by unfold P; positivity
  by_cases hh : ∀ j < u, (x + j*d) / P = x / P
  · exact Or.inl (c.shared hh)
  push_neg at hh
  obtain ⟨i, hi, hne⟩ := hh
  have ih : x / P < (x + i*d) / P :=
    lt_of_le_of_ne (Nat.div_le_div_right (Nat.le_add_right _ _)) (Ne.symm hne)
  have hu' : x / P < (x + u*d) / P :=
    ih.trans_le (Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right d hi.le) x))
  right
  apply c.shared
  intro j hj
  have hl : (x + u*d) / P ≤ (x + u*d + j*d) / P :=
    Nat.div_le_div_right (Nat.le_add_right _ _)
  have hsp : u*d + j*d ≤ P := by
    rw [← Nat.add_mul]
    exact (Nat.mul_le_mul_right d (show u+j ≤ 2*u by omega)).trans (c.span hd hu)
  have hb : (x + u*d + j*d) / P ≤ x / P + 1 :=
    (Nat.div_le_div_right (show x + u*d + j*d ≤ x + P by omega)).trans_eq
      (Nat.add_div_right x hp)
  change (x + u*d + j*d) / P = (x + u*d) / P
  omega

/-- Select the initial half whenever possible. -/
def offset (m x d u : ℕ) : ℕ := if c.internal m x d u then 0 else u

theorem offset_le : c.offset m x d u ≤ u := by
  unfold offset
  split <;> omega

theorem selected_internal (hd : AtScale m d) (hu : u ≤ c.h m) :
    c.internal m (x + c.offset m x d u * d) d u := by
  by_cases hi : c.internal m x d u
  · simpa only [offset, if_pos hi, zero_mul, add_zero] using hi
  · rw [offset, if_neg hi]
    exact (c.one_half hd hu).resolve_left hi

def selected (m x d u j : ℕ) : ℕ :=
  x + (j*(2*u) + c.offset m (x + j*(2*u)*d) d u)*d

theorem selected_valid (hd : AtScale m d) (hu : u ≤ c.h m)
    (hfit : Inside N x d k) {j : ℕ} (hj : j < k / (2*u)) :
    Inside N (c.selected m x d u j) d u ∧ c.internal m (c.selected m x d u j) d u := by
  constructor
  · apply hfit.sub
    have hoff := c.offset_le (m := m) (x := x + j*(2*u)*d) (d := d) (u := u)
    have he := (Nat.mul_le_mul_right (2*u) (show j+1 ≤ k/(2*u) from hj)).trans
      (Nat.div_mul_le_self k (2*u))
    rw [Nat.succ_mul] at he
    omega
  · unfold selected
    rw [Nat.add_mul, ← Nat.add_assoc]
    exact c.selected_internal hd hu

theorem collect {s : Sign} {a : ℝ} (m : ℕ) (ha : 0 ≤ a) (hu : 0 < u) (hk : 2*u ≤ k)
    (hall : ∀ j < k / (2*u), Balanced s a (c.selected m x d u j) d u) :
    Balanced s (a/4) x d k := by
  apply blocks ha hu hk
  exact fun j hj => ⟨c.offset m (x + j*(2*u)*d) d u, c.offset_le, hall j hj⟩

#print axioms t_main
#print axioms one_half
#print axioms selected_valid
#print axioms collect

end Config
end ForcedWord
