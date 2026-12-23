import MaskBandCells
import MaskBandPotential

/-!
# Padding at a high band

The path cost of a terminal piece is at most the eighth power of its
persistent ideal count. Under the local ideal bound this costs at most
.004 times the dyadic exponent of L. Passing to the natural quotient
costs at most one further bit. The inequalities use the actual floor
in the selected padding.

For k ≥ 200 and g ≥ L^.96 the padding is at least L^.95. Choosing
the top band gives the stronger L^.99, sufficient for the progression
step when the K-th largest band lies below L^.98.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel LevelProduct
open scoped Classical
noncomputable section

namespace MaskInduction.Band

variable {H : Candidate} {t k d i j₀ j x y : ℕ}
    {B : Cells H d} {S : Finset ℕ} {R : Selection B S}
    {F : MaskInduction.Factor} {q : Leaf H.carrier}

theorem lg_iff (hx : 0 < x) (hy : 0 < y) : lg x ≤ lg y ↔ x ≤ y := by
  rw [lg,lg,Real.logb_le_logb (by norm_num) (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy),
    Nat.cast_le]

theorem lg_pow (x j : ℕ) : lg (x^j) = (j:ℝ) * lg x := by
  rw [lg,Nat.cast_pow,Real.logb_pow]
  rfl

theorem lg_pow_two (j : ℕ) : lg (2^j) = j := by
  rw [lg_pow,lg,Nat.cast_ofNat,Real.logb_self_eq_one (by norm_num),mul_one]

theorem lg_mul (hx : 0 < x) (hy : 0 < y) : lg (x*y) = lg x + lg y := by
  rw [lg,Nat.cast_mul,Real.logb_mul (Nat.cast_pos.mpr hx).ne' (Nat.cast_pos.mpr hy).ne']
  rfl

theorem lg_scale {a : ℝ} (hx : 0 < x) (h : a * k ≤ lg x) :
    ((2^k:ℕ):ℝ)^a ≤ x := by
  rw [dyadic]
  exact (Real.le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.mpr hx)).mp h

/-- The remainder is smaller than the divisor and the quotient
is at least one. -/
theorem lg_floor (hy : 0 < y) (hle : y ≤ x) :
    0 < x / y ∧ lg x - 1 - lg y ≤ lg (x / y) := by
  have hq : 0 < x / y := Nat.div_pos hle hy
  have hp := Nat.le_mul_of_pos_right y hq
  have hm := Nat.mod_lt x hy
  have he := Nat.mod_add_div x y
  have hbound : x ≤ 2 * (y * (x/y)) := by omega
  have hlog := lg_mono (hy.trans_le hle) hbound
  rw [lg_twice (Nat.mul_pos hy hq),lg_mul hy hq] at hlog
  exact ⟨hq,by linarith only [hlog]⟩

theorem psi_cap (hi : i ∈ S) (ht : (R.cell i).At t) (he : R.choice i = some q)
    (hs : (J (U H.carrier t):ℝ) ≤ ((2^k:ℕ):ℝ)^(0.0005:ℝ)) :
    lg q.Ψ ≤ 8 * cap k := by
  have ht' : q.cell.At t := by simpa only [Selection.cell,he] using ht
  have hh : q.h ≤ J (U H.carrier t) := J_mono (Cell.H_active ht')
  have hle := (B.partition _ (R.belongs _ hi)).toPartition.psi_le (R.some_mem hi he)
  refine (lg_mono (show 0 < q.Ψ from psi_pos _) (hle.trans (Nat.pow_le_pow_left hh 8))).trans ?_
  rw [lg_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (lg_cap (J_pos _) hs) (by norm_num)

theorem terminal_log (hi : i ∈ S) (ht : (R.cell i).At t)
    (hq : (R.choice i).isSome = true)
    (hs : (J (U H.carrier t):ℝ) ≤ ((2^k:ℕ):ℝ)^(0.0005:ℝ))
    (hj : 0.96 * (k:ℝ) ≤ R.band i) :
    0 < R.pad i ∧ (R.band i:ℝ) - 1 - 0.004 * k ≤ lg (R.pad i) := by
  obtain ⟨q,he⟩ := Option.isSome_iff_exists.mp hq
  have hp : 0 < q.Ψ := psi_pos _
  have hc := psi_cap hi ht he hs
  unfold cap at hc
  have hle : q.Ψ ≤ 2^(R.band i) := by
    apply (lg_iff hp (by positivity)).mp
    rw [lg_pow_two]
    linarith only [hc,hj,Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨h₁,h₂⟩ := lg_floor hp hle
  rw [lg_pow_two] at h₂
  rw [Selection.pad,he,Cells.pad]
  change 0 < 2^R.band i / q.Ψ ∧ (R.band i:ℝ) - 1 - 0.004 * k ≤ lg (2^R.band i / q.Ψ)
  exact ⟨h₁,by linarith only [h₂,hc]⟩

theorem terminal_pad (hi : i ∈ S) (ht : (R.cell i).At t)
    (hq : (R.choice i).isSome = true) (hk : 200 ≤ k)
    (hs : (J (U H.carrier t):ℝ) ≤ ((2^k:ℕ):ℝ)^(0.0005:ℝ))
    (hj : 0.96 * (k:ℝ) ≤ R.band i) :
    ((2^k:ℕ):ℝ)^(0.95:ℝ) ≤ R.pad i := by
  obtain ⟨hp,hl⟩ := terminal_log hi ht hq hs hj
  have hk' : 200 ≤ (k:ℝ) := by exact_mod_cast hk
  exact lg_scale hp (by linarith only [hk',hl,hj])

theorem terminal_bound (hq : (R.choice i).isSome = true) (hb : R.band i ≤ k) :
    R.pad i ≤ (2^k)^2 := by
  obtain ⟨q,he⟩ := Option.isSome_iff_exists.mp hq
  rw [Selection.pad,he,Cells.pad]
  exact (Nat.div_le_self _ _).trans ((Nat.pow_le_pow_right (by decide) hb).trans
    (Nat.le_self_pow (by decide) _))

theorem top_pad (hi : i ∈ S) (ht : (R.cell i).At t) (hq : (R.choice i).isSome = true)
    (ha : F.H = persistent H (R.cell i).H) (hk : 200 ≤ k)
    (hs : (J (U H.carrier t):ℝ) ≤ ((2^k:ℕ):ℝ)^(0.0005:ℝ))
    (hb : R.band i = k) (hstart : (j₀:ℝ) < 0.98 * k) :
    ((2^k:ℕ):ℝ)^(0.99:ℝ) ≤ R.pad i ∧ 2*2^j₀*F.z ≤ R.pad i := by
  have hk' : 200 ≤ (k:ℝ) := by exact_mod_cast hk
  obtain ⟨hp,hl⟩ := terminal_log hi ht hq hs (by rw [hb]; linarith only [hk'])
  rw [hb] at hl
  have h₉₉ : 0.99 * (k:ℝ) ≤ lg (R.pad i) := by linarith only [hk',hl]
  have hz := (Nat.succ_pos _).trans_le (cell_size ha).1
  have hc := lg_cap hz ((Nat.cast_le.mpr (z_le_active ht ha)).trans hs)
  unfold cap at hc
  refine ⟨lg_scale hp h₉₉, (lg_iff (by positivity) hp).mp ?_⟩
  rw [mul_assoc,lg_twice (by positivity),lg_mul (by positivity) hz,lg_pow_two]
  linarith only [hstart,h₉₉,hk',hc]

/-- The initial central product uses the larger allowance 4g. -/
theorem central_pad (hq : R.choice i = none) (hk : 2 ≤ k) (hb : R.band i ≤ k)
    (hj : ((2^k:ℕ):ℝ)^(0.96:ℝ) ≤ (2:ℝ)^R.band i) :
    ((2^k:ℕ):ℝ)^(0.96:ℝ) ≤ R.pad i ∧ R.pad i ≤ (2^k)^2 := by
  rw [Selection.pad,hq,Cells.pad]
  change ((2^k:ℕ):ℝ)^(0.96:ℝ) ≤ ((4 * 2^R.band i:ℕ):ℝ) ∧ 4 * 2^R.band i ≤ (2^k)^2
  constructor
  · exact hj.trans (by exact_mod_cast (show 2^R.band i ≤ 4 * 2^R.band i from
      Nat.le_mul_of_pos_left _ (by decide)))
  rw [sq]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    (Nat.pow_le_pow_right (by decide) hb)

#print axioms lg_floor
#print axioms terminal_pad
#print axioms top_pad
#print axioms central_pad
end MaskInduction.Band
