import SumsetModerateMean
import MaskInductionWindows

/-!
# The simultaneous test for a moderate moving hull

The concentration event is at scale d centered at the left endpoint
of I. The width cap concerns one original shift on the interval
expanded by d^42 on both sides. Under these two hypotheses any
admissible hull on a nearby test window, with an added support
of size at most d^ν in [0,d^41], satisfies the window count.
The windows may depend on the observed signs.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
noncomputable section
namespace SumsetModerate

variable {T : Finset ℤ} {P : Profile} {a : ℤ} {d : ℕ} {b : Bool}
  {I J : Window} {w : Signs} {H C : Candidate}

structure SupportCap (H : Candidate) (d : ℕ) : Prop where
  size : (H.size : ℝ) ≤ (d : ℝ)^(1/10^10 : ℝ)
  span : ∀ e ∈ supp H, e ≤ ((d^41 : ℕ) : ℤ)

structure Simultaneous (P : Profile) (T : Finset ℤ) (b : Bool) (w : Signs)
    (I : Window) (a : ℤ) (d : ℕ) : Prop where
  scale : 2 ≤ d
  length : I.n ≤ d^41
  ref : a ∈ T
  narrow : (maskWidth {a} (I.l - ((d^42 : ℕ) : ℤ)) (I.n+2*d^42) b w : ℝ) ≤
    (d : ℝ)^(0.001 : ℝ)
  good : ∀ h : 1 ≤ (d : ℝ), ¬ exceptional P T I.l b h w

theorem Near.distance (h : Near J I d) (hd : 2 ≤ d) (hi : I.n ≤ d^41)
    (x : ℤ) (hx : x ∈ J.points) : |x-I.l| ≤ ((d^50 : ℕ) : ℤ) := by
  have hpos : 0 < d := by omega
  have h₁ : d^41 ≤ d^42 := Nat.pow_le_pow_right hpos (by decide)
  have h₂ : 2*d^42 ≤ d^50 := by
    have he : 2*d^42 ≤ d^43 :=
      (Nat.mul_le_mul_right (d^42) hd).trans_eq (pow_succ' d 42).symm
    exact he.trans (Nat.pow_le_pow_right hpos (by decide))
  obtain ⟨hl, hu⟩ := h x hx
  rw [abs_le]
  omega

theorem SupportCap.valid (hc : SupportCap H d) (hd : 2 ≤ d) (hi : I.n ≤ d^41)
    (hn : Near J I d) (hl : (d : ℝ)^(0.09 : ℝ) ≤ J.n) (hu : J.n ≤ d^2) :
    ShiftTest.Valid (d : ℝ) I.l ⟨supp H, J.l, J.n⟩ := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hp : 0 < d := by omega
  have hJ : 0 < J.n := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hl)
  have hx : J.l ∈ J.points := Window.mem_points.mpr ⟨le_rfl, by omega⟩
  refine ⟨⟨0,supp_zero H⟩, ?_, ?_, hl, ?_, ⟨J.l,hx,?_⟩⟩
  · intro x hx
    have h₁ := (hc.span x hx).trans (Int.ofNat_le.mpr (Nat.pow_le_pow_right hp
      (show 41 ≤ 50 by decide)))
    exact ⟨supp_nonneg hx, by exact_mod_cast h₁⟩
  · refine ((Nat.cast_le.mpr (supp_size H)).trans hc.size).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hd' (by norm_num)
  · exact_mod_cast (hu.trans (Nat.pow_le_pow_right hp (show 2 ≤ 50 by decide)))
  · exact_mod_cast hn.distance hd hi J.l hx

theorem Simultaneous.control (h : Simultaneous P T b w I a d)
    (hs : SupportCap H d) (hn : Near J I d)
    (hl : (d : ℝ)^(0.09 : ℝ) ≤ J.n) (hu : J.n ≤ d^2)
    (hc : C.Admissible J.l J.n (masked (maskSum T (supp H)) b w)) :
    (C.size : ℝ) ≤ J.mean P (maskSum T (supp H)) b + J.n * (d : ℝ)^(-0.01 : ℝ) := by
  have hd := h.scale
  have h₁ : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hv := hs.valid hd h.length hn hl hu
  have hadm : C.Admissible (I.l - ((d^42 : ℕ) : ℤ)) (I.n+2*d^42) (masked {a} b w) := by
    intro K hk
    obtain ⟨hlo, hhi, hm⟩ := hc K hk
    obtain ⟨h₁,h₂⟩ := hn (C.rank K) (Window.mem_points.mpr ⟨hlo,hhi⟩)
    refine ⟨h₁, by omega, ?_⟩
    intro x hx
    rw [mem_singleton.mp hx]
    exact hm a (left_subset_sum T (supp_zero H) h.ref)
  exact hv.candidate_bound (h.good h₁) hc ((Nat.cast_le.mpr hadm.le_maskWidth).trans h.narrow)

/-- Persistent factors preserve the discounted error exponent .008. -/
theorem error_price {N : ℕ} {f : ℝ} (hd : 1 ≤ d) (hs : SupportCap H d)
    (hn : N ≤ H.size) (hf : (d : ℝ)^(-0.001 : ℝ) ≤ f) :
    (N : ℝ)*(d : ℝ)^(-0.01 : ℝ) ≤ f*(d : ℝ)^(-0.008 : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp := zero_lt_one.trans_le hd'
  have hn' : (N : ℝ) ≤ (d : ℝ)^(0.001 : ℝ) :=
    ((Nat.cast_le.mpr hn).trans hs.size).trans
      (Real.rpow_le_rpow_of_exponent_le hd' (by norm_num))
  refine (mul_le_mul_of_nonneg_right hn' (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hf (by positivity))
  rw [← Real.rpow_add hp, ← Real.rpow_add hp]
  norm_num

#print axioms SupportCap.valid
#print axioms Simultaneous.control
#print axioms error_price
end SumsetModerate
