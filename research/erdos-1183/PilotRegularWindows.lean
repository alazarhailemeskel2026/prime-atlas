import MaskInductionWeights
import MaskInductionNumbers
import PilotRegularPacking

/-!
# Applying weighted packing to windows in the mask induction

LengthBounds is the pair of unweighted integer estimates in §6.
The individual displacements can vary by piece and the common
translation can be any integer. A projection e is chosen separately
for each original mask shift, exactly as in MaskInduction.Packed.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

open PilotTransfer MaskInduction

/-- The combinatorial input, with natural-number cardinalities. -/
structure LengthBounds (S : Finset ℕ) (J : ℕ → Window) (I : Window) (b : ℕ) : Prop where
  positive : ∀ i ∈ S, 0 < (J i).n
  inside : ∀ i ∈ S, (J i).points ⊆ I.points
  total : (∑ i ∈ S, (J i).n) ≤ 4*(b+1)*I.n
  box : ∀ D ⊆ S, ∀ a c : ℤ, (∀ i ∈ D, (J i).points ⊆ Icc a c) →
    (∑ i ∈ D, (J i).n) ≤ 196*2^(3*b)*(Icc a c).card

variable {S : Finset ℕ} {J : ℕ → Window} {I : Window} {b r : ℕ}
  {F G : Profile → ℝ} {P : Profile} {C : ℝ} {U : ℕ → Finset ℤ}

theorem window_interval (I : Window) : I.points = Icc I.l (I.l + I.n - 1) := by
  ext z
  rw [Window.mem_points, mem_Icc]
  omega

theorem LengthBounds.carleson (h : LengthBounds S J I b) (x : ℤ) :
    Carleson S (fun i => ((J i).move x).points) (196 * (2:ℝ) ^ (3*b)) := by
  constructor
  · intro i _ u hu v hv z hz
    rw [Window.mem_points] at hu hv ⊢
    rw [mem_Icc] at hz
    omega
  intro D hd a c hD
  have hs : ∀ i ∈ D, (J i).points ⊆ Icc (a-x) (c-x) := by
    intro i hi z hz
    have hm : z+x ∈ ((J i).move x).points := Window.mem_move.mpr (by simpa using hz)
    have hx := mem_Icc.mp (hD i hi hm)
    rw [mem_Icc]
    omega
  have he : (Icc (a-x) (c-x)).card = (Icc a c).card := by
    rw [Int.card_Icc, Int.card_Icc]
    omega
  have hh := h.box D hd _ _ hs
  rw [he] at hh
  simp only [Window.card_points, Window.move]
  exact_mod_cast hh

private theorem shifted_in_triple (I : Window) (e : ℤ) (h : |e| ≤ I.n) :
    (I.move e).points ⊆ triple I.l (I.l + I.n - 1) := by
  intro z hz
  rw [triple, ← window_interval, Window.card_points, mem_Icc]
  rw [Window.mem_move, Window.mem_points] at hz
  rw [abs_le] at h
  omega

private theorem loss_power (hr : 0 < r) (b : ℕ) :
    ((2:ℝ) ^ ((3 / (r:ℝ)) * b)) ^ r = (2:ℝ) ^ (3*b) := by
  rw [← Real.rpow_mul_natCast (by norm_num), mul_right_comm,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hr.ne')]
  rw [show (3:ℝ)*b = ((3*b:ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast]

/-- The packing bound at all common translates and for any individual
displacements no larger in magnitude than the piece lengths. -/
theorem LengthBounds.shifted (h : LengthBounds S J I b)
    (hI : 0 < I.n) (hr : 0 < r) (hg : RegularAt F G r P)
    (x : ℤ) (η : ℕ → ℤ) (hη : ∀ i ∈ S, |η i| ≤ (J i).n) :
    (∑ i ∈ S, (((J i).move x).move (η i)).weight (orbit G P)) ≤
      21172*((b:ℝ)+1)*(2:ℝ)^((3/(r:ℝ))*b) * (I.move x).weight (orbit G P) := by
  let A := fun i => ((J i).move x).points
  let B := fun i => (((J i).move x).move (η i)).points
  let W := I.move x
  have hp : 0 < W.n := hI
  have hi : ∀ i ∈ S, A i ⊆ Icc W.l (W.l + W.n - 1) := by
    rw [← window_interval]
    exact fun i hi => Window.move_subset (h.inside i hi) x
  have hk : InTriples S A B := by
    intro i hi
    let Q := (J i).move x
    have hp' : 0 < Q.n := h.positive i hi
    exact ⟨Q.l, Q.l + Q.n - 1, by omega, window_interval Q,
      shifted_in_triple Q _ (hη i hi)⟩
  have hc := h.carleson x
  rw [← loss_power hr b] at hc
  have ht : (∑ i ∈ S, ((B i).card : ℝ)) ≤
      4*((b:ℝ)+1)*(Icc W.l (W.l + W.n - 1)).card := by
    rw [← window_interval]
    simp only [B, W, Window.card_points, Window.move]
    exact_mod_cast h.total
  have ht' := pack hg hr (by omega : W.l ≤ W.l + W.n - 1) hi hk (Nat.cast_nonneg b)
    (Real.rpow_pos_of_pos (by norm_num) _) hc ht
  rw [← window_interval] at ht'
  exact ht'

/-- Projection form needed in the mask induction. -/
theorem packed_of_lengths {θ : Params} (hI : 0 < I.n) (hg : RegularAt F G (r₀ θ) P)
    (hC : 21172 ≤ C) (h : ∀ e : ℕ → ℤ, (∀ i ∈ S, e i ∈ U i) →
      LengthBounds S (fun i => (J i).move (e i)) I b) :
    Packed S J U I (orbit G P) (C*((b:ℝ)+1)*(2:ℝ)^(packRate θ * b)) := by
  intro x e he
  have hr := Nat.cast_pos.mp (r₀_pos θ)
  have hw := (h e he).shifted hI hr hg x (fun _ => 0) (fun _ _ => by simp)
  simp only [Window.move_zero] at hw
  exact hw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (by positivity))
      (Real.rpow_nonneg (by norm_num) _))
    (Window.weight_nonneg hg.one_le _))

#print axioms LengthBounds.carleson
#print axioms LengthBounds.shifted
#print axioms packed_of_lengths
end PilotRegular
