import MatrixFreqMode
import MatrixFreqScale
import MatrixFreqPeel

/-!
# Union over lists and moduli

A nonnegative normalized error controls every residue and every translate
without enumerating them. Below half the window scale its summation index
selects the modulus. Above half the window scale it has a single value
common to all moduli.
-/

set_option autoImplicit false

universe u v w
namespace MatrixFreq
noncomputable section
open Finset

def slot (m l D : ℕ) := if m ≤ 2*(m-l) then D-1 else 0

theorem slot_lt (m l : ℕ) {D U : ℕ} (hd : 0 < D) (hu : D ≤ U) :
    slot m l D < maxD m l U := by
  unfold slot maxD
  split <;> omega

namespace Catalog

variable {κ : Type v} (C : Catalog.{u,v,w} κ) [Fintype κ] {ι : Type*}
  {S T : Finset ℕ} {l m U N D d : ℕ}

def raw (c : C.Pick T) (l : ℕ) (idx : ℕ → ι) (z : Space ι κ N) (m E : ℕ) :=
  ∑ a : C.Mode c, ‖C.coeff c l a‖ * envelope m E (C.pulse c a idx z)

theorem raw_nonneg (c : C.Pick T) (l : ℕ) (idx : ℕ → ι) (z : Space ι κ N) (m E : ℕ) :
    0 ≤ C.raw c l idx z m E :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (envelope_nonneg _ _ _)

def deviation (S : Finset ℕ) (m U : ℕ) (idx : ℕ → ι) (z : Space ι κ N) (l : ℕ) :=
  ∑ e ∈ range (maxD m l U), ∑ c : C.Pick (suffix S l),
    C.raw c l idx z m (e+1) / C.budget (suffix S l) c

theorem deviation_nonneg (h : C.Valid S m U) (_hl : l ∈ S)
    (idx : ℕ → ι) (z : Space ι κ N) : 0 ≤ C.deviation S m U idx z l :=
  sum_nonneg fun _ _ => sum_nonneg fun c _ => div_nonneg (C.raw_nonneg _ _ _ _ _ _)
    (C.budget_pos h (suffix_subset S l) c).le

theorem raw_le (h : C.Valid S m U) (c : C.Pick (suffix S l))
    (idx : ℕ → ι) (z : Space ι κ N) (hD : 0 < D) (hu : D ≤ U) :
    C.raw c l idx z m (slot m l D + 1) ≤
      C.budget (suffix S l) c * C.deviation S m U idx z l := by
  let g (e : ℕ) (a : C.Pick (suffix S l)) :=
    C.raw a l idx z m (e+1) / C.budget (suffix S l) a
  have hp (e : ℕ) (a : C.Pick (suffix S l)) : 0 ≤ g e a :=
    div_nonneg (C.raw_nonneg _ _ _ _ _ _) (C.budget_pos h (suffix_subset S l) a).le
  rw [← div_le_iff₀' (C.budget_pos h (suffix_subset S l) c)]
  calc
    _ ≤ ∑ a, g (slot m l D) a :=
      single_le_sum (f:=g _) (fun a _ => hp _ a) (mem_univ c)
    _ ≤ _ := single_le_sum (f:=fun e => ∑ a, g e a)
      (fun e _ => sum_nonneg fun a _ => hp e a) (mem_range.mpr (slot_lt m l hD hu))

theorem character_slot (h : C.Valid S m U) (hl : l ∈ S)
    (c : C.Pick (suffix S l)) (a : C.Mode c) (idx : ℕ → ι) (z : Space ι κ N)
    (b : ℕ) (t : ℝ) (hD : 0 < D) (hu : D ≤ U) (hd : D ≤ d) (hm : (2:ℕ)^m ≤ 2*d) :
    ‖∑ i ∈ residue d D b, chi ((t+i)*C.pulse c a idx z)‖ ≤
      ((residue d D b).card:ℝ) * envelope m (slot m l D + 1) (C.pulse c a idx z) := by
  unfold slot
  split
  · rw [Nat.sub_add_cancel hD]
    exact character b hD hd hm _ t
  · rename_i hh
    have hb := (h.high l hl).resolve_left hh
    apply character_small b hD hd hm
    exact (mul_le_mul (show (D:ℝ) ≤ U by exact_mod_cast hu)
      (C.pulse_bound h (suffix_subset S l) c a idx z) (abs_nonneg _)
      (Nat.cast_nonneg _)).trans hb

theorem wave_le (h : C.Valid S m U) (hl : l ∈ S) (c : C.Pick (suffix S l))
    (idx : ℕ → ι) (z : Space ι κ N) (D d b : ℕ) (t : ℝ)
    (hD : 0 < D) (hu : D ≤ U) (hd : D ≤ d) (hm : (2:ℕ)^m ≤ 2*d) :
    ‖∑ i ∈ residue d D b, C.wave c l idx z (t+i)‖ ≤
      ((residue d D b).card:ℝ) * C.budget (suffix S l) c * C.deviation S m U idx z l := by
  simp_rw [C.wave_expand]
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply (norm_sum_le _ _).trans
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (C.raw_le h c idx z hD hu) (Nat.cast_nonneg _))
  rw [raw,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [norm_mul,mul_left_comm ((residue d D b).card:ℝ)]
  exact mul_le_mul_of_nonneg_left (C.character_slot h hl c a idx z b t hD hu hd hm)
    (norm_nonneg _)

theorem good_of_deviation (h : C.Valid S m U) (idx : ℕ → ι) (z : Space ι κ N)
    (hz : (∑ l ∈ S, C.deviation S m U idx z l) ≤ 1) :
    C.Good S m U idx z :=
  C.good_of_errors h idx z _ hz (fun _ hl c => C.wave_le h hl c idx z)

theorem count_choices (h : C.Valid S m U) (hl : l ∈ S) :
    (Fintype.card (C.Pick (suffix S l)):ℝ) ≤ (2:ℝ)^(((m-l:ℕ):ℝ)/10) := by
  unfold Pick
  rw [Fintype.card_pi,Nat.cast_prod]
  exact (prod_attach (suffix S l) (fun j => (Fintype.card (C.Choice j) : ℝ))).le.trans
    (h.count l hl)

variable [DecidableEq ι] [DecidableEq κ] [Fintype ι]

theorem raw_total (h : C.Valid S m U) (hl : l ∈ S) (c : C.Pick (suffix S l))
    (idx : ℕ → ι) (hi : Set.InjOn idx ↑S) (hN : (2:ℕ)^m ≤ N) (hD : 0 < D) :
    (∑ z : Space ι κ N, C.raw c l idx z m D) ≤
      C.mass (suffix S l) c * (bound m D (C.width l) * Fintype.card (Space ι κ N)) := by
  have hb := bound_nonneg m D (C.width_pos h hl).le
  unfold raw
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right (C.coeff_mass c l) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : C.coeff c l a = 0
  · simp only [ha,norm_zero,zero_mul,le_refl]
  · exact mul_le_mul_of_nonneg_left (C.mode_bound h hl c a ha idx hi hD hN) (norm_nonneg _)

private theorem priced_total (h : C.Valid S m U) (hl : l ∈ S)
    (c : C.Pick (suffix S l)) (idx : ℕ → ι) (hi : Set.InjOn idx ↑S)
    (hN : (2:ℕ)^m ≤ N) {e : ℕ} (he : e ∈ range (maxD m l U)) :
    (∑ z : Space ι κ N, C.raw c l idx z m (e+1) / C.budget (suffix S l) c) ≤
      ((2:ℝ)^(((m-l:ℕ):ℝ)/20) * bound m (maxD m l U) (C.width l) /
        (2:ℝ)^(-((m-l:ℕ):ℝ)/3)) * Fintype.card (Space ι κ N) := by
  let K := (Fintype.card (Space ι κ N):ℝ)
  have hk : 0 ≤ K := Nat.cast_nonneg _
  have hp := (C.width_pos h hl).le
  have hb := bound_nonneg m (maxD m l U) hp
  have hr := C.raw_total h hl c idx hi hN (Nat.succ_pos e)
  have hmon := bound_mono m (show e+1 ≤ maxD m l U from mem_range.mp he) (C.width l)
  let v := ((m-l:ℕ):ℝ)
  calc
    _ = (∑ z : Space ι κ N, C.raw c l idx z m (e+1)) / C.budget (suffix S l) c := by
      simp only [div_eq_mul_inv,sum_mul]
    _ ≤ ((2:ℝ)^(v/20) * (bound m (maxD m l U) (C.width l) * K)) / (2:ℝ)^(-v/3) :=
      div_le_div₀ (by positivity) (hr.trans (mul_le_mul (h.masses l hl c)
        (mul_le_mul_of_nonneg_right hmon hk) (mul_nonneg (bound_nonneg _ _ hp) hk)
        (by positivity))) (by positivity) (h.prices l hl c)
    _ = _ := by unfold v K; ring

theorem deviation_total (h : C.Valid S m U) (hl : l ∈ S)
    (idx : ℕ → ι) (hi : Set.InjOn idx ↑S) (hN : (2:ℕ)^m ≤ N) :
    (∑ z : Space ι κ N, C.deviation S m U idx z l) ≤
      layer m l * Fintype.card (Space ι κ N) := by
  let K := (Fintype.card (Space ι κ N):ℝ)
  have hk : 0 ≤ K := Nat.cast_nonneg _
  let v := ((m-l:ℕ):ℝ)
  let b := (2:ℝ)^(v/20) * bound m (maxD m l U) (C.width l) / (2:ℝ)^(-v/3)
  have hb : 0 ≤ b := by
    have := bound_nonneg m (maxD m l U) (C.width_pos h hl).le
    unfold b
    positivity
  unfold deviation
  rw [sum_comm]
  calc
    _ ≤ ∑ _e ∈ range (maxD m l U), (2:ℝ)^(v/10) * (b*K) := by
      refine sum_le_sum fun e he => ?_
      rw [sum_comm]
      calc
        _ ≤ ∑ _c : C.Pick (suffix S l), b*K :=
          sum_le_sum fun c _ => C.priced_total h hl c idx hi hN he
        _ ≤ _ := by
          rw [sum_const,card_univ,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (C.count_choices h hl) (mul_nonneg hb hk)
    _ = charge m l U (C.width l) * K := by
      rw [sum_const,card_range,nsmul_eq_mul]
      unfold b v charge
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (charge_le_layer (h.below l hl) h.cap (h.qbound l hl)) hk

#print axioms good_of_deviation
#print axioms deviation_total
end Catalog
end
end MatrixFreq