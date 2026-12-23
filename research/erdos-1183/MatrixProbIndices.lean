import MatrixProbFourth
import MatrixLabelScales

/-!
# The concrete fourth-power band in a finite coordinate supply

A coordinate indexed by i : Fin L uses the schedule at the integer
fourth root of i. The selected band uses a strict lower endpoint and
a closed upper endpoint. Thus agreement on the closed band implies
agreement on these coordinates as well. No index wraps around when
m < L. We check the weight and the lower end of the range where the
displacement bins have small atoms.
-/

set_option autoImplicit false
open Finset MatrixLabel
open scoped Classical
noncomputable section
namespace MatrixProb

variable {s m L j : ℕ} {c ρ u : ℝ}

def roots (ρ : ℝ) (m : ℕ) := Ioc (fourthCap (ρ*m/4)) (fourthCap (ρ*m/2))
def band (hL : 0 < L) (ρ : ℝ) (m : ℕ) : Finset (Fin L) :=
  (roots ρ m).image (fun j => index hL (j^4))

def scheduled (G : Schedule s c) (i : Fin L) : Scale := G.scale (fourthCap i.val)

theorem scheduled_regular (G : Schedule s c) (i : Fin L) : (scheduled G i).Regular :=
  G.regular _

theorem scheduled_at (G : Schedule s c) (hL : 0 < L) (hj : j^4 < L) :
    scheduled G (index hL (j^4)) = G.scale j := by
  rw [scheduled,index_val hL hj,fourthCap_pow]

theorem cap_mono {v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) : fourthCap u ≤ fourthCap v :=
  (le_fourthCap (hu.trans h)).mpr (((le_fourthCap hu).mp le_rfl).trans h)

theorem cap_upper (hu : 0 ≤ u) : u < ((fourthCap u : ℝ)+1)^4 := by
  have h := mt (le_fourthCap (j := fourthCap u+1) hu).mpr (Nat.not_succ_le_self _)
  rw [Nat.cast_add,Nat.cast_one] at h
  exact lt_of_not_ge h

theorem roots_mem (hρ : 0 ≤ ρ) :
    j ∈ roots ρ m ↔ ρ*m/4 < (j:ℝ)^4 ∧ (j:ℝ)^4 ≤ ρ*m/2 := by
  rw [roots,mem_Ioc,← not_le,le_fourthCap (by positivity),
    le_fourthCap (by positivity),not_le]

theorem roots_bound (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hj : j ∈ roots ρ m) :
    j^4 ≤ m := by
  have ht : ρ*m ≤ m := mul_le_of_le_one_left (Nat.cast_nonneg _) hρ'
  exact_mod_cast (show (j:ℝ)^4 ≤ m by linarith [((roots_mem hρ).mp hj).2,Nat.cast_nonneg (α:=ℝ) m])

theorem band_card (hL : 0 < L) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    (band hL ρ m).card ≤ fourthCap m := by
  have ht : ρ*m ≤ m := mul_le_of_le_one_left (Nat.cast_nonneg _) hρ'
  have h : ρ*m/2 ≤ m := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  unfold band
  apply card_image_le.trans
  rw [roots,Nat.card_Ioc]
  exact (Nat.sub_le _ _).trans (cap_mono (by positivity) h)

theorem band_mem {i : Fin L} (hL : 0 < L) :
    i ∈ band hL ρ m ↔ ∃ j ∈ roots ρ m, index hL (j^4) = i := mem_image

theorem band_inj (hL : 0 < L) (hm : m < L) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    Set.InjOn (fun j => index hL (j^4)) ↑(roots ρ m) := by
  intro x hx y hy he
  have h : (index hL (x^4)).val = (index hL (y^4)).val := congrArg Fin.val he
  rw [index_val hL ((roots_bound hρ hρ' hx).trans_lt hm),
    index_val hL ((roots_bound hρ hρ' hy).trans_lt hm)] at h
  rcases lt_trichotomy x y with e | e | e
  · exact False.elim ((Nat.pow_lt_pow_left e (by decide : 4 ≠ 0)).ne h)
  · exact e
  exact False.elim ((Nat.pow_lt_pow_left e (by decide : 4 ≠ 0)).ne h.symm)

theorem scheduled_weight (G : Schedule s c) (hL : 0 < L) (hm : m < L)
    (hs : 0 < s) (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hfirst : G.first ≤ fourthCap (ρ*m/4)) (hbig : 64 ≤ fourthCap (ρ*m/4)) :
    (2:ℝ)^(c*ρ*m/5) ≤ (∏ i ∈ band hL ρ m, ((scheduled G i).Q:ℝ))^s := by
  have h0 : 0 ≤ ρ*m := by positivity
  have h1 := cap_mono (show 0 ≤ ρ*m/4 by positivity) (show ρ*m/4 ≤ ρ*m/2 by linarith)
  rw [band,prod_image (band_inj hL hm hρ hρ')]
  apply band_weight (fun j => ((scheduled G (index hL (j^4))).Q:ℝ)) hs hc h1 (hbig.trans h1)
  · linarith only [(le_fourthCap (show 0 ≤ ρ*m/4 by positivity)).mp le_rfl]
  · linarith only [cap_upper (show 0 ≤ ρ*m/2 by positivity)]
  intro j hj
  rw [scheduled_at G hL ((roots_bound hρ hρ' hj).trans_lt hm)]
  exact (G.interval j (hfirst.trans (mem_Ioc.mp hj).1.le)).1

theorem scheduled_range (G : Schedule s c) (hL : 0 < L) (hm : m < L)
    (hm' : 8 ≤ m) (hs : 0 < s) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hfirst : G.first ≤ fourthCap (ρ*m/4)) (hsize : 8*c ≤ (s:ℝ)*fourthCap (ρ*m/4)) :
    ∀ i ∈ band hL ρ m, (scheduled G i).P * 2^i.val ≤ 2^(m-1) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := (band_mem hL).mp hi
  have hlen := (roots_bound hρ hρ' hj).trans_lt hm
  rw [scheduled_at G hL hlen,index_val hL hlen]
  have hj' := (mem_Ioc.mp hj).1.le
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have ht := hsize.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj') hs'.le)
  have hq : 4*c*(j:ℝ)^3/s ≤ (j:ℝ)^4/2 := by
    rw [div_le_iff₀ hs']
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ (j:ℝ)^3 by positivity)]
  have htop : 1+4*c*(j:ℝ)^3/s+(j:ℝ)^4 ≤ ((m-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
    have hρm : ρ*m ≤ m := mul_le_of_le_one_left (Nat.cast_nonneg _) hρ'
    have hml : (8:ℝ) ≤ m := by exact_mod_cast hm'
    linarith only [hρm,hml,hq,((roots_mem hρ).mp hj).2]
  have hP : (G.scale j).P ≤ (G.scale j).Q :=
    (Nat.le_mul_of_pos_right _ (G.scale j).fpos).trans (G.scale j).product
  have hP' := (Nat.cast_le (α:=ℝ)).mpr hP
  have hQ := (G.interval j (hfirst.trans hj')).2
  have hmain : ((G.scale j).P:ℝ) * 2^(j^4) ≤ (2:ℝ)^(m-1) := by
    refine (mul_le_mul_of_nonneg_right (hP'.trans hQ) (by positivity :
      (0:ℝ) ≤ 2^(j^4))).trans ?_
    rw [← Real.rpow_natCast (2:ℝ) (j^4),← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      ← Real.rpow_natCast (2:ℝ) (m-1),Nat.cast_pow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) htop
  exact_mod_cast hmain

#print axioms scheduled_weight
#print axioms scheduled_range
end MatrixProb
