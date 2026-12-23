import ForcedWordArrays
import WindowMomentPilot

/-!
# The complementary part of a short window

For main lengths each nonregular ordinary word can use the stage
control of its signs or of a long internal segment. The three sentinel
tests then bound its doubled product by one. For smaller lengths the
required input is the count of nonregular starts alone. These are the
two cases of the complementary-average hypothesis in Plan.window_rate.
-/

set_option autoImplicit false
open Finset PilotTransfer WindowMoment
open scoped Classical
noncomputable section

namespace ForcedWord

variable {N x d k m : ℕ} {X : Pilot} {b : Bool} {R : Fin d → Prop}
  {θ : Params} {Ω Y L : Type} {c : Config} {p A : ℝ}
  {μ : Law Ω} {ν : Law Y} {s : Ω → Sign} {ξ : Y → Effect} {slow : ℕ → L}

private theorem complement {M : ℝ} {w : X.Ω} {x : ℤ} (hd : 0 < d)
    (hc : ((univ.filter fun i => ¬R i).card:ℝ) * M ≤ d)
    (h : ∀ i, ¬R i → (∏ j, site X b d k x i j w) ≤ M) :
    average (selected X b d k x (fun i => ¬R i)) w ≤ 1 := by
  unfold average
  rw [Fintype.card_fin,div_le_iff₀ (by positivity),one_mul]
  calc
    _ = ∑ i ∈ univ.filter (fun i => ¬R i), ∏ j, site X b d k x i j w := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : R i <;> simp [selected,ind,hi]
    _ ≤ ∑ _i ∈ univ.filter (fun i => ¬R i), M :=
      sum_le_sum (fun i hi => h i (mem_filter.mp hi).2)
    _ ≤ _ := by rwa [sum_const,nsmul_eq_mul]

theorem rest_sparse {w : X.Ω} (hX : TwoValuedOn θ N X) (hd : 0 < d)
    (hf : x + windowSpan d k ≤ N)
    (hc : ((univ.filter fun i => ¬R i).card:ℝ) * 2^k ≤ d) (hw : w ∈ X.support) (b : Bool) :
    average (selected X b d k x (fun i => ¬R i)) w ≤ 1 := by
  have hf' : (x:ℤ) + (windowSpan d k:ℤ) ≤ N := by exact_mod_cast hf
  apply complement hd hc
  intro i _
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    (prod_le_prod (s := univ)
      (fun j _ => (site_bounds (b := b) hX (Int.natCast_nonneg x) hf' i j hw).1)
      (fun j _ => (site_bounds (b := b) hX (Int.natCast_nonneg x) hf' i j hw).2))

variable {w : Ω × Y}

theorem Supports.rest_main (H : Supports c N slow p ν ξ) (hp : p^2 ≤ 1)
    (hq : Strong p θ.p A) (hA : 1 ≤ A) (hm : c.start ≤ m) (hd : AtScale m d)
    (hf : x + windowSpan d k ≤ N) (hk : c.Main m k)
    (ho : ∀ i < d, c.ordinary m (x+i) d k) (hw : w ∈ (pilot μ ν s ξ θ.p).support)
    (hctrl : ∀ i : Fin d, ¬R i → Controlled c slow (s w.1) m (x+i.val) d k) (b : Bool) :
    average (selected (pilot μ ν s ξ θ.p) b d k x (fun i => ¬R i)) w ≤ 1 := by
  have hc : ((univ.filter fun i => ¬R i).card:ℝ) * 1 ≤ d := by
    rw [mul_one]
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq
      ((card_univ.trans (Fintype.card_fin d))))
  have hy : w.2 ∈ ν.support := (mem_product.mp hw).2
  apply complement hd.step_pos hc
  intro i hi
  rw [word_eq,← Nat.cast_add]
  have hb := (H _ hy).main hp hm hd (window_inside hf i.isLt) hk
    ((hctrl i hi).eligible (ho i.val i.isLt))
  have he : (2:ℝ) ^ (-(A*k)) ≤ 1 / (2:ℝ)^k := by
    rw [← Real.rpow_natCast, one_div, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg k)]
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  exact ((hb.weaken (show p^2/2048 ≤ p^2/512 by linarith [sq_nonneg p])).ap_le hq b).trans he

theorem Supports.rest (H : Supports c N slow p ν ξ) (hp : p^2 ≤ 1)
    (hq : Strong p θ.p A) (hA : 1 ≤ A) (hm : c.start ≤ m) (hd : AtScale m d)
    (hf : x + windowSpan d k ≤ N) (hk : k < 2*c.t m)
    (ho : ∀ i < d, c.ordinary m (x+i) d k)
    (hshort : (k:ℝ) < c.lower*m → ((univ.filter fun i => ¬R i).card:ℝ) * 2^k ≤ d)
    (hw : w ∈ (pilot μ ν s ξ θ.p).support)
    (hctrl : c.Main m k → ∀ i : Fin d, ¬R i → Controlled c slow (s w.1) m (x+i.val) d k)
    (b : Bool) :
    average (selected (pilot μ ν s ξ θ.p) b d k x (fun i => ¬R i)) w ≤ 1 := by
  by_cases h : (k:ℝ) < c.lower*m
  · exact rest_sparse (pilot_values_on N μ ν s ξ θ) hd.step_pos hf (hshort h) hw b
  · have hk' : (k:ℝ) < 2*c.t m := by exact_mod_cast hk
    have hm' : c.Main m k := ⟨le_of_not_gt h,by linarith [c.t_le m]⟩
    exact H.rest_main hp hq hA hm hd hf hm' ho hw (hctrl hm') b

#print axioms rest_sparse
#print axioms Supports.rest_main
#print axioms Supports.rest

end ForcedWord
