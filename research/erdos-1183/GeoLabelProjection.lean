import GeoLabelProjectedLetter
import GeoLabelRecords

/-!
# Four projected prescriptions

At each of four ordered positions, complete the prescribed upper key
to the full key at cost O(m^0.8), then count the records in the fibers.
The result allows the four positions and the length to vary. It uses
the same three-position matrix bound as the full-letter estimate.
-/

set_option autoImplicit false

namespace GeoLabel

open MatrixLabel Finset Real

noncomputable section

variable {α β δ σ γ : Type*} {P : α → Prop} {m I F : ℕ} {A U : ℝ}

namespace Sites

theorem slot_mem (s : Sites) (i : Fin 4) : s.slot i ∈ ({s.a,s.b,s.c,s.d} : Finset ℕ) := by
  unfold slot
  split_ifs <;> simp

/-- The completion at each site can overcount incompatible choices. -/
theorem complete {v : α → ℕ → β} {w : α → δ} {b e : ℝ} (s : Sites)
    (hv : ∀ i, Bits P (fun a => v a (s.slot i)) b)
    (hw : ∀ Q : α → Prop, (∀ a, Q a → P a) → Agrees Q v s → Bits Q w e) :
    Bits P w (4*b + e) := by
  let V (a : α) (i : Fin 4) := v a (s.slot i)
  have h : Bits P V (4*b) := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      using Bits.product (v:=V) (u:=fun _ => b) hv
  apply h.branch
  intro t
  apply hw _ (fun _ ha => ha.1)
  intro a ha c hc j hj
  obtain ⟨i,rfl⟩ := in_slots hj
  exact congrFun (ha.2.trans hc.2.symm) i

end Sites

namespace Schedule

variable (S : Schedule) (x d L : α → ℕ) (C : Cubics I) (M : Table σ γ)
variable [Fintype σ] (cls : α → δ)

def projectionRate (s : ℕ) (A U : ℝ) :=
  4 * completionRate s U + 200*(A+5590) + 40000*176

theorem four_projected (hm : 16 ≤ m) (hs : Covers m)
    (hL : ∀ a, P a → L a ≤ m^2) (ho : S.OrdinaryFamily x d L m P)
    (hM : MatrixBudget P L (M.letters x d) cls m F)
    (ha : 0 ≤ A) (hF : (F:ℝ) ≤ A * (m:ℝ)^(0.25:ℝ))
    (hU : M.Sized U) (hI : (I:ℝ) ≤ 0.76 * logb 2 m)
    (hc : C.volume ≤ 770 * (2:ℝ)^I)
    (W : Finset (S.Projected M ((m:ℝ)^(0.8:ℝ)))) (hW : W.card ≤ 4)
    (ht : Sites.Through P L (S.upperKey x d M ((m:ℝ)^(0.8:ℝ))) W) :
    Bits P (S.record x d L C (M.letters x d) cls)
      (projectionRate (Fintype.card σ) A U * (m:ℝ)^(0.8:ℝ)) := by
  have hp : 1 ≤ m := by omega
  have hp' : 1 ≤ (m:ℝ) := by exact_mod_cast hp
  have hl := logb_nonneg (by norm_num : (1:ℝ)<2) hp'
  have hi : (I:ℝ) ≤ 1 * logb 2 m := by linarith only [hl, hI]
  let b := completionRate (Fintype.card σ) U * (m:ℝ)^(0.8:ℝ)
  let e := recordBits m (A+5571) (176*1)
  refine (Sites.fixed (R:=4*b + e) hm hL hW ht ?_).bound ?_
  · intro Q hQ s hlen hq hV
    apply Sites.complete (v:=S.key x d C (M.letters x d)) s
    · exact fun i => S.complete x d M C hp hs hU hI hc _ fun a ha c hc =>
        hV a ha c hc _ (s.slot_mem i)
    · intro R hR
      exact S.records_fixed x d L C (M.letters x d) cls hm hs ho hM hF hi R
        (fun a h => hQ a (hR a h)) s hlen (fun a h => hq a (hR a h))
  · have hr : 19 * logb 2 m + e ≤ recordBits m (A+5590) 176 := by
      unfold e recordBits
      linarith only [mul_le_mul_of_nonneg_right
        (one_le_rpow hp' (by norm_num : (0:ℝ) ≤ 0.25)) hl]
    have h := row_bits (A:=A+5590) (B:=176) hp (by positivity) (by norm_num)
    have hu := rpow_le_rpow_of_exponent_le hp' (by norm_num : (0.30:ℝ) ≤ 0.8)
    have h' := (hr.trans h).trans (mul_le_mul_of_nonneg_left hu (by positivity))
    unfold b projectionRate
    linarith only [h']

#print axioms Sites.complete
#print axioms four_projected

end Schedule

end
end GeoLabel
