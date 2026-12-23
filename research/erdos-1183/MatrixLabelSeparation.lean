import MatrixLabelMark

/-!
# Separation at an unmarked matrix index

Two observed x-vectors cannot support a short approximate relation on
an unmarked scale. The only analytic input is the explicit scale inequality
4 F (T+2) ≤ Q / √P. The conclusion holds for arbitrary signed offsets based
at the initial letter, and at every integer translate of the circle phase.
-/

set_option autoImplicit false

namespace MatrixLabel
noncomputable section

variable {σ : Type*} {T k : ℕ}

private theorem close_of_error (S : Scale) {a b e t : ℤ}
    (h : a ≡ b-e [ZMOD (S.Q : ℤ)])
    (he : |(e : ℝ)| ≤ (S.Q : ℝ) / Real.sqrt S.P / 2)
    (hb : |(b : ℝ) / S.Q - t| < 1 / (2 * Real.sqrt S.P)) : S.Near a := by
  have hq : 0 < (S.Q : ℝ) := by exact_mod_cast S.qpos
  have ht : |(b : ℝ) - S.Q * t| < (S.Q : ℝ) / Real.sqrt S.P / 2 := by
    have hi : (b : ℝ)/S.Q - t = (b - S.Q*(t : ℝ)) / S.Q := by
      rw [sub_div,mul_div_cancel_left₀ _ hq.ne']
    rw [hi,abs_div,abs_of_pos hq,div_lt_iff₀ hq,div_mul_eq_mul_div,one_mul,
      div_mul_eq_div_div_swap] at hb
    exact hb
  refine ⟨b - (S.Q : ℤ) * t - e, (S.tolerance_iff _).mpr ?_, h.trans ?_⟩
  · push_cast
    rw [sub_eq_add_neg (_ - _)]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    linarith
  · apply Int.ModEq.sub_right
    exact (Int.modEq_iff_add_fac.mpr ⟨t,(sub_add_cancel _ _).symm⟩).symm

/-- Circle separation in the coordinates of the pair test. -/
def Separated (S : Scale) (x y : σ → ℤ) : Prop :=
  ∀ a b : ℤ, |a| < (S.F : ℤ) → |b| < (S.F : ℤ) → a ≠ 0 ∨ b ≠ 0 →
    ∃ l, ∀ t : ℤ, 1 / (2*Real.sqrt S.P) ≤
      |((a*x l + b*y l : ℤ) : ℝ) / S.Q - t|

theorem Sample.separation (M : Sample σ) (S : Scale) (hv : M.Valid)
    (hT : 1 ≤ T)
    (hsmall : 4 * (S.F : ℝ) * ((T : ℝ)+2) ≤ (S.Q : ℝ) / Real.sqrt S.P)
    (hm : S.mark T k (M.x S 0) (M.h S) = none)
    (i j : ℤ) (hi : |i| ≤ (T : ℤ)) (hj : |j| ≤ (T : ℤ)) (hij : i ≠ j) :
    Separated S (M.x S i) (M.x S j) := by
  intro a b ha hb hn
  by_contra! hbad
  apply (S.unmarked_iff _ _ _ _).mp hm
  refine ⟨(a+b,i*a+j*b), ?_, ?_, ?_, ?_⟩
  · change |a+b| ≤ (S.width T : ℤ)
    apply (abs_add_le _ _).trans
    unfold Scale.width
    push_cast
    have hf : 0 < (S.F : ℤ) := by exact_mod_cast S.fpos
    nlinarith [show 1 ≤ (T : ℤ) by omega]
  · change |i*a+j*b| ≤ (S.width T : ℤ)
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul hi ha.le (abs_nonneg _) (Nat.cast_nonneg _)
    have h₂ := mul_le_mul hj hb.le (abs_nonneg _) (Nat.cast_nonneg _)
    unfold Scale.width
    push_cast
    nlinarith [show 0 ≤ (T : ℤ) * S.F by positivity]
  · change a+b ≠ 0 ∨ i*a+j*b ≠ 0
    by_contra! hc
    have hb' : (i-j)*b = 0 := by linear_combination i*hc.1 - hc.2
    have hb0 := (mul_eq_zero.mp hb').resolve_left (sub_ne_zero.mpr hij)
    exact hn.elim (fun h => h (by omega)) (fun h => h hb0)
  · intro l
    obtain ⟨t,ht⟩ := hbad l
    let e (q : ℤ) := M.grid.error (M.xi l) q
    have hx (q : ℤ) : M.x S 0 l + q*M.h S l + e q ≡ M.x S q l [ZMOD (S.Q : ℤ)] := by
      rw [M.x_eq S q l]
      exact (Int.mod_modEq _ _).symm
    have hrel : (a+b)*M.x S 0 l + (i*a+j*b)*M.h S l ≡
        a*M.x S i l + b*M.x S j l - (a*e i+b*e j) [ZMOD (S.Q : ℤ)] := by
      rw [show (a+b)*M.x S 0 l + (i*a+j*b)*M.h S l =
        a*(M.x S 0 l + i*M.h S l + e i) + b*(M.x S 0 l + j*M.h S l + e j) -
        (a*e i+b*e j) by ring]
      exact (((hx i).mul_left a).add ((hx j).mul_left b)).sub_right _
    apply close_of_error S hrel _ ht
    have hei : |e i| ≤ ((T+2 : ℕ) : ℤ) := M.grid.error_bound _ _ (hv.xi_bound l) hi
    have hej : |e j| ≤ ((T+2 : ℕ) : ℤ) := M.grid.error_bound _ _ (hv.xi_bound l) hj
    have herr : |a*e i+b*e j| ≤ (S.F : ℤ)*((T+2 : ℕ) : ℤ) + S.F*((T+2 : ℕ) : ℤ) := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul ha.le hei (abs_nonneg _) (Nat.cast_nonneg _))
        (mul_le_mul hb.le hej (abs_nonneg _) (Nat.cast_nonneg _))
    have hr : |((a*e i + b*e j : ℤ) : ℝ)| ≤
        (S.F : ℝ)*((T:ℝ)+2) + S.F*((T:ℝ)+2) := by exact_mod_cast herr
    linarith

#print axioms Sample.separation

end
end MatrixLabel
