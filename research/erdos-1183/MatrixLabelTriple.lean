import MatrixLabelLocal
import MatrixLabelRepeat

/-!
# Polynomial local covers through three positions or a repeated pair

The three-position estimate does not involve Q, P or F. The repeated pair
can occur outside a retained segment because the anchor can be chosen
independently of it. Both bounds count the canonical class with the word.
-/

set_option autoImplicit false

namespace MatrixLabel
noncomputable section

variable {σ ι γ : Type*} [Fintype σ] [Fintype ι]
  {U : Sample σ → Prop} {T r : ℕ}

namespace Sample
variable (S : Scale) (J : ι → ℤ) (first : ι) (mark : (σ → ℤ) → (σ → ℤ) → γ)

theorem three_record (hJ : ∀ i, |J i| ≤ (T : ℤ))
    (hv : ∀ M, U M → M.Valid) (X : σ → ℤ) (hx : ∀ M, U M → M.x S 0 = X)
    (i j k : ι) (hr : 0 < r) (ht : r ≤ T) (hj : J j = J i + r)
    (hik : J i ≠ J k) (hjk : J j ≠ J k)
    (d : σ → ℤ) (hd : ∀ M, U M → ∀ l, M.x S (J j) l - M.x S (J i) l = d l)
    (z₁ z₂ z₃ : σ → ℤ) (hz₁ : ∀ M, U M → M.z S (J i) = z₁)
    (hz₂ : ∀ M, U M → M.z S (J j) = z₂) (hz₃ : ∀ M, U M → M.z S (J k) = z₃) :
    Cost U (fun M => M.record S J first mark)
      (localPrice (Fintype.card σ) (Fintype.card ι) T (T ^ Fintype.card σ)
        (triplePrice (Fintype.card σ) (Fintype.card ι) T (T+2))) := by
  apply record_cost_of_rows S J first mark hJ hv X hx (slope_cost S J i j hr ht hj d hd)
  intro L H hE a
  have he (M : Sample σ) (hM : fixed S J U L H M) :=
    M.track_eq S J hM.1.2 (hx M hM.1.1) hM.2 a
  have hij : J i ≠ J j := by omega
  exact Track.triple_cost _ _ _ hJ hE (fun M _ => M.row_valid S a) i j k hij hik hjk
    (z₁ a) (z₂ a) (z₃ a)
    (fun M hM => (he M hM i).trans (congrFun (hz₁ M hM.1.1) a))
    (fun M hM => (he M hM j).trans (congrFun (hz₂ M hM.1.1) a))
    (fun M hM => (he M hM k).trans (congrFun (hz₃ M hM.1.1) a))

theorem repeat_record (hJ : ∀ i, |J i| ≤ (T : ℤ))
    (hv : ∀ M, U M → M.Valid) (X Z : σ → ℤ) (hx : ∀ M, U M → M.x S 0 = X)
    (hz : ∀ M, U M → M.z S 0 = Z)
    (i j : ι) (hr : 0 < r) (ht : r ≤ T) (hj : J j = J i + r)
    (hrep : ∀ M, U M → M.x S (J i) = M.x S (J j) ∧ M.z S (J i) = M.z S (J j)) :
    Cost U (fun M => M.record S J first mark)
      (localPrice (Fintype.card σ) (Fintype.card ι) T (T ^ Fintype.card σ)
        (repeatedRowPrice (Fintype.card σ) (Fintype.card ι) T (T+2))) := by
  have hd (M : Sample σ) (hM : U M) (l : σ) : M.x S (J j) l - M.x S (J i) l = 0 := by
    rw [(hrep M hM).1,sub_self]
  apply record_cost_of_rows S J first mark hJ hv X hx
    (slope_cost S J i j hr ht hj (fun _ => 0) hd)
  intro L H hE a
  by_cases h : ∃ M, fixed S J U L H M
  · obtain ⟨N,hN⟩ := h
    let δ (l : σ) := L.e l i - L.e l j
    have hδ (l : σ) : |δ l| ≤ 2 * (((T+2 : ℕ) : ℤ)) := by
      unfold δ
      exact (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add (hE i l) (hE j l))
    have hlift (l : σ) : ∃ w : ℤ, (r : ℤ)*H l = S.Q*w + δ l := by
      have hm := gap_x S J N hN.1.2 i j hj l
      rw [hd N hN.1.1,zero_add,hN.2] at hm
      obtain ⟨w,hw⟩ := Int.modEq_iff_add_fac.mp hm.symm
      exact ⟨w,hw.trans (add_comm _ _)⟩
    choose w hw using hlift
    apply Track.repeated_cost _ _ _ hJ hE (fun M _ => M.row_valid S a)
      (Z a) _ i j hr ht hj w δ hw hδ
    · intro M hM
      have he := M.track_eq S J hM.1.2 (hx M hM.1.1) hM.2 a
      rw [he i,he j,(hrep M hM.1.1).2]
    · intro M hM
      change bin S.F S.Q (dot (M.Y S 0 a) X) = Z a
      rw [← hx M hM.1.1]
      exact congrFun (hz M hM.1.1) a
  · exact Cost.empty h

end Sample
#print axioms Sample.three_record
#print axioms Sample.repeat_record

end
end MatrixLabel
