import MatrixLabelSample

/-!
# Single-scale matrix records

The anchor is at signed offset zero. A known difference at a pair constrains
the slope. Once the layout and slope have been chosen, covers for individual
rows multiply. The class is any fixed function of the initial x and h, with
no additional multiplicity.
-/

set_option autoImplicit false

namespace MatrixLabel
noncomputable section

variable {α β σ ι γ : Type*} {U : Sample σ → Prop} {T r n p : ℕ}

theorem Cost.empty {P : α → Prop} {f : α → β} (h : ¬ ∃ a, P a) : Cost P f n :=
  ⟨∅,by simp,fun a ha => (h ⟨a,ha⟩).elim⟩

/-- Price with slope cost n and per-row cost p. -/
def localPrice (s k T n p : ℕ) : ℕ := layoutPrice s k T * (n * p^s)

namespace Sample
variable (S : Scale) (J : ι → ℤ) (first : ι) (mark : (σ → ℤ) → (σ → ℤ) → γ)

/-- Condition on the two portions of the description already counted. -/
def fixed (U : Sample σ → Prop) (L : Layout ι σ) (H : σ → ℤ) (M : Sample σ) : Prop :=
  (U M ∧ M.layout S J = L) ∧ M.h S = H

theorem gap_x (M : Sample σ) {L : Layout ι σ} (hl : M.layout S J = L)
    (i j : ι) (hj : J j = J i + r) (l : σ) :
    (r : ℤ) * M.h S l ≡
      M.x S (J j) l - M.x S (J i) l + (L.e l i - L.e l j) [ZMOD (S.Q : ℤ)] := by
  have hx (t : ι) :
      M.x S 0 l + J t * M.h S l + L.e l t ≡ M.x S (J t) l [ZMOD (S.Q : ℤ)] := by
    rw [← hl,M.x_eq S (J t) l]
    exact (Int.mod_modEq _ _).symm
  have he : (r : ℤ) * M.h S l =
      (M.x S 0 l + J j * M.h S l + L.e l j) -
      (M.x S 0 l + J i * M.h S l + L.e l i) + (L.e l i - L.e l j) := by
    rw [hj]
    ring
  rw [he]
  exact ((hx j).sub (hx i)).add_right _

variable [Fintype σ]

theorem slope_cost (i j : ι) (hr : 0 < r) (ht : r ≤ T) (hj : J j = J i + r)
    (d : σ → ℤ) (hd : ∀ M, U M → ∀ l, M.x S (J j) l - M.x S (J i) l = d l)
    (L : Layout ι σ) :
    Cost (fun M => U M ∧ M.layout S J = L) (fun M => M.h S) (T ^ Fintype.card σ) := by
  apply Cost.power
  intro l
  have hc : Cost (fun M => U M ∧ M.layout S J = L) (fun _ => ()) 1 :=
    Cost.single fun _ _ _ _ => rfl
  rw [← Nat.mul_one T]
  apply hc.slope S.qpos hr ht (fun M _ => M.h_range S l)
  intro M hM N hN _
  have h₁ := gap_x S J M hM.2 i j hj l
  have h₂ := gap_x S J N hN.2 i j hj l
  rw [hd M hM.1] at h₁
  rw [hd N hN.1] at h₂
  exact h₁.trans h₂.symm

variable [Fintype ι]

theorem record_cost_of_rows (hJ : ∀ i, |J i| ≤ (T : ℤ))
    (hv : ∀ M, U M → M.Valid)
    (X : σ → ℤ) (hx : ∀ M, U M → M.x S 0 = X)
    (hslope : ∀ L, Cost (fun M => U M ∧ M.layout S J = L) (fun M => M.h S) n)
    (hrow : ∀ (L : Layout ι σ) H, (∀ i l, |L.e l i| ≤ ((T+2 : ℕ) : ℤ)) → ∀ a,
      Cost (fixed S J U L H) (fun M => (L.track S J X H a).word S (M.row S a)) p) :
    Cost U (fun M => M.record S J first mark)
      (localPrice (Fintype.card σ) (Fintype.card ι) T n p) := by
  apply (layout_cost S J hJ hv).branch
  intro L
  apply (hslope L).branch
  intro H
  by_cases h : ∃ M, fixed S J U L H M
  · obtain ⟨M,hM⟩ := h
    have hE := M.layout_error S J hJ (hv M hM.1.1) hM.1.2
    have hrows : Cost (fixed S J U L H) (fun N a => (L.track S J X H a).word S (N.row S a))
        (p ^ Fintype.card σ) := Cost.power (hrow L H hE)
    apply hrows.determines
    intro A ha B hb he
    have hvec (i : ι) : A.x S (J i) = B.x S (J i) :=
      (A.vector_eq S J ha.1.2 (hx A ha.1.1) ha.2 i).trans
        (B.vector_eq S J hb.1.2 (hx B hb.1.1) hb.2 i).symm
    have hz (i : ι) : A.z S (J i) = B.z S (J i) := by
      funext a
      exact (A.track_eq S J ha.1.2 (hx A ha.1.1) ha.2 a i).symm.trans
        ((congrFun (congrFun he a) i).trans (B.track_eq S J hb.1.2 (hx B hb.1.1) hb.2 a i))
    have hp (i : ι) : A.grid.parity (J i) = B.grid.parity (J i) :=
      congrArg (fun C : Layout ι σ => C.parity i) (ha.1.2.trans hb.1.2.symm)
    apply Prod.ext
    · exact funext fun i => Prod.ext (hvec i) (Prod.ext (hz i) (hp i))
    · exact congrArg₂ mark (hvec first) (ha.2.trans hb.2.symm)
  · exact Cost.empty h

/-- The slope cover is an input, allowing both free and marked scales. -/
theorem record_cost_of_slope (hJ : ∀ i, |J i| ≤ (T : ℤ))
    (hv : ∀ M, U M → M.Valid) (X Z : σ → ℤ) (hx : ∀ M, U M → M.x S 0 = X)
    (hz : ∀ M, U M → M.z S 0 = Z)
    (hslope : ∀ L, Cost (fun M => U M ∧ M.layout S J = L) (fun M => M.h S) n) :
    Cost U (fun M => M.record S J first mark)
      (localPrice (Fintype.card σ) (Fintype.card ι) T n
        (S.F^2 * wavePrice (Fintype.card σ) (Fintype.card ι) T (T+2))) := by
  apply record_cost_of_rows S J first mark hJ hv X hx hslope
  intro L H hE a
  apply Track.anchor_cost _ _ _ hJ hE (fun M _ => M.row_valid S a) (Z a)
  intro M hM
  change bin S.F S.Q (dot (M.Y S 0 a) X) = Z a
  rw [← hx M hM.1.1]
  exact congrFun (hz M hM.1.1) a

theorem one_record (hJ : ∀ i, |J i| ≤ (T : ℤ))
    (hv : ∀ M, U M → M.Valid) (X Z : σ → ℤ) (hx : ∀ M, U M → M.x S 0 = X)
    (hz : ∀ M, U M → M.z S 0 = Z) :
    Cost U (fun M => M.record S J first mark)
      (localPrice (Fintype.card σ) (Fintype.card ι) T (S.Q ^ Fintype.card σ)
        (S.F^2 * wavePrice (Fintype.card σ) (Fintype.card ι) T (T+2))) := by
  apply record_cost_of_slope S J first mark hJ hv X Z hx hz
  exact fun _ => Cost.power fun l => Cost.bounded fun M _ => M.h_range S l

theorem two_record (hJ : ∀ i, |J i| ≤ (T : ℤ))
    (hv : ∀ M, U M → M.Valid) (X Z : σ → ℤ) (hx : ∀ M, U M → M.x S 0 = X)
    (hz : ∀ M, U M → M.z S 0 = Z)
    (i j : ι) (hr : 0 < r) (ht : r ≤ T) (hj : J j = J i + r)
    (d : σ → ℤ) (hd : ∀ M, U M → ∀ l, M.x S (J j) l - M.x S (J i) l = d l) :
    Cost U (fun M => M.record S J first mark)
      (localPrice (Fintype.card σ) (Fintype.card ι) T (T ^ Fintype.card σ)
        (S.F^2 * wavePrice (Fintype.card σ) (Fintype.card ι) T (T+2))) :=
  record_cost_of_slope S J first mark hJ hv X Z hx hz (slope_cost S J i j hr ht hj d hd)

end Sample
#print axioms Sample.one_record
#print axioms Sample.two_record

end
end MatrixLabel
