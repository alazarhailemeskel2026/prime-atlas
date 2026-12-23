import MatrixLabelFuture

/-!
# Counting the future part of a record

The possible tick patterns at the one active index cost a polynomial.
Given the letter at the anchor, there is a bounded list of all letters one
tick to either side. All other indices are fixed. The product estimate
covers any finite list of future indices, without a common upper bound on
their resolutions.
-/

set_option autoImplicit false

namespace MatrixLabel
open Finset
noncomputable section

variable {α σ ι τ : Type*} [Fintype σ] {U : Sample σ → Prop} {P : α → Prop}

def futurePrice (s k : ℕ) : ℕ := floorPrice k 1 2 * (tipPrice s * tipPrice s)

namespace Sample
variable (S : Scale)

theorem tip_cost (δ : ℤ) (hd : |δ| ≤ 1)
    (hv : ∀ M, U M → M.Valid) (A : Letter σ) (ha : ∀ M, U M → M.letter S 0 = A) :
    Cost U (fun M => M.tip S δ) (tipPrice (Fintype.card σ)) := by
  have hx (M : Sample σ) (hM : U M) : M.x S 0 = A.1 := congrArg Prod.fst (ha M hM)
  have hz (M : Sample σ) (hM : U M) : M.z S 0 = A.2.1 :=
    congrArg (fun B : Letter σ => B.2.1) (ha M hM)
  have hp (M : Sample σ) (hM : U M) : M.grid.ticks 0 % 2 = A.2.2 :=
    congrArg (fun B : Letter σ => B.2.2) (ha M hM)
  have hX : Cost U (fun M => M.changeX δ) (3 ^ Fintype.card σ) := by
    apply Cost.power
    intro l
    apply Cost.interval (m := 1) 0
    intro M hM
    rw [sub_zero]
    exact tick_step ((hv M hM).xi_bound l) hd _
  have hY : Cost U (fun M => M.changeY S δ) ((9 ^ Fintype.card σ) ^ Fintype.card σ) :=
    Cost.power fun a => Cost.power fun l => change_y_cost S δ hd hv a l
  apply (hX.pair hY).branch
  intro b
  let B (M : Sample σ) := U M ∧ (M.changeX δ,M.changeY S δ) = b
  have hy (M : Sample σ) (hM : B M) : M.changeY S δ = b.2 := congrArg Prod.snd hM.2
  have hZ : Cost B (fun M => (M.tip S δ).2.1) ((2*(Fintype.card σ+2)+1)^Fintype.card σ) := by
    apply Cost.power
    intro l
    let c (M : Sample σ) := dot (M.Y S 0 l) (M.x S 0)
    let d (M : Sample σ) := dot (M.tipY S δ l) (M.changeX δ)
    have h := cost_shifted_bin (P := B) S c d (dot (b.2 l) A.1) (A.2.1 l)
      (fun M hM => congrFun (hz M hM.1) l)
      (fun M hM => M.tip_small S δ hd (hv M hM.1) l)
    apply h.replace
    intro M hM
    rw [← hy M hM,← hx M hM.1]
    exact (bin_congr _ S.qpos (M.tip_phase S δ l)).symm
  apply hZ.determines
  intro M hM N hN he
  have h₁ : M.changeX δ = N.changeX δ := congrArg Prod.fst (hM.2.trans hN.2.symm)
  apply Prod.ext
  · change M.tipX S δ = N.tipX S δ
    funext l
    rw [tip_x_eq,tip_x_eq,hx M hM.1,hx N hN.1,h₁]
  · apply Prod.ext he
    exact (Int.ModEq.add_right δ
      (show M.grid.ticks 0 ≡ N.grid.ticks 0 [ZMOD 2] from
        (hp M hM.1).trans (hp N hN.1).symm)).eq

variable [Fintype ι] (J : ι → ℤ)

theorem future_cost (hv : ∀ M, U M → M.Valid)
    (A : Letter σ) (ha : ∀ M, U M → M.letter S 0 = A)
    (ht : ∀ M, U M → ∀ i, |M.grid.ticks (J i) - M.grid.ticks 0| ≤ 1) :
    Cost U (fun M i => M.letter S (J i)) (futurePrice (Fintype.card σ) (Fintype.card ι)) := by
  let u (i : ι) (z : ℝ × ℝ) := z.1 + (J i : ℝ)*z.2
  let x (M : Sample σ) := (Int.fract M.grid.a,M.grid.d)
  let d (M : Sample σ) (i : ι) := M.grid.ticks (J i) - M.grid.ticks 0
  have hu (i : ι) : IsAffine (u i) := by
    intro a b t
    simp [u]
    ring
  have hd (M : Sample σ) (_ : U M) (i : ι) : d M i = ⌊u i (x M)⌋ := by
    unfold d u x
    rw [Grid.ticks_zero,Grid.ticks,← Int.floor_sub_intCast]
    simp only [Int.fract]
    congr 1
    ring
  have hc := Cost.floor_formulas (P := U) (v := d) u hu x (fun _ => 0) 1 hd
    (fun M hM i => by rw [sub_zero]; exact ht M hM i)
  simp only [Module.finrank_prod,Module.finrank_self] at hc
  have hp := tip_cost S 1 (by decide) hv A ha
  have hn := tip_cost S (-1) (by decide) hv A ha
  apply (hc.pair (hp.pair hn)).determines
  intro M hM N hN h
  obtain ⟨hd',htips⟩ := Prod.mk.inj h
  obtain ⟨hp',hn'⟩ := Prod.mk.inj htips
  funext i
  have hdi := congrFun hd' i
  have hbi : |d M i| ≤ 1 := ht M hM i
  have hcases : d M i = 1 ∨ d M i = -1 ∨ d M i = 0 := by
    have := abs_le.mp hbi
    omega
  rcases hcases with e | e | e
  · exact (M.tip_eq S 1 e).trans (hp'.trans (N.tip_eq S 1 (hdi.symm.trans e)).symm)
  · exact (M.tip_eq S (-1) e).trans (hn'.trans (N.tip_eq S (-1) (hdi.symm.trans e)).symm)
  · have em : M.letter S (J i) = A := by
      rw [M.tip_eq S 0 e,← ha M hM,M.tip_eq S 0 (j := 0) (sub_self _)]
    have en : N.letter S (J i) = A := by
      rw [N.tip_eq S 0 (hdi.symm.trans e),← ha N hN,N.tip_eq S 0 (j := 0) (sub_self _)]
    exact em.trans en.symm

end Sample

/-- Future ticks remain within one of the anchor, and only one index can
vary anywhere on the word. -/
structure Future (J : ι → ℤ) (M : τ → Sample σ) : Prop where
  small : ∀ l i, |(M l).grid.ticks (J i) - (M l).grid.ticks 0| ≤ 1
  one : ∃ o : Option τ, ∀ l, o ≠ some l → ∀ i, (M l).grid.ticks (J i) = (M l).grid.ticks 0

variable [Fintype ι] [Fintype τ]

theorem future_cover (D : τ → Scale) (J : ι → ℤ) (M : α → τ → Sample σ)
    (hv : ∀ a, P a → ∀ l, (M a l).Valid) (ha : ∀ a, P a → Future J (M a))
    (c : τ → Letter σ) (hc : ∀ a, P a → ∀ l, (M a l).letter (D l) 0 = c l) :
    Cost P (fun a l i => (M a l).letter (D l) (J i))
      ((Fintype.card τ + 1) * (futurePrice (Fintype.card σ) (Fintype.card ι) + 1)) := by
  classical
  let Q (o : Option τ) (a : α) := ∀ l, o ≠ some l → ∀ i,
    (M a l).grid.ticks (J i) = (M a l).grid.ticks 0
  have ho : (univ : Finset (Option τ)).card = Fintype.card τ + 1 := by simp
  rw [← ho]
  apply Cost.alternatives univ Q
  · intro a h
    obtain ⟨o,he⟩ := (ha a h).one
    exact ⟨o,mem_univ _,he⟩
  intro o
  let R (a : α) := P a ∧ Q o a
  have hfixed (a : α) (h : R a) (l : τ) (hl : o ≠ some l) (i : ι) :
      (M a l).letter (D l) (J i) = c l := by
    rw [← hc a h.1 l]
    unfold Sample.letter Sample.z Sample.x Sample.Y Grid.cell Grid.parity
    rw [h.2 l hl i]
  cases o with
  | none =>
    apply Cost.bound _ (Nat.succ_pos _)
    apply Cost.single
    intro a ha' b hb'
    funext l i
    exact (hfixed a ha' l (by simp) i).trans (hfixed b hb' l (by simp) i).symm
  | some t =>
    let W (N : Sample σ) := ∃ a, R a ∧ M a t = N
    have hv' : ∀ N, W N → N.Valid := by
      rintro _ ⟨a,h,rfl⟩
      exact hv a h.1 t
    have hc' : ∀ N, W N → N.letter (D t) 0 = c t := by
      rintro _ ⟨a,h,rfl⟩
      exact hc a h.1 t
    have ht' : ∀ N, W N → ∀ i, |N.grid.ticks (J i) - N.grid.ticks 0| ≤ 1 := by
      rintro _ ⟨a,h,rfl⟩
      exact (ha a h.1).small t
    have h := (Sample.future_cost (D t) J hv' (c t) hc' ht').precomp (R := R)
      (fun a => M a t) (fun a h => ⟨a,h,rfl⟩)
    apply (h.bound (Nat.le_succ _)).determines
    intro a ha' b hb' he
    funext l i
    by_cases hl : t = l
    · subst l
      exact congrFun he i
    · exact (hfixed a ha' l (by simpa) i).trans (hfixed b hb' l (by simpa) i).symm

#print axioms Sample.tip_cost
#print axioms future_cover

end
end MatrixLabel
