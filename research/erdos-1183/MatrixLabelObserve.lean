import MatrixLabelCatalog
import MatrixFreqCover

/-!
# From the selected catalog to simultaneous matrix observations

The test description at each active scale belongs to a finite list
depending only on that scale. Cost estimates for dependent products
give a short list covering the prescribed events. Its elements all have
the same mean budget, because the x data at paired scales are separated.
The residue estimate is uniform over all weights obeying the window's
fiber bound.
-/

set_option autoImplicit false

universe u v w
namespace MatrixLabel
open MatrixFreq Fourier Finset
open scoped Classical
noncomputable section

theorem Cost.dependent {ι : Type u} [Fintype ι] {α : Type v} {β : ι → Type w}
    {P : α → Prop} {n : ι → ℕ} {x : α → ∀ j, β j}
    (h : ∀ j, Cost P (fun a => x a j) (n j)) :
    Cost P x (∏ j, n j) := by
  choose A hA ha using h
  refine ⟨Fintype.piFinset A,?_,fun a h => Fintype.mem_piFinset.mpr fun j => ha j a h⟩
  rw [Fintype.card_piFinset]
  exact prod_le_prod' fun j _ => hA j

variable {σ : Type u} [Fintype σ] [DecidableEq σ] {α : Type v}
  {s m L N : ℕ} {c : ℝ}

namespace Schedule
variable (G : Schedule s c) (hL : 0 < L) (ω : Fin L → MatrixProb.Draw σ (Fin N))
    (W : Window α m) (i j : ℕ) (u : ℕ → Use)

structure Observed : Prop where
  fixed : ∀ l ∈ G.active m, u l ≠ .skip → ∀ a ∈ W.E, ∀ b ∈ W.E,
    (atExponent hL ω (W.start a) W.d l).x (G.atLevel l) i =
      (atExponent hL ω (W.start b) W.d l).x (G.atLevel l) i
  pair : ∀ l ∈ G.active m, u l = .paired → ∀ a ∈ W.E, ∀ b ∈ W.E,
    let A := atExponent hL ω (W.start a) W.d l
    let B := atExponent hL ω (W.start b) W.d l
    A.z (G.atLevel l) i = B.z (G.atLevel l) i ∧
    A.x (G.atLevel l) j = B.x (G.atLevel l) j ∧
    A.z (G.atLevel l) j = B.z (G.atLevel l) j
  separated : ∀ l ∈ G.active m, u l = .paired → ∀ a ∈ W.E,
    let A := atExponent hL ω (W.start a) W.d l
    Separated (G.atLevel l) (A.x (G.atLevel l) i) (A.x (G.atLevel l) j)

def read (a : α) : (G.catalog σ).Pick (G.active m) :=
  fun l => (atExponent hL ω (W.start a) W.d l.val).code (G.atLevel l.val) i j (u l.val)

def coverSet : Finset ((G.catalog σ).Pick (G.active m)) :=
  W.E.image (G.read hL ω W i j u)

def trialFee (m : ℕ) (u : ℕ → Use) : ℝ :=
  ∏ l ∈ G.active m, Use.fee (G.atLevel l) s (u l)

def trials (m : ℕ) (u : ℕ → Use) : ℕ :=
  ∏ l ∈ G.active m, Use.count s (u l)

def trialPrice (m : ℕ) (u : ℕ → Use) : ℝ :=
  ∏ l ∈ G.active m, (Use.count s (u l):ℝ) * Use.fee (G.atLevel l) s (u l)

theorem trialPrice_eq : G.trialPrice m u = (G.trials m u:ℝ) * G.trialFee m u := by
  rw [trialPrice,prod_mul_distrib,trials,Nat.cast_prod,trialFee]

theorem fee_nonneg : 0 ≤ G.trialFee m u := by
  have hw := weight_pos
  apply prod_nonneg
  intro l _
  cases u l <;> simp only [Use.fee,feeX,feeY] <;> positivity

private theorem scalar_arg (n d l i R : ℕ) (u : ℝ) :
    (Grid.actual n d l).raw u i / R =
      ((i:ℝ)*d+n)*(u / ((2:ℝ)^l*R)) := by
  simp only [Grid.actual,Grid.raw,Int.cast_natCast,add_sub_cancel_right]
  rw [← div_div]
  ring

theorem phase_eq (hm : m < L) (a : α) (l : ↥(G.active m)) :
    (atExponent hL ω (W.start a) W.d l.val).arg (G.atLevel l.val) i =
      fun t => ((i:ℝ)*W.d+W.start a) * (G.catalog σ).theta (index hL) ω l.val t := by
  have hl := (G.active_below l.property).trans_lt hm
  funext t
  cases t with
  | inl b =>
    simp only [atExponent,Sample.arg,MatrixProb.sample,Sum.elim_inl,
      Catalog.theta,catalog,resolution,index_val hL hl]
    exact scalar_arg _ _ _ _ _ _
  | inr b =>
    simp only [atExponent,Sample.arg,MatrixProb.sample,Sum.elim_inr,
      Catalog.theta,catalog,resolution,index_val hL hl]
    exact scalar_arg _ _ _ _ _ _

theorem cover_nonneg (p : (G.catalog σ).Pick (G.active m)) (x : ℝ) :
    0 ≤ ((G.catalog σ).output (G.active m) p (index hL) ω x).re := by
  unfold Catalog.output
  refine Major.re (Major.prod_zero ?_)
  intro l
  exact ticket_nonneg (G.atLevel l.val) (σ := σ) (p l) _

theorem cover_lower (hm : m < L) (a : α) (ha : a ∈ W.E) :
    ∃ p ∈ G.coverSet hL ω W i j u, 1 ≤
      ((G.catalog σ).output (G.active m) p (index hL) ω ((i:ℝ)*W.d+W.start a)).re := by
  refine ⟨G.read hL ω W i j u a,mem_image_of_mem _ ha,Major.re (Major.prod_one ?_)⟩
  intro l
  rw [← G.phase_eq hL ω W i hm a l]
  exact Sample.code_lower _ _ _ _ (MatrixProb.sample_valid _ _ _ _ _) _

theorem cover_fee (hσ : Fintype.card σ = s) (ho : G.Observed hL ω W i j u)
    (p : (G.catalog σ).Pick (G.active m)) (hp : p ∈ G.coverSet hL ω W i j u) :
    (G.catalog σ).budget (G.active m) p ≤ G.trialFee m u := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  rw [trialFee,← Finset.prod_coe_sort]
  apply le_of_eq
  apply prod_congr rfl
  intro l _
  have h := (atExponent hL ω (W.start a) W.d l.val).code_fee
    (G.atLevel l.val) i j (u l.val) (fun hu => ho.separated l.val l.property hu a ha)
  rw [hσ] at h
  exact h

theorem cover_card (hσ : Fintype.card σ = s) (ho : G.Observed hL ω W i j u) :
    (G.coverSet hL ω W i j u).card ≤ G.trials m u := by
  let P (a : α) := a ∈ W.E
  have h : Cost P (G.read hL ω W i j u) (G.trials m u) := by
    rw [trials,← Finset.prod_coe_sort]
    apply Cost.dependent
    intro l
    let f (a : α) := atExponent hL ω (W.start a) W.d l.val
    let R (M : Sample σ) := ∃ a ∈ W.E, f a = M
    have hv (M : Sample σ) (hM : R M) : M.Valid := by
      obtain ⟨a,_,rfl⟩ := hM
      exact MatrixProb.sample_valid _ _ _ _ _
    have hf (M : Sample σ) (hM : R M) (N : Sample σ) (hN : R N) :
        M.grid.d = N.grid.d ∧ M.zeta = N.zeta := by
      obtain ⟨a,_,rfl⟩ := hM
      obtain ⟨b,_,rfl⟩ := hN
      exact ⟨rfl,rfl⟩
    have hx : u l.val ≠ .skip → ∀ M, R M → ∀ N, R N →
        M.x (G.atLevel l.val) i = N.x (G.atLevel l.val) i := by
      rintro hu _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      exact ho.fixed _ l.property hu a ha b hb

    have h₁ := Sample.code_cost (G.atLevel l.val) i j (u l.val) hv hf hx
      (by
        rintro hu _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
        exact ho.pair _ l.property hu a ha b hb)
    rw [hσ] at h₁
    exact h₁.precomp f (fun a ha => ⟨a,ha,rfl⟩)
  exact h.card_image W.E (fun _ ha => ha)

theorem cover_bound (hσ : Fintype.card σ = s) (ho : G.Observed hL ω W i j u) :
    ((G.coverSet hL ω W i j u).card:ℝ) * G.trialFee m u ≤ G.trialPrice m u := by
  rw [trialPrice_eq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.cover_card hL ω W i j u hσ ho))
    (G.fee_nonneg u)

abbrev Uniform (m : ℕ) :=
  (G.catalog σ).Good (G.active m) m (modulusCap m) (index hL) ω

private theorem step_bound (h : Smooth s c m) :
    2^m ≤ 2*W.d := by
  have hm : 1 ≤ m := by have := h.large; omega
  have e : 2^m = 2*2^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel hm]
  rw [e]
  exact Nat.mul_le_mul_left _ W.step.1.le

theorem residue_bound (h : Smooth s c m) (hσ : Fintype.card σ = s)
    (hm : m < L) (hg : G.Uniform hL ω m) (ho : G.Observed hL ω W i j u)
    {D : ℕ} (hD : 0 < D) (hu : (D:ℝ) ≤ (2:ℝ)^((m:ℝ)/100))
    (r : ℕ) (hr : r < D) :
    (∑ a ∈ W.E with W.start a % D = r, W.weight a) ≤ 4*G.trialPrice m u/D := by
  have hd := (le_modulus hu).trans
    (modulus_step (show 2 ≤ m by have := h.large; omega) W.step.1)
  apply (Catalog.Good.cover_le hg W.E W.start W.weight W.left W.d D ((i:ℝ)*W.d)
    (G.coverSet hL ω W i j u) hD (le_modulus hu) hd (step_bound W h)
    W.nonneg W.inside W.atom (fun p _ => G.cover_nonneg hL ω p)
    (G.cover_lower hL ω W i j u hm)
    (G.trialFee m u) (G.cover_fee hL ω W i j u hσ ho) r hr).trans
  rw [mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (G.cover_bound hL ω W i j u hσ ho) (by norm_num))
    (Nat.cast_nonneg _)

theorem total_bound (h : Smooth s c m) (hσ : Fintype.card σ = s)
    (hm : m < L) (hg : G.Uniform hL ω m) (ho : G.Observed hL ω W i j u) :
    (∑ a ∈ W.E, W.weight a) ≤ 2*G.trialPrice m u := by
  apply (Catalog.Good.cover_one_le hg W.E W.start W.weight W.left W.d ((i:ℝ)*W.d)
    (G.coverSet hL ω W i j u) (modulus_pos m) (step_bound W h)

    W.nonneg W.inside W.atom (fun p _ => G.cover_nonneg hL ω p)
    (G.cover_lower hL ω W i j u hm)
    (G.trialFee m u) (G.cover_fee hL ω W i j u hσ ho)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (G.cover_bound hL ω W i j u hσ ho) (by norm_num)

end Schedule

def atomConstant (s : ℕ) : ℝ := (2*Fourier.weight)^s

theorem atom_one (s : ℕ) : 1 ≤ atomConstant s :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) weight_one)

private def constantWindow {d : ℕ} (hd : 2^(m-1) < d ∧ d ≤ 2^m)
    (x₀ : ℕ) (E : Finset (Fin d)) : Window (Fin d) m where
  E := E
  start a := x₀ + a.val
  weight _ := 1/(d:ℝ)
  left := x₀
  d := d
  step := hd
  nonneg _ _ := by positivity
  inside a _ := ⟨Nat.le_add_right _ _,by omega⟩
  atom i := by
    have hc : (E.filter (fun a => x₀ + a.val = i)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      have h₁ := (mem_filter.mp ha).2
      have h₂ := (mem_filter.mp hb).2
      exact Fin.ext (by omega)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hc)

private def oneSite (H : Finset ℕ) (l : ℕ) : Use :=
  if l ∈ H then .single else .skip

namespace Schedule
variable (G : Schedule s c)

private theorem price_oneSite (H : Finset ℕ) (hH : H ⊆ G.active m) :
    G.trialPrice m (oneSite H) =
      ∏ l ∈ H, atomConstant s / ((G.atLevel l).Q:ℝ)^s := by
  unfold trialPrice
  rw [← prod_subset hH (by
    intro l _ hl
    simp [oneSite,hl,Use.count,Use.fee])]
  apply prod_congr rfl
  intro l hl
  simp only [oneSite,hl,if_true,Use.count,Use.fee,atomConstant,feeX,
    Nat.cast_pow,Nat.cast_ofNat,mul_pow,div_pow]
  rw [mul_div_assoc]

theorem atoms (hL : 0 < L) (ω : Fin L → MatrixProb.Draw σ (Fin N))
    (h : Smooth s c m) (hσ : Fintype.card σ = s)
    (hm : m < L) (hg : G.Uniform hL ω m) :
    AtomControl G hL ω m (G.active m) (atomConstant s) := by
  intro d x₀ i hd S hS E hE
  let W := constantWindow hd x₀ E
  have ho : G.Observed hL ω W i i (oneSite S) := by
    refine ⟨?_,?_,?_⟩
    · intro l _ hl a ha b hb
      have h₁ : l ∈ S := by by_contra hc; simp [oneSite,hc] at hl
      exact hE a ha b hb l h₁
    · intro l _ hl
      unfold oneSite at hl
      split at hl <;> contradiction
    · intro l _ hl
      unfold oneSite at hl
      split at hl <;> contradiction
  have hc := G.total_bound hL ω W i i (oneSite S) h hσ hm hg ho
  change (∑ _ ∈ E, 1/(d:ℝ)) ≤ _ at hc
  have hd' : 0 < (d:ℝ) := by
    exact_mod_cast (lt_trans (by positivity) hd.1 : 0 < d)

  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ hd',
    G.price_oneSite S hS] at hc
  exact hc.trans_eq (by ring)

end Schedule

#print axioms Schedule.cover_card
#print axioms Schedule.residue_bound
#print axioms Schedule.atoms

end
end MatrixLabel
