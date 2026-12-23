import MaskInductionSchedule
import MaskBandRows
import PilotTransferClean

/-!
# Local hypotheses on the unmarked levels

The conditions used here are pointwise in the original reference.
The upper bound on the active mass follows from the active ideal count.
For the padded term, the cleanliness assumption is only on a neighborhood
of a contributing level. No window-dependent assumption is necessary.
-/

set_option autoImplicit false
open Finset PilotTransfer WeightedLevel LevelProduct
open scoped Classical
noncomputable section

namespace MaskInduction

variable {H : Candidate} {t k d i : ℕ} {P : Profile} {T : Finset ℤ} {w : Signs}
    {A : DefectSystem} {Λ : Finset ℕ} {V W L M : Finset H.carrier}
    {D : Finset (Finset H.carrier)} {J : Finset H.carrier} {F : MaskInduction.Factor}
    {G : Grid} {c : Scale} {u : ℝ} {I : Window}

theorem Band.Top.scale (h : Band.Top H t k) :
    2^k ≤ (U H.carrier t).sup H.weight := by
  obtain ⟨x,hx,hw,_⟩ := h.1
  exact hw.trans (le_sup hx)

theorem Band.Top.active (h : Band.Top H t k) (hk : 200 ≤ k)
    (hs : (LevelProduct.J (U H.carrier t) : ℝ) ≤ ((2^k:ℕ):ℝ)^(0.0005:ℝ)) :
    WeightedPoset.mass H.weight (U H.carrier t) ≤ (2^k)^2/2 := by
  let N := (2:ℕ)^k
  let V := U H.carrier t
  have hn : (16:ℝ) ≤ N := by
    exact_mod_cast (show 2^4 ≤ (2:ℕ)^k from Nat.pow_le_pow_right (by decide) (by omega))
  have hp : 1 ≤ (N:ℝ) := by linarith
  have h₁ : (4:ℝ) ≤ (N:ℝ)^(0.5:ℝ) := by
    rw [show (0.5:ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hn)
  have h₂ : (V.card:ℝ) ≤ (N:ℝ)^(0.5:ℝ) :=
    (Nat.cast_le.mpr (Nat.le_of_succ_le (J_lower V))).trans (hs.trans
      (Real.rpow_le_rpow_of_exponent_le hp (by norm_num)))
  have h₃ : 4*V.card ≤ N := by
    have he := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)
    rw [← Real.rpow_add (show 0 < (N:ℝ) by linarith),
      show (0.5:ℝ)+0.5 = 1 by norm_num, Real.rpow_one] at he
    exact_mod_cast he
  have hm : WeightedPoset.mass H.weight V ≤ V.card * (2*N) := by
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx
    by_contra! he
    have h₄ : x ∈ higher H k t :=
      mem_filter.mpr ⟨hx, by rw [pow_succ,mul_comm]; exact he.le⟩
    exact (card_pos.mpr ⟨x,h₄⟩).ne' h.2
  apply Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
  calc
    _ ≤ V.card*(2*N)*2 := Nat.mul_le_mul_right 2 hm
    _ = 4*V.card*N := by ring
    _ ≤ N*N := Nat.mul_le_mul_right _ h₃
    _ = _ := (sq N).symm

/-- The conditions retained by the removal at a single center and top scale. -/
structure Site (A : DefectSystem) (Λ : Finset ℕ) (d : ℕ) (P : Profile)
    (T : Finset ℤ) (w : Signs) (H : Candidate) (J : Finset H.carrier) (k : ℕ) : Prop where
  top : Band.Top H J.card k
  big : 200 ≤ k
  fit : (d:ℝ) ≤ ((2^k:ℕ):ℝ)^(0.9:ℝ)
  eligible : ((2^k:ℕ):ℝ)^(-0.001:ℝ) ≤ decay (sigma A.θ) T.card
  small : (LevelProduct.J (U H.carrier J.card):ℝ) ≤ ((2^k:ℕ):ℝ)^(0.0005:ℝ)
  good : GoodSite P T A.b w 0 (center H J) (2^k)
  clean : ∀ e : ℕ, ((2^k:ℕ):ℝ)^(0.06:ℝ) ≤ e →
    ∀ z : ℤ, |z - center H J| ≤ 3*((((2^k)^2:ℕ)):ℤ) → A.Clean Λ e (translate z P)

theorem Site.light (h : Site A Λ d P T w H J k) : activeMass H J ≤ (2^k)^2/2 :=
  h.top.active h.big h.small

theorem Site.scale_le (h : Site A Λ d P T w H J k)
    (ha : H.Admissible I.l I.n (masked T A.b w)) : 2^k < I.n := by
  obtain ⟨x,hx,hw,_⟩ := h.top.1
  have h₁ := hw.trans (single_le_sum (f := H.weight)
    (fun _ _ => Nat.zero_le _) (mem_univ x))
  change 2^k ≤ WeightedPoset.mass H.weight univ at h₁
  obtain ⟨h₂,h₃⟩ := endpoints ha
  omega


/-- The clean, short-window part of the earlier progression estimate.
The pilot box also covers the scales used for the local tests. -/
def CleanProgressions (A : DefectSystem) (Λ : Finset ℕ) (P : Profile) (K : ℕ) (u : ℝ) :=
  ∀ (W : Finset ℤ) (a : ℤ) (e l : ℕ) (I : Window),
    Run W l a e → K ≤ l → 0 < I.n → I.n ≤ e^41 →
    I.n ≤ 2*A.R+1 → apSpan e l ≤ 2*A.R+1 → e^100 ≤ A.R →
    A.CleanOn Λ e (I.l+a) I.n P →
    I.mean P W A.b ≤ u * progCost A.θ l W.card * stepLoss e I.n * I.n

private theorem window_power {L D : ℕ} (hp : 1 ≤ L) (hd : (L:ℝ)^(0.06:ℝ) ≤ D) :
    L^2 ≤ D^41 := by
  have ht := pow_le_pow_left₀ (by positivity) hd 41
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)] at ht
  have h₁ : (L:ℝ)^2 ≤ (D:ℝ)^41 := by
    rw [← Real.rpow_natCast (L:ℝ) 2]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp)
      (by norm_num)) ht
  exact_mod_cast h₁

private theorem span_le {L : ℕ} (hh : Added (supp F.H) L) :
    apSpan F.d F.l ≤ L^2 + 1 := by
  have h₁ := (hh.span _ (F.run.first F.positive)).1
  have h₂ := (hh.span _ (F.run.2 (F.l-1) (Nat.sub_lt F.positive (by decide)))).2
  have h₃ : (F.l - 1)*F.d ≤ L^2 := by
    exact_mod_cast (show (((F.l - 1 : ℕ):ℤ) * F.d) ≤ ((L^2:ℕ):ℤ) by omega)
  exact Nat.add_le_add_right h₃ _

private theorem stepLoss_mono {r n e : ℕ} (hr : 0 < r) (hn : r ≤ n) :
    stepLoss e n ≤ stepLoss e r :=
  max_le_max le_rfl (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr hn))


theorem Chosen.clean_on (h : Chosen H L M V W D)
    (hg : G.base = fullWindow (moving H L W))
    (he : G.limit = (2^k)^2) (hp : G.pad ≤ G.limit)
    (hs : ∀ J ∈ D, Site A Λ d P T w H J k)
    (hf : F.H = persistent H V)
    (hd : ((2^k:ℕ):ℝ)^(0.06:ℝ) ≤ F.d)
    (hi : i ∈ productSlots G H L W D) :
    A.CleanOn Λ F.d ((G.test i).l + F.anchor) (G.test i).n P := by
  have hsmall : Added (supp F.H) (2^k) := by
    rw [hf,supp_persistent]
    exact (h.support_small (fun J hj => (hs J hj).light)
      (fun J hj => (hs J hj).small)).1
  obtain ⟨J,hJ,rfl⟩ := mem_image.mp hi
  have hj := h.projected_ideals hJ
  obtain ⟨K,hK,rfl⟩ := projected_mem (H := H) (Q := W) hJ
  have hm := (hs K hK).light
  have hl : G.length ≤ (2^k)^2 := he ▸ G.length_le hp
  have hu := h.displacement hK
  have hd' := abs_le.mp hu
  have hh := Grid.rank_mem hg hj (by rw [Grid.step, he]; exact (h.active_le hK).trans hm)
  obtain ⟨hl₁,hl₂⟩ := Window.mem_points.mp hh
  obtain ⟨ha₁,ha₂⟩ := hsmall.span _ (F.run.first F.positive)
  intro z hz
  apply (hs K hK).clean F.d hd
  obtain ⟨hz₁,hz₂⟩ := mem_sites.mp hz
  simp only [Grid.test] at hl₁ hl₂ hz₁ hz₂
  rw [abs_le]
  omega


theorem Chosen.clean (h : Chosen H L M V W D)
    (ha : H.Admissible I.l I.n (masked T A.b w)) (ht : 0 ∈ T) (hb : I.n^200 ≤ A.R)
    (hg : G.base = fullWindow (moving H L W))
    (he : G.limit = (2^k)^2) (hp : G.pad ≤ G.limit) (hr : 0 < G.pad)
    (hs : ∀ J ∈ D, Site A Λ d P T w H J k)
    (hf : F.H = persistent H V)
    (hd : ((2^k:ℕ):ℝ)^(0.06:ℝ) ≤ F.d) (hl : c.threshold ≤ F.l)
    (hu : 0 ≤ u) (hc : CleanProgressions A Λ P c.K u)
    (hi : i ∈ productSlots G H L W D) :
    (G.test i).mean P (maskSum T (supp F.H)) A.b ≤
      u * progCost A.θ F.l (maskSum T (supp F.H)).card * stepLoss F.d G.pad * (G.test i).n := by
  have hsmall : Added (supp F.H) (2^k) := by
    rw [hf,supp_persistent]
    exact (h.support_small (fun J hj => (hs J hj).light)
      (fun J hj => (hs J hj).small)).1
  obtain ⟨J,hJ⟩ := h.nonempty
  have h₁ := (hs J hJ).scale_le ha
  have h₂' : I.n^2 ≤ A.R := (Nat.pow_le_pow_right (Nat.zero_lt_of_lt h₁)
    (by decide : 2 ≤ 200)).trans hb
  have h₂ := (Nat.pow_le_pow_left h₁.le 2).trans h₂'
  have hstep : F.d ≤ (2^k)^2 := by
    have htwo : 1 < c.threshold :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 0 < c.K+2)
    have hx := (hsmall.span _ (F.run.first F.positive)).1
    have hy := (hsmall.span _ (F.run.2 1 (htwo.trans_le hl))).2
    rw [Nat.cast_one,one_mul] at hy
    omega
  have hbox : F.d^100 ≤ A.R := by
    refine (Nat.pow_le_pow_left (hstep.trans (Nat.pow_le_pow_left h₁.le 2)) 100).trans ?_
    rw [← pow_mul]
    exact hb
  have h₃ : (G.test i).n ≤ (2^k)^2 := (G.length_le hp).trans_eq he
  have h₄ : G.pad ≤ (G.test i).n := G.length_ge hp (le_max_right _ _)
  have h₅ := span_le hsmall
  refine (hc _ _ _ _ (G.test i) (F.run.subset (subset_sum ht _))
    (c.le_threshold.trans hl) G.length_pos
    (h₃.trans (window_power (Nat.two_pow_pos _) hd)) (by omega) (by omega) hbox
    (h.clean_on hg he hp hs hf hd hi)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (stepLoss_mono hr h₄)
    (mul_nonneg hu (by unfold progCost; positivity))

#print axioms Band.Top.active
#print axioms Site.light
#print axioms Chosen.clean_on
#print axioms Chosen.clean
end MaskInduction
