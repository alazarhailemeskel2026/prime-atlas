import LongProgressionGrid
import MaskInductionModerate

/-!
# The direct term on a long progression window

Use a fixed grid of intervals of length twice the fortieth power of
the larger of the step and the cutoff. The moderate estimate on those
intervals has no step loss, and translating the cover preserves its
overlap of at most six. The same proof checks the radius requirements
on the whole window.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
open scoped Classical
noncomputable section
namespace LongProgression

variable {A : DefectSystem} {Λ : Finset ℕ} {n k d K d₀ q : ℕ} {I : Window}
    {P : Profile} {T D : Finset ℤ} {a : ℤ} {b : Bool} {g : ℤ → ℝ} {C : ℝ}

theorem radius (hi : I.valid (sites 0 (n+1)) T)
    (hr : (n+1)^200 ≤ A.R) (ht : Run T k a d) (hk : 0 < k) (hd : d ≤ I.n) :
    I.n ≤ n+1 ∧ I.n ≤ 2*A.R+1 ∧ apSpan d k ≤ 2*A.R+1 ∧ d^100 ≤ A.R := by
  have hn : I.n ≤ n+1 := by
    rw [← I.card_points,← sites_card 0 (n+1)]
    apply card_le_card
    intro x hx
    exact hi.2.2 (mem_biUnion.mpr ⟨0,hi.1,by simpa [Window.points] using hx⟩)
  have ha : ∀ t ∈ T, 0 ≤ I.l + t ∧ I.l + t < 0 + ((n+1:ℕ):ℤ) := by
    intro t hm
    apply mem_sites.mp
    apply hi.2.2
    refine mem_biUnion.mpr ⟨t,hm,mem_sites.mpr ⟨le_rfl,?_⟩⟩
    have := hi.2.1
    omega
  have hs : apSpan d k ≤ n+1 := by
    have h₁ := (ha a (ht.first hk)).1
    have h₂ := (ha _ (ht.2 (k-1) (by omega))).2
    have h₃ : (((k-1)*d:ℕ):ℤ) = ((k-1:ℕ):ℤ)*d := by rw [Nat.cast_mul]
    unfold apSpan
    omega
  have hb := (Nat.le_self_pow (by decide : 200 ≠ 0) (n+1)).trans hr
  exact ⟨hn,by omega,by omega,(Nat.pow_le_pow_left (hd.trans hn) _).trans
    ((Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 100 ≤ 200)).trans hr)⟩

theorem short_bound (hm : Moderate A Λ P K d₀ C g)
    (ht : Run T k a d) (hk : K ≤ k) (hd : d ≤ I.n)
    (hl : I.n ≤ (max d₀ d)^41) (hb : I.n ≤ 2*A.R+1) (hs : apSpan d k ≤ 2*A.R+1)
    (hr : d^100 ≤ A.R) :
    I.mean P T A.b ≤ C * progCost A.θ k T.card * (I.move a).weight g := by
  have hp := ht.1.trans_le hd
  have he : stepLoss d I.n = 1 := max_eq_left
    ((div_le_one (Nat.cast_pos.mpr hp)).mpr (Nat.cast_le.mpr hd))
  simpa only [he,mul_one] using (hm T a d k I ht hk hp hl hb hs hr).1

def tiny (I : Window) (q : ℕ) (hi : 0 < I.n) (hq : 2 ≤ q) : Grid where
  base := I
  limit := 2*q^40
  pad := 1
  large := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  positive := hi

def direct (G : Grid) (T : Finset ℤ) (b : Bool) (w : Signs) : ℝ :=
  ∑ j ∈ slots G, (maskMax T (G.test j).l (G.test j).n b w:ℝ)

theorem direct_nonneg (G : Grid) (T : Finset ℤ) (b : Bool) (w : Signs) :
    0 ≤ direct G T b w := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem direct_mean (G : Grid) (hd : maskSites T G.base.l G.base.n ⊆ D)
    (hp : G.pad ≤ G.base.n) :
    siteMean P D (direct G T b) =
      ∑ j ∈ slots G, (G.test j).mean P T b := by
  unfold direct
  rw [siteMean_sum P D (slots G)
    (fun j w => (maskMax T (G.test j).l (G.test j).n b w:ℝ))]
  refine sum_congr rfl ?_
  intro j _
  apply maskMean_enlarge
  intro x hx
  obtain ⟨t,ht,hm⟩ := mem_biUnion.mp hx
  exact hd (mem_biUnion.mpr ⟨t,ht,Window.move_subset (G.test_inside hp j) t hm⟩)

theorem tiny_length (hi : 0 < I.n) (hq : 2 ≤ q) (hn : q^41 < I.n) :
    (tiny I q hi hq).step = q^40 ∧ q ≤ (tiny I q hi hq).length ∧
      (tiny I q hi hq).length ≤ q^41 := by
  have h₁ : q ≤ q^40 := Nat.le_self_pow (by decide) _
  have h₂ : 2 * q^40 ≤ q^41 := by
    rw [pow_succ q 40,mul_comm]
    exact Nat.mul_le_mul_left _ hq
  simp only [Grid.step,Grid.length,tiny,if_neg (show ¬ I.n ≤ 2*q^40 by omega)]
  omega

theorem direct_bound (hm : Moderate A Λ P K d₀ C g)
    (hc : 0 ≤ C) (hg : ∀ x, 1 ≤ g x) (ht : Run T k a d) (hk : K ≤ k)
    (hi : 0 < I.n) (hq : 2 ≤ max d₀ d) (hn : (max d₀ d)^41 < I.n)
    (hb : I.n ≤ 2*A.R+1) (hs : apSpan d k ≤ 2*A.R+1) (hr : d^100 ≤ A.R)
    (hd : maskSites T I.l I.n ⊆ D) :
    siteMean P D (direct (tiny I (max d₀ d) hi hq) T A.b) ≤
      6*C*progCost A.θ k T.card * (I.move a).weight g := by
  let G := tiny I (max d₀ d) hi hq
  have hp : G.pad ≤ G.base.n := hi
  rw [direct_mean G hd hp]
  obtain ⟨_,hl,hu⟩ := tiny_length hi hq hn
  have hc' : 0 ≤ C * progCost A.θ k T.card :=
    mul_nonneg hc (Real.rpow_nonneg (by norm_num) _)
  calc
    _ ≤ ∑ j ∈ slots G, C * progCost A.θ k T.card * ((G.test j).move a).weight g := by
      apply sum_le_sum
      intro j _
      exact short_bound hm ht hk ((le_max_right _ _).trans hl) hu
        (hu.trans (hn.le.trans hb)) hs hr
    _ = C * progCost A.θ k T.card * (∑ j ∈ slots G, ((G.test j).move a).weight g) :=
      (mul_sum _ _ _).symm
    _ ≤ C * progCost A.θ k T.card * (6 * (I.move a).weight g) :=
      mul_le_mul_of_nonneg_left ((((used G).cover hp le_rfl).move a).weight hg) hc'
    _ = _ := by ring

#print axioms radius
#print axioms short_bound
#print axioms direct_mean
#print axioms direct_bound
end LongProgression
