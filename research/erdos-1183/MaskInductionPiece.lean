import MaskInductionSavings
import MaskInductionWeights

/-!
# Applying the two estimates to individual products

The long-progression estimate and the separated-shifts estimate are
inputs from earlier parts of the argument. For recursive tests the only
input is the desired bound on strictly shorter intervals. In particular
the hypotheses on pieces below contain no inductive coefficients.

The moving interval and each translation by a persistent support point
must be contained in the parent. These projection facts imply both the
strict length decrease and containment of every enlarged-mask test in the
original sign experiment.
-/

set_option autoImplicit false
open Finset PilotTransfer
open scoped Classical
noncomputable section

namespace MaskInduction

/-- The general long-progression estimate in the range d ≤ |J|. -/
def Progressions (θ : Params) (c : Scale) (D : Finset ℤ) (P : Profile)
    (g : ℤ → ℝ) (b : Bool) : Prop :=
  ∀ I : Window, ∀ T : Finset ℤ, I.valid D T → ∀ k ≥ c.K, ∀ a d,
    Run T k a d → d ≤ I.n →
    I.mean P T b ≤ c.C * progCost θ k T.card * (I.move a).weight g

/-- The separated-shifts estimate is used only when the progression
    step is longer than the parent interval. -/
def Exposed (θ : Params) (c : Scale) (D : Finset ℤ) (P : Profile) (b : Bool) : Prop :=
  ∀ I : Window, ∀ T : Finset ℤ, I.valid D T →
    (∃ S ⊆ T, S.card = c.K ∧ ∀ x ∈ S, ∀ y ∈ S, x < y → x + I.n ≤ y) →
    I.mean P T b ≤ c.C * (I.n : ℝ) *
      ((2 : ℝ) ^ (omegaRate θ * T.card) * (1-θ.p)^T.card)

def Bound (θ : Params) (C : ℕ → ℝ) (P : Profile) (g : ℤ → ℝ)
    (b : Bool) (I : Window) (T : Finset ℤ) : Prop :=
  I.mean P T b ≤ C T.card * decay (sigma θ) T.card * I.total g T

variable {θ : Params} {c : Scale} {D T : Finset ℤ} {P : Profile} {g : ℤ → ℝ}
    {b : Bool} {I : Window} {C : ℕ → ℝ}

theorem progression_case (hg : ∀ x, 1 ≤ g x) (hp : Progressions θ c D P g b)
    (he : Exposed θ c D P b) (hi : I.valid D T) (hr : HasRun T c.K) :
    I.mean P T b ≤ c.C * decay (sigma θ) T.card * I.total g T := by
  obtain ⟨a, d, h⟩ := hr
  by_cases hd : d ≤ I.n
  · exact (hp I T hi _ le_rfl a d h hd).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (prog_simple θ c.K T.card) c.pos.le)
        (Window.weight_le_total hg I (h.first c.positive)) (Window.weight_nonneg hg _)
        (mul_nonneg c.pos.le (decay_pos _ _).le))
  · let f := fun i : ℕ => a + (i : ℤ) * d
    let S := (range c.K).image f
    have hsub : S ⊆ T := by
      intro x hx
      obtain ⟨i, hi', rfl⟩ := mem_image.mp hx
      exact h.2 i (mem_range.mp hi')
    have hd' : 0 < (d : ℤ) := by exact_mod_cast h.1
    have hinj : Function.Injective f := by
      intro i j e
      exact_mod_cast mul_right_cancel₀ hd'.ne' (add_left_cancel e)
    have hcard : S.card = c.K := (card_image_of_injective _ hinj).trans (card_range _)
    have hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → x + I.n ≤ y := by
      intro x hx y hy hxy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      unfold f at *
      have hlt := (mul_lt_mul_iff_left₀ hd').mp (lt_of_add_lt_add_left hxy)
      have hle := mul_le_mul_of_nonneg_right
        (show (i : ℤ)+1 ≤ j by omega) hd'.le
      rw [add_mul, one_mul] at hle
      omega
    refine (he I T hi ⟨S, hsub, hcard, hsep⟩).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (exposed_decay θ _) c.pos.le)
      ((Window.length_le hg I).trans (Window.base_le_total hg I hi.1))
      (Nat.cast_nonneg _) (mul_nonneg c.pos.le (decay_pos _ _).le)

/-- A terminal moving factor, with an explicit family of test windows. -/
structure Piece where
  F : Factor
  J : Window
  slots : Finset ℕ
  W : ℕ → Window

namespace Piece

def tests (p : Piece) (P : Profile) (b : Bool) (T : Finset ℤ) : ℝ :=
  (p.F.H.size : ℝ) * ∑ i ∈ p.slots, (p.W i).mean P (maskSum T (supp p.F.H)) b

structure Inside (p : Piece) (c : Scale) (I : Window) : Prop where
  positive : 0 < p.J.n
  projection : ∀ e ∈ supp p.F.H, (p.J.move e).points ⊆ I.points
  cover : Cover p.slots p.W p.J c.C
  length : ∀ i ∈ p.slots, 0 < (p.W i).n

variable {p : Piece}

theorem Inside.shorter (h : p.Inside c I) (i : ℕ) (hi : i ∈ p.slots) :
    (p.W i).n < I.n := by
  obtain ⟨d, hd, hm⟩ := supp_pos p.F.H p.F.nonempty
  have h₀ : p.J.points ⊆ I.points := by
    simpa only [Window.move_zero] using h.projection 0 (supp_zero _)
  have hs := Window.proper h.positive (show (0 : ℤ) < d by exact_mod_cast hd) h₀
    (h.projection _ hm)
  have he := card_le_card (h.cover.inside i hi)
  rw [Window.card_points, Window.card_points] at he
  exact he.trans_lt hs

theorem Inside.valid (h : p.Inside c I) (hi : I.valid D T) (i : ℕ) (hm : i ∈ p.slots) :
    (p.W i).valid D (maskSum T (supp p.F.H)) :=
  Window.project hi (supp_zero _) h.projection (h.length i hm) (h.cover.inside i hm)

/-- The full moving interval pays for all unpadded recursive windows.
    No factor depending on the original shift count enters the overlap. -/
theorem recursive (hg : ∀ x, 1 ≤ g x) (hs : Stability θ c) (hi : I.valid D T)
    (hn : ¬ HasRun T c.K) (hc : Antitone C) (hC : ∀ s, 0 ≤ C s)
    (ih : ∀ J : Window, J.n < I.n → ∀ W, J.valid D W → Bound θ C P g b J W)
    (h : p.Inside c I) (hl : p.F.l < c.threshold) :
    p.tests P b T ≤
      (c.C * recConst θ c * decay (sigma θ) T.card * decay (stepRate θ c.K) T.card *
        C (T.card+1)) * (decay (recRate θ) p.F.z *
          p.J.total g (maskSum T (supp p.F.H))) := by
  let U := maskSum T (supp p.F.H)
  have hsize := p.F.grows hi.1
  have he : ∑ i ∈ p.slots, (p.W i).mean P U b ≤
      C U.card * decay (sigma θ) U.card * (c.C * p.J.total g U) := by
    calc
      _ ≤ ∑ i ∈ p.slots, C U.card * decay (sigma θ) U.card * (p.W i).total g U :=
        sum_le_sum (fun i him => ih _ (h.shorter i him) _ (h.valid hi i him))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (h.cover.total hg U)
          (mul_nonneg (hC _) (decay_pos _ _).le)
  have h₁ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg p.F.H.size : (0 : ℝ) ≤ _)
  have h₂ := mul_le_mul (p.F.short_saving hs hi.1 hn hl) (hc hsize) (hC _)
    (mul_nonneg (mul_nonneg (mul_nonneg (recConst_pos _ _).le (decay_pos _ _).le)
      (decay_pos _ _).le) (decay_pos _ _).le)
  apply h₁.trans
  convert mul_le_mul_of_nonneg_right h₂ (mul_nonneg c.pos.le
    (Window.total_nonneg hg p.J U)) using 1 <;> (try unfold U) <;> ring

/-- A small step compared with every unpadded window needs no recursive
    estimate. Here the displacement used for packing is the progression anchor. -/
theorem weighted (hg : ∀ x, 1 ≤ g x) (hs : Stability θ c) (hi : I.valid D T)
    (hp : Progressions θ c D P g b) (h : p.Inside c I)
    (hl : c.threshold ≤ p.F.l) (hd : ∀ i ∈ p.slots, p.F.d ≤ (p.W i).n) :
    p.tests P b T ≤
      (c.C * c.C * weightedConst θ c * decay (sigma θ) T.card) *
        (decay (weightedRate θ) (p.F.group c) * (p.J.move p.F.anchor).weight g) := by
  let U := maskSum T (supp p.F.H)
  have hr := p.F.run.subset (subset_sum hi.1 (supp p.F.H))
  have he : ∑ i ∈ p.slots, (p.W i).mean P U b ≤
      c.C * progCost θ p.F.l U.card * (c.C * (p.J.move p.F.anchor).weight g) := by
    calc
      _ ≤ ∑ i ∈ p.slots, c.C * progCost θ p.F.l U.card *
          ((p.W i).move p.F.anchor).weight g :=
        sum_le_sum (fun i him => hp _ _ (h.valid hi i him) _ (c.le_threshold.trans hl)
          _ _ hr (hd _ him))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((h.cover.move p.F.anchor).weight hg)
          (mul_nonneg c.pos.le (Real.rpow_nonneg (by norm_num) _))
  have h₁ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg p.F.H.size : (0 : ℝ) ≤ _)
  apply h₁.trans
  convert mul_le_mul_of_nonneg_right (p.F.weighted_saving hs hi.1)
    (mul_nonneg (mul_nonneg c.pos.le c.pos.le)
      (Window.weight_nonneg hg (p.J.move p.F.anchor))) using 1 <;> (try unfold U) <;> ring

end Piece
#print axioms progression_case
#print axioms Piece.recursive
#print axioms Piece.weighted
end MaskInduction
