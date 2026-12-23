import WindowMomentSentinel
import PredictableSigns
import SentinelSwapProjection

/-!
# Applying the finite signing and sentinel laws to the window

For a signing stage the incoming history chooses the eligible tests,
the allowed configurations and the signing plan. The local gain bound
is an estimate for the mean on those allowed configurations. Eligibility
may change across histories, and the decision function can depend on
the current draw. The proof passes to the actual subset of tested sites
only after restricting to a history.

For the sentinels, the distinct-label comparison follows from
SentinelSwap.System.Hyp.projection and a uniform conditional draw from
the admissible words. The single-symbol factors and the identifications
of their means are inputs. The coefficient uses the maximum number of
occurrences in the list, independent of the erasure pattern.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

variable {Ω H V I Q : Type} {μ : Law Ω} {h : Ω → H}

/-- Distinct classes give distinct sites and separation on the image. -/
private theorem reindex {U : Finset I} {idx : I → V} {q : V → Q}
    (hi : Set.InjOn (fun i => q (idx i)) U) :
    Set.InjOn idx U ∧ Set.InjOn q (U.image idx) := by
  constructor
  · intro i h₁ j h₂ he
    exact hi h₁ h₂ (congrArg q he)
  · intro v hv v' hv' he
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hv
    obtain ⟨j, hj', rfl⟩ := mem_image.mp hv'
    exact congrArg idx (hi hi' hj' he)

section Signing
open PredictableSigns

/-- A one-stage bound for the retained positions U. The hypothesis on
the mean uses the same test statistic as PredictableSigns.plan_law.
The class map q may be the identity in the unrestricted estimate. -/
theorem stage_from_mean
    (sample : Ω → Config V) (A : H → Finset (Config V))
    (ha : ∀ u, (A u).Nonempty)
    (hsample : μ.Follows h sample (fun u => Law.uniform (A u) (ha u)))
    (active : H → I → Prop) (idx : H → I → V) (q : H → V → Q)
    (g : H → Decision V) (a : H → V → ℝ) (f : I → Ω → ℝ)
    (U : Finset I) {n : ℕ} {D : ℝ} (hU : U.card ≤ n)
    (hc : ∀ u, Set.InjOn (fun z => q u (idx u z)) (U.filter (active u)))
    (hf : ∀ w ∈ μ.support, ∀ z ∈ U,
      f z w = if active (h w) z then
        1 + a (h w) (idx (h w) z) * Z (g (h w)) (idx (h w) z) (sample w)
        else 1)
    (hm : ∀ u, ∀ T : Finset V, T.card ≤ n → Set.InjOn (q u) T →
      mean (A u) (gain (g u) (a u) T) ≤ D) :
    μ.GivenLE h (fun w => ∏ z ∈ U, f z w) (fun _ => D) := by
  let S := fun u => (U.filter (active u)).image (idx u)
  refine hsample.given (fun u => gain (g u) (a u) (S u)) ?_
    (fun _ _ _ _ _ => rfl) ?_
  · intro w hw
    apply le_of_eq
    simp only [gain, S, prod_image (reindex (hc (h w))).1, prod_filter]
    exact prod_congr rfl (hf w hw)
  · intro w _
    simp only [Law.expect_uniform]
    have hl : (S (h w)).card ≤ n :=
      card_image_le.trans ((card_filter_le _ _).trans hU)
    exact hm (h w) _ hl (reindex (hc (h w))).2

end Signing

namespace Sentinel
open SentinelSwap
variable {P G E : Type} [Fintype P] [Fintype V] [Fintype G] [AddGroup G]
  {t : ℕ} {L : System V G E} {F : Finset E} {weight : E → ℝ}
  {c τ W : ℝ} {f g : Fin t × P → Ω → ℝ}

/-- A site changes its stage sign for exactly one sentinel symbol.
The Boolean records whether the original sign agrees with the target. -/
def response (q : ℝ) (agree : Bool) (flip a : G) : ℝ :=
  if a = flip then (if agree then 2 * q else 2 * (1 - q))
  else (if agree then 2 * (1 - q) else 2 * q)

omit [Fintype G] [AddGroup G] in
theorem response_bounds {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (agree : Bool) (flip a : G) :
    0 ≤ response q agree flip a ∧ response q agree flip a ≤ 2 := by
  unfold response
  split <;> split <;> constructor <;> linarith

/-- Effective disagreement probability after sentinel forcing and
the final independent sign draw. -/
def mixture (p q : ℝ) : ℝ := p + q - 2 * p * q

theorem mixture_bounds {p q : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    (hq : 0 < q) (hq' : q < 1 / 2) :
    0 < mixture p q ∧ mixture p q < 1 / 2 := by
  unfold mixture
  have hf : 0 < 1 - 2 * q := by linarith
  constructor
  · linarith [mul_pos hp hf]
  · linarith [mul_pos (sub_pos.mpr hp') hf]

theorem mean_response (hs : L.Symmetric F) (hA : (L.good F).Nonempty)
    (v : V) (q : ℝ) (agree : Bool) (flip : G) :
    mean (L.good F) (fun y => response q agree flip (y v)) =
      1 + (if agree then (1 : ℝ) else -1) *
        (1 - 2 * mixture (1 / (Fintype.card G : ℝ)) q) := by
  let r := if agree then 2 * (1 - q) else 2 * q
  have hf (a : G) : response q agree flip a = r + if a = flip then 2 - 2 * r else 0 := by
    cases agree <;> by_cases he : a = flip <;> simp [r, response, he] <;> ring
  rw [mean_site]
  simp_rw [L.uniform F hs hA, hf]
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hn : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  cases agree <;> simp [r, mixture] <;> field_simp <;> ring

theorem projected_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1 / 2) (agree : Bool) :
    2 * ρ ≤ 1 + (if agree then (1 : ℝ) else -1) * (1 - 2 * ρ) ∧
      1 + (if agree then (1 : ℝ) else -1) * (1 - 2 * ρ) ≤ 2 := by
  split <;> constructor <;> linarith

/-- The number of distinct sentinel sites can be smaller than the
full list size. The loss is paid only once per ordered list. -/
theorem of_sentinel_system (hl : L.Hyp F weight c τ) (hs : L.Symmetric F)
    (q : V → Q) (hw : 0 ≤ W) (hc : L.Crossing F weight W q)
    (sample : Ω → Word V G)
    (hsample : μ.Follows h sample
      (fun _ => Law.uniform (L.good F) (hl.good_nonempty F Subset.rfl)))
    (idx : Fin t × P → V) (score : H → V → G → ℝ)
    (hn : ∀ u i a, 0 ≤ score u i a)
    (hf : ∀ w ∈ μ.support, ∀ z, f z w = score (h w) (idx z) (sample w (idx z)))
    (hg : ∀ w ∈ μ.support, ∀ z,
      g z w = mean (L.good F) (fun y => score (h w) (idx z) (y (idx z)))) :
    DistinctLaw μ h (fun i p => q (idx (i, p))) f g
      (Real.exp ((1 + Fintype.card G) * ((t * Fintype.card P : ℕ) : ℝ) *
        Real.exp (-W / 2))) := by
  intro T hT hi
  have hinj : Set.InjOn (fun z => q (idx z)) T := hi
  obtain ⟨hz, hq⟩ := reindex hinj
  refine hsample.given (fun u y => ∏ v ∈ T.image idx, score u v (y v)) ?_ ?_ ?_
  · intro w hw'
    apply le_of_eq
    simp only [prod_image hz]
    exact prod_congr rfl fun z _ => hf w hw' z
  · intro w hw' w' hw'' he
    dsimp only
    congr 1
    apply prod_congr rfl
    intro z _
    rw [hg w' hw'' z, hg w hw' z, he]
  · intro w hw'
    have key := hl.projection hs q hw hc _ hq (score (h w)) (fun i _ => hn (h w) i)
    rw [prod_image (f := fun v => mean (L.good F) (fun y => score (h w) v (y v))) hz] at key
    have hmeans : (∏ z ∈ T, g z w) =
        ∏ z ∈ T, mean (L.good F) (fun y => score (h w) (idx z) (y (idx z))) :=
      prod_congr rfl fun z _ => hg w hw' z
    simp only [Law.expect_uniform, hmeans]
    refine key.trans ?_
    apply mul_le_mul_of_nonneg_right
    · apply Real.exp_monotone
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Nat.cast_le.mpr (card_image_le.trans hT)
    · exact prod_nonneg fun z _ => mean_nonneg _ fun _ => hn _ _ _

#print axioms stage_from_mean
#print axioms mean_response
#print axioms of_sentinel_system

end Sentinel
end WindowMoment
