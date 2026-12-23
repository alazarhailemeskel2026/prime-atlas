import WindowMomentFiber
import WindowMomentClasses

/-!
# Sentinel erasures with repeated starts

A scalar mask can zero out nonregular words. A word dropped before the
sentinel integration receives only the deterministic cap 2^k. In any
other regular word each repeated label costs one factor of ρ⁻¹, where
2ρ is a lower bound on the single-site conditional means. All sites of
these words remain in the product of means.

Only the law on *distinct* classes is an input, with one overhead B for
the list. The proof first bounds deleted factors by two and integrates
all surviving occurrences together. A second comparison restores all
deleted means. No independence of the original occurrences is assumed.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

namespace Sentinel

variable {Ω H V P : Type} {t : ℕ} [Fintype P]

/-- Remove all sites of a dropped word and the marks of any other word. -/
def cut (c : Fin t → P → V) (keep : Fin t → Prop) (i : Fin t) : Finset P :=
  if keep i then marks c i else univ

/-- The result of integration for one word, without a start mask. -/
def projected (c : Fin t → P → V) (keep : Fin t → Prop) (ρ : ℝ)
    (g : Fin t × P → Ω → ℝ) (i : Fin t) (w : Ω) : ℝ :=
  if keep i then ρ⁻¹ ^ (marks c i).card * ∏ p, g (i, p) w
  else 2 ^ Fintype.card P

/-- Cap each deleted sentinel by two. -/
theorem cap [DecidableEq P] (R : Finset P) (f : P → ℝ) (hn : ∀ p, 0 ≤ f p) (hu : ∀ p, f p ≤ 2) :
    (∏ p, f p) ≤ (∏ p ∈ univ \ R, f p) * 2 ^ R.card := by
  have he := prod_sdiff (subset_univ R) (f := f)
  rw [← he]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => hn _)
  simpa only [prod_const] using prod_le_prod (s := R) (fun p _ => hn p) (fun p _ => hu p)

/-- Restoring all means costs at most ρ⁻¹ per deletion. -/
theorem restore [DecidableEq P] (R : Finset P) (g : P → ℝ) {ρ : ℝ} (hp : 0 < ρ)
    (hg : ∀ p, 2 * ρ ≤ g p) :
    (∏ p ∈ univ \ R, g p) * 2 ^ R.card ≤ ρ⁻¹ ^ R.card * ∏ p, g p := by
  have hh : (2 : ℝ) ^ R.card ≤ ρ⁻¹ ^ R.card * ∏ p ∈ R, g p := by
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos hp _), ← mul_pow, mul_comm ρ]
    simpa only [prod_const] using prod_le_prod (s := R)
      (fun _ _ => by positivity : ∀ p ∈ R, 0 ≤ 2 * ρ) (fun p _ => hg p)
  have hn : 0 ≤ ∏ p ∈ univ \ R, g p :=
    prod_nonneg fun p _ => le_trans (by positivity) (hg p)
  refine (mul_le_mul_of_nonneg_left hh hn).trans_eq ?_
  rw [← prod_sdiff (subset_univ R) (f := g), mul_left_comm]

/-- Uniform estimate for every set of distinct upper sentinel classes
in this list. The right hand side is written using the original means. -/
def DistinctLaw (μ : Law Ω) (h : Ω → H) (c : Fin t → P → V)
    (f g : Fin t × P → Ω → ℝ) (B : ℝ) : Prop :=
  ∀ T : Finset (Fin t × P), T.card ≤ t * Fintype.card P →
    Set.InjOn (fun z : Fin t × P => c z.1 z.2) T →
    μ.GivenLE h (fun w => ∏ z ∈ T, f z w) (fun w => B * ∏ z ∈ T, g z w)

variable {μ : Law Ω} {h : Ω → H} {c : Fin t → P → V}
  {f g : Fin t × P → Ω → ℝ} {B ρ : ℝ}

/-- Project every word of the list, including words with repeated
origins. Setting a scalar mask to zero suppresses the contribution
of that start on both sides. -/
theorem DistinctLaw.erase (hc : DistinctLaw μ h c f g B)
    (keep : Fin t → Prop) (a : Fin t → ℝ)
    (hB : 0 ≤ B) (hp : 0 < ρ) (ha : ∀ i, 0 ≤ a i)
    (hsep : ∀ i, keep i → Function.Injective (c i))
    (hf : ∀ w ∈ μ.support, ∀ z, 0 ≤ f z w ∧ f z w ≤ 2)
    (hg : ∀ w ∈ μ.support, ∀ z, 2 * ρ ≤ g z w) :
    μ.GivenLE h (fun w => ∏ i, (∏ p, f (i, p) w) * a i)
      (fun w => B * ∏ i, projected c keep ρ g i w * a i) := by
  let U := fun i => univ \ cut c keep i
  let A : Fin t → ℝ := fun i => 2 ^ (cut c keep i).card * a i
  have hn : ∀ i, 0 ≤ A i := fun i => mul_nonneg (by positivity) (ha i)
  have hsub : ∀ i, ∀ p ∈ U i, keep i ∧ p ∉ marks c i := by
    intro i p hpi
    have hne := (mem_sdiff.mp hpi).2
    by_cases hk : keep i
    · exact ⟨hk, by simpa only [cut, if_pos hk] using hne⟩
    · simp [cut, hk] at hne
  have hinj : Set.InjOn (fun z : Fin t × P => c z.1 z.2) (sites U) :=
    sites_injective
      (fun i _ hi _ _ he => hsep i (hsub i _ hi).1 he)
      (fun i p hpi => (hsub i p hpi).2)
  have hs := (hc (sites U) (sites_card _) hinj).mul_const (prod_nonneg
    (s := univ) (fun i _ => hn i))
  refine Law.GivenLE.trans ?_ (hs.trans ?_)
  · apply Law.GivenLE.of_le
    intro w hw
    rw [sites_prod, ← prod_mul_distrib]
    apply prod_le_prod
    · exact fun i _ => mul_nonneg (prod_nonneg fun p _ => (hf w hw (i, p)).1) (ha i)
    · intro i _
      change _ ≤ (∏ p ∈ U i, f (i, p) w) * (2 ^ (cut c keep i).card * a i)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (cap (cut c keep i) (fun p => f (i, p) w)
          (fun p => (hf w hw (i, p)).1) (fun p => (hf w hw (i, p)).2)) (ha i)
  · apply Law.GivenLE.of_le
    intro w hw
    rw [sites_prod, mul_assoc B, ← prod_mul_distrib]
    apply mul_le_mul_of_nonneg_left _ hB
    apply prod_le_prod
    · exact fun i _ => mul_nonneg
        (prod_nonneg fun p _ => le_trans (by positivity) (hg w hw (i, p))) (hn i)
    · intro i _
      change (∏ p ∈ U i, g (i, p) w) * (2 ^ (cut c keep i).card * a i) ≤ _
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (ha i)
      by_cases hk : keep i
      · simp only [U, cut, projected, if_pos hk]
        exact restore _ (fun p => g (i, p) w) hp (fun p => hg w hw (i, p))
      · simp [U, cut, projected, hk]

#print axioms cap
#print axioms restore
#print axioms DistinctLaw.erase

end Sentinel
end WindowMoment
