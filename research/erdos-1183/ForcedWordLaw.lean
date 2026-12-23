import ForcedWordIncidence
import ForcedWordJoint

/-!
# The conditioned sentinel law

The law is uniform on all symbol words that avoid the strengthened
tests. It simultaneously gives the three tests, exact forced and free
marginals, and the separated product bound for every scale. Multiplicity,
incidence and the dependence of high labels on high roundings are the
only inputs about the finite experiment. The same sample space can be
coupled with an arbitrary law on stage histories via joint.
-/

set_option autoImplicit false
open Finset Real WindowMoment SentinelSwap
open scoped Classical
noncomputable section

namespace ForcedWord

variable {L V G D Y : Type} {c : Config} {N m : ℕ} {C p t : ℝ}
  {slow : ℕ → L} {v : ℕ → V} {cl : ℕ → V → D}

/-- Exponential overhead, with κ = slope / 2 and C_p = 1+1/p. -/
def overhead (c : Config) (p : ℝ) (m l : ℕ) : ℝ :=
  exp ((1 + 1/p) * l * exp (-(slope c p / 2) * (m:ℝ) ^ (8/10:ℝ)))

theorem overhead_pos (c : Config) (p : ℝ) (m l : ℕ) : 0 < overhead c p m l :=
  exp_pos _

theorem overhead_mono (c : Config) {i j : ℕ} (hp : 0 < p) (h : i ≤ j) :
    overhead c p m i ≤ overhead c p m j :=
  exp_monotone (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity)) (exp_pos _).le)

/-- Separation at all dyadic scales on the same law. -/
structure Calibrated (c : Config) (p : ℝ) (cl : ℕ → V → D)
    (ν : Law Y) (ξ : Y → V → Option Bool) : Prop where
  signed : ∀ u b, ν.prob (fun y => ξ y u = some b) = p
  free : ∀ u, ν.prob (fun y => ξ y u = none) = 1 - 2*p
  projection : ∀ m ≥ c.start, ∀ T : Finset V, Set.InjOn (cl m) T →
    ∀ f : V → Option Bool → ℝ, (∀ u ∈ T, ∀ z, 0 ≤ f u z) →
      ν.expect (fun y => ∏ u ∈ T, f u (ξ y u)) ≤
        overhead c p m T.card * ∏ u ∈ T, ν.expect (fun y => f u (ξ y u))

theorem free_prob {ν : Law Y} {ξ : Y → V → Option Bool}
    (h : ∀ u b, ν.prob (fun y => ξ y u = some b) = p) (u : V) :
    ν.prob (fun y => ξ y u = none) = 1 - 2*p := by
  have he : (fun y => ind (fun y => ξ y u = none) y +
      ind (fun y => ξ y u = some true) y + ind (fun y => ξ y u = some false) y) =
      fun _ : Y => (1:ℝ) := by
    funext y
    cases hξ : ξ y u with
    | none => simp [ind, hξ]
    | some b => cases b <;> simp [ind, hξ]
  have hm := congrArg ν.expect he
  simp only [Law.add, Law.const] at hm
  unfold Law.prob at h ⊢
  linarith [h u true, h u false]

theorem prob_uniform (B : Finset Y) (hB : B.Nonempty) (P : Y → Prop) :
    (Law.uniform B hB).prob P = prob B P := by
  rw [Law.prob, Law.expect_uniform]
  unfold ind
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, prob_eq]

open Mixture
variable [Fintype V] [Fintype G] [AddGroup G]

/-- Effects on the enlarged labels before repeating them at their sites. -/
def symbols (σ : G) (w : Word V G) (u : V) : Option Bool := decode σ (w u)

/-- A single law both avoids every test and has the required marginals
and projection. The chosen σ is the step in every adjacent pair. -/
theorem law_exists (R : Prepared c C (rate G) t) (late : Late c (rate G))
    (hv : Multiplicity c N v) (hc : Counts c N slow v C (rate G))
    (hcl : Classes c N v cl) {σ : G} (hσ : σ ≠ 0) :
    ∃ ν : Law (Word V G),
      Supports c N slow (rate G) ν (effects σ v) ∧
      Calibrated c (rate G) cl ν (symbols σ) := by
  let S := Record.system (V := V) (rate G) σ
  let F := family c N slow v
  let B := S.avoiding F
  obtain ⟨hne,hu,hsep⟩ := System.calibration_collection (L := S) F (w := weight C (rate G))
    (c := cs (rate G)) (τ := τ (rate G))
    (fun _ h => hypotheses R late hv hc h σ)
    (fun a _ w t => a.symmetric (rate G) σ w t)
  let ν : Law (Word V G) := Law.uniform B hne
  have hs : ∀ u b, ν.prob (fun w => symbols σ w u = some b) = rate G := by
    intro u b
    have he : (fun w : Word V G => symbols σ w u = some b) =
        fun w => w u = encode σ b := by
      funext w
      exact propext (decode_some hσ _ b)
    unfold ν
    rw [he, prob_uniform]
    exact hu u _
  refine ⟨ν, ?_, hs, free_prob hs, ?_⟩
  · intro w hw
    exact tests_of_avoids hσ (mem_filter.mp hw).2
  · intro m hm T hT f hf
    let W := slope c (rate G) * (m:ℝ) ^ (8/10:ℝ)
    have hW : 0 ≤ W := mul_nonneg R.slope_pos.le (Real.rpow_nonneg (Nat.cast_nonneg m) _)
    have hw : ∀ a ∈ F, ∀ u ∈ S.supp a, ∀ z ∈ S.supp a, cl m u ≠ cl m z → W ≤ weight C (rate G) a :=
      fun _ ha _ h₁ _ h₂ h₃ => crossing R hv hcl hm ha h₁ h₂ h₃
    have hh := hsep (cl m) W hW hw T hT (fun u g => f u (decode σ g))
      (fun u hu g => hf u hu (decode σ g))
    have he : overhead c (rate G) m T.card =
        exp ((1 + Fintype.card G) * T.card * exp (-W / 2)) := by
      unfold overhead
      rw [show (1:ℝ)/rate G = Fintype.card G by simp [rate]]
      unfold W
      congr 3
      ring
    rw [he]
    simp only [ν, Law.expect_uniform]
    exact hh

#print axioms free_prob
#print axioms law_exists

end ForcedWord
