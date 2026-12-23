import SumsetModerateHeavy
import SumsetModerateLongRun
import SumsetModerateGiantCost

/-!
# A large persistent weight

This is the deterministic large-weight estimate of Section 7.
The support run may be any longest run. The choices of M and K
precede all masks and weighted posets. Every sufficiently heavy
atom forces one of the two stated savings relative to the original
progression cost. In the second branch both the reduced step and
the first generator are controlled. No distributional input is used.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
noncomputable section
namespace SumsetModerate

variable {T : Finset ℤ} {H : Candidate} {a b : ℤ} {θ : Params}
    {d D k l M L s z : ℕ} {C : ℝ}

private theorem small_count (hL : 0 < L) (hs : (s : ℝ) ≤ (L : ℝ)^(0.0005 : ℝ)) :
    s^25 ≤ L := by
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg s) hs 25
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rw [← Real.rpow_mul_natCast (by positivity)] at hp
  have h := hp.trans (Real.rpow_le_rpow_of_exponent_le hl
    (by norm_num : (0.0005 : ℝ) * ((25 : ℕ) : ℝ) ≤ 1))
  rw [Real.rpow_one] at h
  exact_mod_cast h

theorem heavy_separation (hd : 0 < d) (hL : d^25 ≤ L) (hk : 2 ≤ k)
    (hm : M ≤ k) (hks : k ≤ s) (hs : (s : ℝ) ≤ (L : ℝ)^(0.0005 : ℝ))
    (hz : (z : ℝ) ≤ (L : ℝ)^(0.0005 : ℝ)) :
    k*d < L ∧ 2*(s*z*(M*d)) < L := by
  let x := max s (max z d)
  have h₁ : s ≤ x := le_max_left _ _
  have h₂ : z ≤ x := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : d ≤ x := (le_max_right _ _).trans (le_max_right _ _)
  have h₄ := hks.trans h₁
  have hx : 1 < x := hk.trans h₄
  have hL' := (pow_pos hd 25).trans_le hL
  have hs' := small_count hL' hs
  have hz' := small_count hL' hz
  have hx' : x^25 ≤ L := by
    have h : x = s ∨ x = z ∨ x = d := by unfold x; omega
    rcases h with h | h | h <;> rw [h] <;> assumption
  constructor
  · apply lt_of_le_of_lt (Nat.mul_le_mul h₄ h₃)
    rw [← sq]
    exact (Nat.pow_lt_pow_right hx (by decide : 2 < 25)).trans_le hx'
  · have hmul := Nat.mul_le_mul hx
      (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (Nat.mul_le_mul (hm.trans h₄) h₃))
    apply hmul.trans_lt
    exact (show x*(x*x*(x*x)) = x^5 by ring).trans_lt
      ((Nat.pow_lt_pow_right hx (by decide : 5 < 25)).trans_le hx')

/-- The original progression is kept in the first case. In the
other case the indicated longer run starts at an anchored sum. -/
def Giant (θ : Params) (M : ℕ) (T : Finset ℤ) (H : Candidate)
    (a : ℤ) (d k D l : ℕ) : Prop :=
  let W := maskSum T (supp H)
  (Keep M l T.card W.card ∧
    (H.size : ℝ)*progCost θ k W.card ≤ progCost θ k T.card *
      (2 : ℝ)^(-rho θ*((k : ℝ)+(supp H).card)/10)) ∨
  (¬Keep M l T.card W.card ∧ D ≤ M*d ∧
    ∃ c t m, Anchor (supp H) a d k c ∧ Run W m c t ∧ k ≤ m ∧ t ≤ d ∧
      (H.size : ℝ)*progCost θ m W.card ≤ progCost θ k T.card *
        (2 : ℝ)^(-rho θ*((k : ℝ)+deficit H)/20))

theorem giant_of_stable (hM : 32 ≤ rho θ*M) (hc : 0 ≤ C)
    (hk : 10*M^2 + 10 ≤ k) (hK : 20*loss M C ≤ rho θ*k)
    (ht : Run T k a d) (hst : StableRun θ C H b D l)
    (hL : d^25 ≤ L) (hs : (T.card : ℝ) ≤ (L : ℝ)^(0.0005 : ℝ))
    (hz : ((supp H).card : ℝ) ≤ (L : ℝ)^(0.0005 : ℝ))
    (hp : ∃ p, L ≤ H.weight p) :
    Giant θ M T H a d k D l := by
  have hk' : 0 < k := by omega
  have hm := (M_lt_length hk).le
  obtain ⟨hshort, hwide⟩ := heavy_separation ht.1 hL (by omega) hm ht.card hs hz
  obtain ⟨p, hp⟩ := hp
  obtain ⟨y, hf⟩ := atom_pair H p
  have h₁ := pair_growth ht hf (hshort.trans_le hp)
  have h₂ := growth_support ht hk' H
  by_cases h : Keep M l T.card (maskSum T (supp H)).card
  · exact .inl ⟨h, giant_keep hM hk' hK hst h₁ h₂ h⟩
  · refine .inr ⟨h, ?_⟩
    unfold Keep at h
    push_neg at h
    obtain ⟨g, u, v, r⟩ := reduced_exists ht.1 hst.run.1
    have hmp : 0 < M := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, mul_zero] at hM
      norm_num at hM
    obtain ⟨hD, c, t, m, ha, hr, hm', ht', hlen⟩ :=
      anchored_long r ht hst.run (supp_zero H) hmp hk h.1 h.2
    have hh := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left
      (T.card*(supp H).card) hD)).trans_lt (hwide.trans_le hp)
    have hg := heavy_gap ht hk' hst.run hst.pos hf (hshort.trans_le hp) hh
    exact ⟨hD, c, t, m, ha, hr, hm', ht', giant_change hc hK hst h₂ hg hlen⟩

/-- Uniform giant-weight estimate. It applies to every longest
support progression, including when the longest step is not unique. -/
theorem giant (θ : Params) (M : ℕ) (hM : 32 ≤ rho θ*M) :
    ∃ K : ℕ, ∀ (T : Finset ℤ) (H : Candidate) (a b : ℤ) (k l d D L : ℕ),
      K ≤ k → Run T k a d → Run (supp H) l b D →
      (∀ n, HasRun (supp H) n → n ≤ l) →
      d^25 ≤ L → (T.card : ℝ) ≤ (L : ℝ)^(0.0005 : ℝ) →
      ((supp H).card : ℝ) ≤ (L : ℝ)^(0.0005 : ℝ) →
      (∃ p, L ≤ H.weight p) → Giant θ M T H a d k D l := by
  obtain ⟨C, hc, hst⟩ := stability θ
  obtain ⟨K, hk, hK⟩ := threshold θ M C
  refine ⟨K, ?_⟩
  intro T H a b k l d D L hk' ht hr hlong hL hs hz hp
  obtain ⟨b', D', l', hr'⟩ := hst H
  have eq : l' = l := le_antisymm (hlong _ ⟨b', D', hr'.run⟩)
    (hr'.longest _ ⟨b, D, hr⟩)
  subst l'
  have hstable : StableRun θ C H b D l := ⟨hr'.pos, hr, hlong, hr'.bound⟩
  exact giant_of_stable hM hc (hk.trans hk') (hK k hk') ht hstable hL hs hz hp

#print axioms heavy_separation
#print axioms giant_of_stable
#print axioms giant
end SumsetModerate
