import SumsetModerateChoice
import SumsetModerateClean
import Mathlib.Data.Nat.Log

/-!
# The mean cost lemma for moderate intervals

For every set of pilot parameters and fixed sufficiently large M,
one constant works for all finite weighted posets, both colors, all
profiles in the prescribed range, all masks and all intervals. For
the finite definition of cleanliness the tested scales must contain
the first dyadic scale at least d, and the finite test box must
accommodate windows of length at most (k+h)Md. The theorem uses
only the deterministic clean-site hypotheses. Its left side is the
sum of conditional one-rank probabilities, multiplied by the full
persistent ideal count, as in the mean cost lemma of Section 7.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction PilotTransfer.DefectSystem
noncomputable section
namespace SumsetModerate

variable {T : Finset ℤ} {H : Candidate} {S : DefectSystem} {P : Profile} {Λ : Finset ℕ}
  {I J : Window} {d k M t m r j B : ℕ} {a c : ℤ} {C : ℝ}

/-- The start interval J is contained in I + [-d^42,d^42]. -/
def Near (J I : Window) (d : ℕ) : Prop :=
  ∀ x ∈ J.points, I.l - ((d^42 : ℕ) : ℤ) ≤ x ∧
    x < I.l + I.n + ((d^42 : ℕ) : ℤ)

theorem anchor_location (h : Anchor (supp H) a d k c) (hk : k ≤ d) (hd : 0 < d)
    (hs : ∀ e ∈ supp H, e ≤ ((d^41 : ℕ) : ℤ)) :
    a ≤ c ∧ c ≤ a + 2*((d^41 : ℕ) : ℤ) := by
  obtain ⟨i, hi, e, he, rfl⟩ := h
  have hl := supp_nonneg he
  have hu := hs e he
  have hi' : i*d ≤ d^41 := by
    have hh := Nat.pow_le_pow_right hd (show 2 ≤ 41 by decide)
    rw [sq] at hh
    exact (Nat.mul_le_mul_right _ (hi.le.trans hk)).trans hh
  rw [← Int.natCast_mul]
  omega

private theorem radius (hd : 2 ≤ d) (hj : d ≤ 2^j) : d^42 + 3*d^41 ≤ 2^(100*j) := by
  have hpos : 0 < d := by omega
  have h₁ : d^41 ≤ d^42 := Nat.pow_le_pow_right hpos (by decide)
  have h₂ : 4 ≤ d^2 := Nat.pow_le_pow_left hd 2
  calc
    _ ≤ d^42 * 4 := by omega
    _ ≤ d^42 * d^2 := Nat.mul_le_mul_left _ h₂
    _ = d^44 := (pow_add d 42 2).symm
    _ ≤ d^100 := Nat.pow_le_pow_right hpos (by decide)
    _ ≤ (2^j)^100 := Nat.pow_le_pow_left hj _
    _ = _ := by rw [← pow_mul, Nat.mul_comm j 100]

theorem clean_visible (hclean : S.CleanOn Λ d (I.l+a) I.n P)
    (hi : 0 < I.n) (hn : I.n ≤ d^41) (hnear : Near J I d)
    (hd : 2 ≤ d) (hj : j ∈ Λ) (hb : d ≤ 2^j)
    (hc : a ≤ c ∧ c ≤ a + 2*((d^41 : ℕ) : ℤ)) :
    ∀ z ∈ J.points, Visible S P j (z+c) := by
  intro z hz
  obtain ⟨hl, hu⟩ := hnear _ hz
  have hr := radius hd hb
  have hmem : I.l+a ∈ sites (I.l+a) I.n := mem_sites.mpr ⟨le_rfl, by omega⟩
  refine ⟨I.l+a, ?_, hclean _ hmem _ hj hb⟩
  rw [origins, one_mul, mem_offsets]
  omega

theorem first_scale (hd : 2 ≤ d) :
    d ≤ 2^(Nat.clog 2 d) ∧ 2^(Nat.clog 2 d) ≤ 2*d := by
  have hl := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < d from hd)
  have hp := Nat.clog_pos (by decide : 1 < 2) hd
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  have he := Nat.mul_le_mul_left 2 hl.le
  rw [← pow_succ', show (Nat.clog 2 d).pred + 1 = Nat.clog 2 d from
    Nat.succ_pred_eq_of_pos hp] at he
  exact he

private theorem scale_bound {n : ℕ} (hb : B ≤ 2*d) (hn : 2*n^2 ≤ d) :
    B*n^2 ≤ d^2 :=
  calc
    _ ≤ 2*d*n^2 := Nat.mul_le_mul_right _ hb
    _ = d*(2*n^2) := by ring
    _ ≤ d*d := Nat.mul_le_mul_left _ hn
    _ = _ := (sq d).symm

/-- The fourth-power condition suffices. The prescribed 10^(-10)
exponent is far inside this range. -/
theorem size_power {h : ℕ} (hd : 2 ≤ d)
    (hh : (h : ℝ) ≤ (d : ℝ)^(1/10^10 : ℝ)) : 2*h^2 ≤ d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg h) hh 4
  rw [← Real.rpow_mul_natCast (by positivity)] at hp
  have hp' : (h : ℝ)^4 ≤ d := by
    refine hp.trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd'
      (by norm_num : (1/10^10 : ℝ) * ((4 : ℕ) : ℝ) ≤ 1)
  have he : h^4 ≤ d := by exact_mod_cast hp'
  rcases le_or_gt h 1 with hs | hs
  · have hb : h^2 ≤ 1 := (Nat.pow_le_pow_left hs 2).trans_eq (one_pow _)
    exact (Nat.mul_le_mul_left 2 hb).trans hd
  · have h₂ : 2 ≤ h^2 := hs.trans_le (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))
    exact (Nat.mul_le_mul_right _ h₂).trans (by rw [← pow_add]; exact he)

private theorem pad (hr : 0 < r) (ht : t ≤ M*d) :
    (r : ℝ) + t ≤ (1+(M : ℝ)) * (r * max 1 ((d : ℝ)/r)) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hl := le_mul_of_one_le_right hr'.le (le_max_left (1 : ℝ) ((d : ℝ)/r))
  have hh := (div_le_iff₀ hr').mp (le_max_right (1 : ℝ) ((d : ℝ)/r))
  have he := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg M)
  have ht' : (t : ℝ) ≤ (M : ℝ)*d := by exact_mod_cast ht
  linarith only [hl, ht', he]

def meanFactor (θ : Params) (M : ℕ) (C : ℝ) : ℝ :=
  (1+(M : ℝ)) * θ.c1 * (2 : ℝ)^loss M C

theorem Selection.estimate (hs : Selection S.θ C M (2^j) T H a d k c t m)
    (hc : 0 ≤ C) (hA : 1 ≤ S.A)
    (hp : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p)
    (hm : M ≤ d) (hb : d ≤ 2^j) (hbox : (k+H.size)*(M*d) ≤ 2*S.R+1)
    (hv : ∀ z ∈ J.points, Visible S P j (z+c)) (hr : 0 < J.n) :
    (H.size : ℝ) * ∑ z ∈ J.points, maskProduct P (maskSum T (supp H)) S.b z ≤
      meanFactor S.θ M C * (J.n * max 1 ((d : ℝ)/J.n)) *
        (2 : ℝ)^(-(k : ℝ) - xi S.θ * excess T H k/5) := by
  have hu : t ∈ steps j := by
    rw [mem_steps, Nat.mul_comm 50 j, pow_mul]
    apply hs.upper.trans
    have he : M*d ≤ (2^j)^2 := by rw [sq]; exact Nat.mul_le_mul (hm.trans hb) hb
    exact he.trans (Nat.pow_le_pow_right (by positivity) (by decide))
  have hspan : windowSpan t m ≤ 2*S.R+1 :=
    (Nat.mul_le_mul hs.length hs.upper).trans hbox
  have hwin := full_window J hA hp hs.run hs.positive hs.lower hu hspan hv
  have hcost := hs.cost.price hc hs.run.card
  have h₁ := mul_le_mul_of_nonneg_left hwin (Nat.cast_nonneg H.size)
  have hc₁ := zero_le_one.trans S.θ.c1_min
  have hq := q_pos S.θ
  have h₂ := mul_le_mul_of_nonneg_right (pad hr hs.upper) hc₁
  rw [mul_left_comm] at h₁
  apply h₁.trans
  refine (mul_le_mul h₂ hcost (by positivity) (by positivity)).trans_eq ?_
  unfold meanFactor
  ring

/-- Uniform form of the moderate mean cost estimate. The hypotheses
on Λ and R identify exactly which finite pilot tests are available. -/
theorem mean_cost (θ : Params) (M : ℕ) (hM : 32 ≤ xi θ * M) :
    ∃ L : ℝ, 0 < L ∧
    ∀ (S : DefectSystem), S.θ = θ → 1 ≤ S.A →
    ∀ (P : Profile), (∀ z, θ.p ≤ P z ∧ P z ≤ 1-θ.p) →
    ∀ (T : Finset ℤ) (H : Candidate) (a : ℤ) (d k : ℕ) (I J : Window) (Λ : Finset ℕ),
    Run T k a d → 10*M^2 + 10 ≤ k → k ≤ d → 2*(4*M)^2 ≤ d →
    (H.size : ℝ) ≤ (d : ℝ)^(1/10^10 : ℝ) →
    (∀ e ∈ supp H, e ≤ ((d^41 : ℕ) : ℤ)) →
    Nat.clog 2 d ∈ Λ → (k+H.size)*(M*d) ≤ 2*S.R+1 →
    S.CleanOn Λ d (I.l+a) I.n P → 0 < I.n → I.n ≤ d^41 → Near J I d →
    (H.size : ℝ) * ∑ z ∈ J.points, maskProduct P (maskSum T (supp H)) S.b z ≤
      L * (J.n * max 1 ((d : ℝ)/J.n)) *
        (2 : ℝ)^(-(k : ℝ) - xi θ * excess T H k/5) := by
  obtain ⟨C, hc, hst⟩ := stability θ
  have hc₁ := zero_lt_one.trans_le θ.c1_min
  refine ⟨meanFactor θ M C, by unfold meanFactor; positivity, ?_⟩
  intro S hθ hA P hp T H a d k I J Λ ht hk hkd hM' hh hs hj hbox hclean hi hn hnear
  subst θ
  rcases Nat.eq_zero_or_pos J.n with hr | hr
  · have he : J.points = ∅ := card_eq_zero.mp (J.card_points.trans hr)
    simp [he, hr]
  have hd : 2 ≤ d := by omega
  obtain ⟨hb, hb'⟩ := first_scale hd
  obtain ⟨b, D, l, hrun⟩ := hst H
  obtain ⟨c, t, m, hsel⟩ := select_test hM hk ht hrun (scale_bound hb' hM')
    (scale_bound hb' (size_power hd hh))
  have ha := anchor_location hsel.anchor hkd ht.1 hs
  have hv := clean_visible hclean hi hn hnear hd hj hb ha
  exact hsel.estimate hc hA hp ((M_lt_length hk).le.trans hkd) hb hbox hv hr

#print axioms clean_visible
#print axioms size_power
#print axioms Selection.estimate
#print axioms mean_cost
end SumsetModerate
