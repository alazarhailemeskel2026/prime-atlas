import SumsetModeratePiece
import SumsetModerateShort
import MaskInductionProducts
import MaskInductionCharges

/-!
# Common hypotheses for counting the levels of a fixed candidate

The constants for the mean and exposure estimates are uniform.
A setting fixes the profile, mask, interval and successful observation,
then an arbitrary candidate fitted to those signs. It carries only
the active ideal bound and simultaneous event, in addition to the
clean data and explicit lower bounds on the step and run length.
This module applies the two estimates to every active induced factor.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction WeightedLevel LevelProduct
open scoped Classical
noncomputable section
namespace SumsetModerate

/-- All choices here precede the mask, window and sample. -/
structure Constants (θ : Params) where
  K : ℕ
  N : ℕ
  C : ℝ
  L : ℝ
  M : ℕ
  κ : ℝ
  r : ℕ
  Cpos : 0 < C
  Lpos : 0 < L
  κpos : 0 < κ
  rpos : 0 < r
  small : κ ≤ xi θ / 10^14
  cutoff : 800 ≤ κ*Real.sqrt r
  separated : 2*κ*N ≤ 1
  iso : IsolatedEstimate θ K C
  sep : SeparatedEstimate θ N C
  mean : ∀ S : DefectSystem, S.θ = θ → ∀ P T I a d k H,
    Reference S P T I a d k M H → MeanBound S P T I d k H L

structure Setting where
  S : DefectSystem
  p : Constants S.θ
  P : Profile
  I : Window
  T : Finset ℤ
  a : ℤ
  d : ℕ
  k : ℕ
  w : Signs
  H : Candidate
  enough : 1 ≤ S.A
  bounds : InBounds S.θ P
  run : Run T k a d
  length : 10*p.M^2+10 ≤ k
  large : 100000000 ≤ k
  exposure : 2*p.K ≤ k ∧ p.N ≤ k
  reach : 1 ≤ p.κ*k
  mask : (T.card : ℝ) ≤ (d : ℝ)^(2/10^10 : ℝ)
  scale : 2*(4*p.M)^2 ≤ d
  power : (10 : ℝ)^14 ≤ (d : ℝ)^(0.01 : ℝ)
  box : d^100 ≤ S.R
  long : d < I.n
  clean : ∃ Λ, Nat.clog 2 d ∈ Λ ∧ S.CleanOn Λ d (I.l+a) I.n P
  price : (d : ℝ)^(-0.001 : ℝ) ≤ progCost S.θ k T.card
  event : Simultaneous P T S.b w I a d
  fits : H.Admissible I.l I.n (masked T S.b w)
  local_cap : ∀ t ≤ Fintype.card H.carrier,
    (J (U H.carrier t) : ℝ) ≤ (d : ℝ)^(1/10^10 : ℝ)

namespace Setting
variable (s : Setting)

def cost := progCost s.S.θ s.k s.T.card

theorem cost_pos : 0 < s.cost := by unfold cost progCost; positivity

theorem dpos : 0 < s.d := s.run.1

theorem kpos : 0 < s.k := by have := s.large; omega

theorem di : 1 ≤ (s.d : ℝ) := by exact_mod_cast s.dpos

theorem kd : s.k ≤ s.d := by
  apply (Nat.cast_le (α := ℝ)).mp
  apply ((Nat.cast_le.mpr s.run.card).trans s.mask).trans
  simpa using Real.rpow_le_rpow_of_exponent_le s.di
    (by norm_num : (2/10^10 : ℝ) ≤ 1)

theorem box_span {F : Candidate} (h : SupportCap F s.d) :
    (s.k+F.size)*(s.p.M*s.d) ≤ 2*s.S.R+1 := by
  have hf : F.size ≤ s.d := by
    apply (Nat.cast_le (α := ℝ)).mp
    apply h.size.trans
    simpa using Real.rpow_le_rpow_of_exponent_le s.di
      (by norm_num : (1/10^10 : ℝ) ≤ 1)
  have hm := (M_lt_length s.length).le.trans s.kd
  have hh := Nat.mul_le_mul (Nat.add_le_add s.kd hf) (Nat.mul_le_mul_right s.d hm)
  have hp := (Nat.pow_le_pow_right s.dpos (by decide : 3 ≤ 100)).trans s.box
  apply hh.trans
  rw [show (s.d+s.d)*(s.d*s.d)=2*s.d^3 by ring]
  omega

theorem short_bound {W : Window} (hw : Near W s.I s.d) (hl : W.n ≤ s.d) :
    W.mean s.P s.T s.S.b ≤ (2*s.p.C*s.S.θ.c1)*s.cost*s.d := by
  obtain ⟨Λ,hΛ,hc⟩ := s.clean
  have hb := (Nat.pow_le_pow_right s.dpos (by decide : 2 ≤ 100)).trans s.box
  rw [sq] at hb
  have hh := (Nat.mul_le_mul_right s.d s.kd).trans hb
  exact short_window s.p.iso s.p.sep s.p.Cpos.le s.bounds s.enough s.run
    s.exposure.1 s.exposure.2 s.kpos s.event.scale hl hw (s.dpos.trans s.long)
    s.event.length hΛ (by omega) hc

theorem mean_bound {F : Candidate} (h : SupportCap F s.d) :
    MeanBound s.S s.P s.T s.I s.d s.k F s.p.L :=
  s.p.mean s.S rfl _ _ _ _ _ _ _
    ⟨s.enough, s.bounds, s.run, s.length, s.kd, s.scale, h, s.box_span h, s.clean,
      s.dpos.trans s.long, s.event.length⟩

variable {s} {B R F Q : Finset s.H.carrier}
  {D : Finset (Finset s.H.carrier)} {t : ℕ}

theorem active_cap (ht : t ≤ Fintype.card s.H.carrier) (hf : F ⊆ U s.H.carrier t) :
    SupportCap (persistent s.H F) s.d := by
  refine ⟨(Nat.cast_le.mpr (J_mono hf)).trans (s.local_cap t ht), ?_⟩
  rw [supp_persistent]
  intro x hx
  have hh := (WeightedPoset.mass_mono s.H.weight (subset_univ F)).trans
    ((mass_lt_length s.fits).le.trans s.event.length)
  exact (supportZ_range hx).2.trans (Int.ofNat_le.mpr hh)

theorem chosen_cap (h : Chosen s.H B R F Q D) : SupportCap (persistent s.H F) s.d := by
  obtain ⟨I,hi⟩ := h.nonempty
  exact active_cap I.card_le_univ (h.active _ hi)

theorem moving_fits (h : Chosen s.H B R F Q D) :
    (moving s.H B Q).Admissible s.I.l s.I.n
      (masked (maskSum s.T (supp (persistent s.H F))) s.S.b s.w) := by
  rw [supp_persistent]
  intro K hk
  have hi := h.product.assemble (local_empty F) (spread_local hk)
  obtain ⟨hl, hu, _⟩ := s.fits _ (mem_interval.mp hi).1
  have he := h.product.fill_rank (local_empty F) (spread_local hk) s.H.weight s.H.shift
  rw [spread_mass, show WeightedPoset.mass s.H.weight ∅ = 0 by simp [WeightedPoset.mass],
    Nat.cast_zero, add_zero] at he
  change s.H.rank _ = (moving s.H B Q).rank K at he
  rw [he] at hl hu
  exact ⟨hl,hu,h.available s.fits _ hk⟩

theorem projected_product (h : Chosen s.H B R F Q D)
    {G : Grid} (hg : G.base = fullWindow (moving s.H B Q)) (hr : G.pad ≤ G.limit)
    (hl : (s.d : ℝ)^(0.09 : ℝ) ≤ G.pad) (hu : G.limit ≤ s.d^2)
    (ha : ∀ J ∈ D, activeMass (moving s.H B Q) (piece Q J) ≤ G.step) :
    Projected s.P s.T s.S.b s.w s.I s.a s.d (persistent s.H F)
      (moving s.H B Q) G (projected Q D) := by
  refine ⟨s.event, chosen_cap h, moving_fits h, hg, hr, hl, hu, h.projected_ideals, ?_⟩
  intro K hk
  obtain ⟨J,hj,rfl⟩ := projected_mem (H := s.H) (Q := Q) hk
  exact ha J hj

end Setting

#print axioms Setting.short_bound
#print axioms Setting.mean_bound
#print axioms Setting.active_cap
#print axioms Setting.projected_product
end SumsetModerate
