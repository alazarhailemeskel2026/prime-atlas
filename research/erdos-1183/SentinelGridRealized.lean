import SentinelGridStatement
import SentinelGridMatrix
import GeoLabelProjectedLetter

/-!
# Frequency selection for the realized slow labels

Use the finite alphabet of slow letters in the experiment, including
its extra endpoint. At an upper projection, equality of fibers is
equality of the retained matrix, geometric and dyadic coordinates.
Their low-coordinate covers bound all possible completions. Applying
the grid construction to the same records used for the initial markers
leaves their through-one-letter bound as an input.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelGrid
open Finset Filter Real RealizedLabels
open LocalDeletion.Marker.Data
open scoped Classical

variable {σ γ : Type} (S : GeoLabel.Schedule) (M : GeoLabel.Table σ γ) [Fintype σ]
  {A L : ℝ} {C m N : ℕ}

theorem realized_bits (hM : M.Sized A) (hc : GeoLabel.Covers m)
    {u : ℝ} (hu : 1 ≤ u) (ht : u ≤ m) (hm : (10000 * overhead (Fintype.card σ))^2 ≤ m)
    (v : Set (Sites N (slow S M))) :
    GeoLabel.Bits (fun x : Sites N (slow S M) => upper S M u x = v) id
      ((m:ℝ)/10000 + completionRate (Fintype.card σ) A * u) := by
  let x := fun w : Sites N (slow S M) => rep w
  let d := fun _ : Sites N (slow S M) => (0:ℕ)
  let P := fun w : Sites N (slow S M) => upper S M u w = v
  have he (w : Sites N (slow S M)) (hw : P w) (z : Sites N (slow S M)) (hz : P z) :
      high S M u (rep w) = high S M u (rep z) :=
    (upper_rep_eq S M u).mp (hw.trans hz.symm)
  have hmat := low_matrix M hM hu ht hm x (P:=P) (fun w hw z hz =>
    congrArg Prod.fst (he w hw z hz))
  have ht' : u ≤ (m:ℝ)^2 := ht.trans (le_self_pow₀ (hu.trans ht) (by decide : 2 ≠ 0))
  have hg := S.complete_extra x d hc hu ht' 0 (P:=P) (fun w hw z hz => by
    simpa only [GeoLabel.Schedule.upperExtra,high,x,d,Nat.cast_zero] using
      congrArg Prod.snd (he w hw z hz))
  apply ((hmat.pair hg).bound (show (m:ℝ)/10000 + slope (Fintype.card σ) A * u +
    144002 * u ≤ (m:ℝ)/10000 + completionRate (Fintype.card σ) A * u by
      unfold completionRate
      linarith)).determines
  intro w _ z _ heq
  have hslow : slow S M (x w + 0*d w) = slow S M (x z + 0*d z) :=
    (slow_at S M x d w 0).trans (heq.trans (slow_at S M x d z 0).symm)
  simp only [zero_mul,add_zero] at hslow
  apply Subtype.ext
  exact (rep_val w).symm.trans (hslow.trans (rep_val z))

theorem realized_completion {a : ℝ} (hM : M.Sized A) (hc : GeoLabel.Covers m)
    (hL : 8 ≤ L) (hb : 10000 * completionRate (Fintype.card σ) A ≤ L)
    (hm : (10000 * overhead (Fintype.card σ))^2 ≤ m)
    (hg : Regime a L m) (v : Set (Sites N (slow S M))) :
    GeoLabel.Bits (fun x => realKey S M L N m x = v) id ((m:ℝ)/4000) := by
  have hL' : 0 < L := by linarith
  have hu : 1 ≤ (index L m:ℝ) := by exact_mod_cast index_pos L m
  have he := (le_div_iff₀ hL').mp (index_range hL' hg.above).1
  have ht : (index L m:ℝ) ≤ m := by
    linarith only [he,hu,mul_le_mul_of_nonneg_right hL (zero_le_one.trans hu)]
  apply (realized_bits S M hM hc hu ht hm v).bound
  linarith only [he,mul_le_mul_of_nonneg_right hb (zero_le_one.trans hu),hg.cast_one]

variable {p : Constants} {W H : Type} {M₀ : ℕ} {a : ℝ}

theorem draw_cutoff (ha : 0 < a) (L : ℝ) (s : ℕ) :
    ∃ M₁ : ℕ, ∀ M₀ ≥ M₁, (10000 * overhead s)^2 ≤ M₀ ∧
      (∀ m ≥ M₀, Regime a L m) ∧ (∀ m ≥ M₀, GeoLabel.Covers m) := by
  obtain ⟨M₁,h₁⟩ := eventually_atTop.1 (regime_eventually ha L)
  obtain ⟨M₂,h₂⟩ := eventually_atTop.1 GeoLabel.eventually_covers
  let M₃ := ⌈(10000 * overhead s)^2⌉₊
  refine ⟨max (max M₁ M₂) M₃,?_⟩
  intro M₀ hm
  have hm' : max M₁ M₂ ≤ M₀ := (le_max_left _ _).trans hm
  exact ⟨Nat.ceil_le.mp ((le_max_right _ _).trans hm),
    fun m h => h₁ m (le_trans (le_max_left _ _) (hm'.trans h)),
    fun m h => h₂ m (le_trans (le_max_right _ _) (hm'.trans h))⟩

/-- The through-one-letter count suffices for any finite table. -/
theorem realized_table [Fintype W] [DecidableEq (Sites N (slow S M))]
    (hM : M.Sized A) (hL : 8 ≤ L) (hC : 4*L ≤ C)
    (hb : 10000 * completionRate (Fintype.card σ) A ≤ L)
    (hm : (10000 * overhead (Fintype.card σ))^2 ≤ M₀)
    (hg : ∀ m ≥ M₀, Regime a L m) (hc : ∀ m ≥ M₀, GeoLabel.Covers m)
    (T : Table W (Sites N (slow S M)) (Set (Sites N (slow S M))))
    (hk : ∀ m ≥ M₀, T.key m = realKey S M L N m)
    (ht : ∀ w, M₀ ≤ T.scale w) (hl : ∀ w, (T.letters w).card ≤ T.scale w)
    (hu : ∀ m ≥ M₀, ∀ u, ((T.through u m).card:ℝ) ≤ (2:ℝ)^((m:ℝ)/4000)) :
    ∃ X : Sample C (Set (Sites N (slow S M))), Uniform T a L M₀ X := by
  refine choose_grid T hL hC hg ht hl ⟨hu,?_⟩
  intro m h v
  obtain ⟨n,⟨E,hE,hcov⟩,hn⟩ :=
    realized_completion S M hM (hc m h) hL hb (hm.trans (Nat.cast_le.mpr h)) (hg m h) v
  have hsub : T.completions v m ⊆ E := by
    intro x hx
    have he : T.key m x = v := (T.mem_completions.mp hx).2
    rw [hk m h] at he
    exact hcov x he
  exact (Nat.cast_le.mpr ((card_le_card hsub).trans hE)).trans hn

theorem realized_choice [Fintype W] [DecidableEq (Sites N (slow S M))]
    (hM : M.Sized A) (hL : 8 ≤ L) (hC : 4*L ≤ C)
    (hb : 10000 * completionRate (Fintype.card σ) A ≤ L)
    (hm : (10000 * overhead (Fintype.card σ))^2 ≤ M₀)
    (hp : p.c ≤ 1/100000000)
    (hg : ∀ m ≥ M₀, Regime (p.b*p.c) L m) (hc : ∀ m ≥ M₀, GeoLabel.Covers m)
    {R : W → Word (Sites N (slow S M)) H} {B : ℕ → H → ℝ}
    (hr : Words R B p M₀) :
    ∃ X : Sample C (Set (Sites N (slow S M))),
      Uniform (fromWords R (realKey S M L N)) (p.b*p.c) L M₀ X :=
  choose_words (letter:=id) hp hL hC hg hr (fun _ _ _ => ⟨_,rfl⟩)
    (fun m h => realized_completion S M hM (hc m h) hL hb (hm.trans (Nat.cast_le.mpr h)) (hg m h))

/-- The cutoff depends on the dimension, independently of the finite
experiment and the choice of matrix and geometric data. -/
theorem realized_grid (σ : Type) [Fintype σ] (hL : 8 ≤ L) (hC : 4*L ≤ C)
    (hb : 10000 * completionRate (Fintype.card σ) A ≤ L)
    (hp : p.c ≤ 1/100000000) :
    ∃ M₁ : ℕ, ∀ M₀ ≥ M₁, ∀ {γ : Type} (S : GeoLabel.Schedule)
      (M : GeoLabel.Table σ γ), M.Sized A → ∀ {N : ℕ} {W H : Type} [Fintype W]
      [DecidableEq (Sites N (slow S M))] {R : W → Word (Sites N (slow S M)) H}
      {B : ℕ → H → ℝ}, Words R B p M₀ →
      ∃ X : Sample C (Set (Sites N (slow S M))),
        Uniform (fromWords R (realKey S M L N)) (p.b*p.c) L M₀ X := by
  obtain ⟨M₁,h₁⟩ := draw_cutoff (mul_pos p.hb p.hc) L (Fintype.card σ)
  refine ⟨M₁,?_⟩
  intro M₀ hm γ S M hM N W H _ _ R B hr
  obtain ⟨ht,hg,hc⟩ := h₁ M₀ hm
  exact realized_choice S M hM hL hC hb ht hp hg hc hr

theorem calibration {s : ℕ} (hs : 0 < s) (h : p.b ≤ 1) (hp : p.c ≤ 1/100000000)
    (hL : L = 10^12 / p.b) (hC : 10^6*L ≤ C) :
    8 ≤ L ∧ 4*L ≤ C ∧ 10000 * completionRate s (4*p.c/s) ≤ L := by
  have hh : 10^12 ≤ L := by
    rw [hL,le_div_iff₀ p.hb]
    linarith only [h]
  rw [rate_of_dimension hs]
  exact ⟨by linarith only [hh],by linarith only [hh,hC],by linarith only [hh,hp]⟩

/-- With the numerical choices of Section 10, the common threshold
can precede the experiment length, the matrix frequencies, and all
window data. -/
theorem auxiliary_schedules (S : GeoLabel.Schedule) (σ : Type) [Fintype σ]
    (hs : 0 < Fintype.card σ) (p : Constants) (hb : p.b ≤ 1)
    (hp : p.c ≤ 1/100000000) (hL : L = 10^12 / p.b)
    (hCL : 10^6*L ≤ C) (hC : 9 ≤ C) :
    ∃ M₁ : ℕ, ∀ {γ : Type} (M : GeoLabel.Table σ γ), M.Sized (4*p.c/Fintype.card σ) →
      ∀ {N : ℕ} [DecidableEq (Sites N (slow S M))]
        (E : MarkerReal.Experiment (Sites N (slow S M))), M₁ ≤ E.M →
        E.N = N → E.slow = site N (slow S M) → E.upper = upper S M →
        MonitorMerge.Complete E → E.c.lower = p.b*p.c → E.c.α ≤ 1/100000 →
        ∀ {B : ℕ → E.H → ℝ}, Words E.word B p E.M →
        ∃ X : RealizedLabels.Draw S M N C,
          Uniform (fromWords E.word (realKey S M L N)) (p.b*p.c) L E.M X ∧
          Controls S M E L hC X := by
  obtain ⟨h₁,h₂,h₃⟩ := calibration hs hb hp hL hCL
  obtain ⟨M₁,ht⟩ := realized_grid σ h₁ h₂ h₃ hp
  obtain ⟨M₂,hd⟩ := dyadic_after S.dy
  refine ⟨max M₁ M₂,?_⟩
  intro γ M hM N _ E hm hN hx hu hE ha hα B hr
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  obtain ⟨X,hX⟩ := ht E.M hm₁ S M hM hr
  exact ⟨X,hX,controls hE hN hx hu hα ha hX (fun m h => hd m (hm₂.trans h))⟩

#print axioms realized_bits
#print axioms realized_completion
#print axioms draw_cutoff
#print axioms realized_table
#print axioms realized_choice
#print axioms realized_grid
#print axioms calibration
#print axioms auxiliary_schedules

end SentinelGrid
