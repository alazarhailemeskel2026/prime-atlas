import TransferConnectCharges
import MaskInductionEstimates

/-!
# From the pair estimates to the full removal estimate

The uniform choice of the initial scale depends on the pilot parameters
and reciprocal band cutoff. Each retained ideal then has all conditions
at the actual top band. The center bounds apply to every admissible
candidate, and the expected price uses the same translated pilot
majorant as the progression estimates.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
open CarrierCount (dyadic dyadic_one pairLength KeptAt MaskParameters)
open scoped Classical
noncomputable section

namespace TransferConnect

/-- Conditions on the initial index. These can all be chosen before n. -/
structure Setup (θ : Params) (c : ℝ) (d j₀ m : ℕ) : Prop where
  scales : Scales θ c m
  band : j₀ ≤ m
  big : 200 ≤ m
  fit : 2*d ≤ m
  eligible : ∀ k ≥ m, ∀ s : ℕ, dyadic k ^ (-0.001:ℝ) ≤ decay (sigma θ) s →
    (s:ℝ) ≤ dyadic k ^ (0.0005:ℝ)

variable {S : DefectSystem} {Λ : Finset ℕ} {θ : Params} {c ν : ℝ}
    {P : Profile} {T D : Finset ℤ} {m M n k d j j₀ : ℕ}
    {s : Scale} {z : Signs} {H : Candidate} {I : Window} {J : Finset H.carrier}

theorem setup_exists (h : Scales θ c j) (d j₀ : ℕ) :
    ∃ m, Setup θ c d j₀ m := by
  obtain ⟨L,hL⟩ := eligible_threshold θ 0.0005 (by norm_num)
  let m := max (max j L) (max 200 (max j₀ (2*d)))
  refine ⟨m,h.mono (by unfold m; omega),by unfold m; omega,
    by unfold m; omega,by unfold m; omega,?_⟩
  exact fun k hk => hL k (le_trans (by unfold m; omega) hk)

theorem site (hk : m ≤ k) (hb : 200 ≤ m) (hfit : 2*d ≤ m) (ht : ν ≤ 0.0001)
    (htop : Band.Top H J.card k)
    (h : KeptAt S Λ P T 0 (center H J) ν (maskCost S T) k z H J) :
    Site S Λ d P T z H J k := by
  have he : (((2^k:ℕ):ℝ)) = dyadic k := by simp [dyadic]
  refine ⟨htop,hb.trans hk,?_,?_,?_,h.good,?_⟩
  · rw [he]
    exact fit_of_large (hfit.trans hk)
  · rw [he]
    exact h.eligible
  · rw [he]
    exact h.small.trans (Real.rpow_le_rpow_of_exponent_le (dyadic_one k) (by linarith))
  · rw [he]
    simpa only [add_zero] using h.clean

theorem local_estimate (h : ∀ u ∈ I.points, Point S Λ c ν P T D u m M)
    (hc : allowance m ≤ s.C) (hi : I.n ≤ M) (hn : (I.n:ℝ) ≤ M * ν)
    (hd : maskSites T I.l I.n ⊆ D) :
    (exceptions S Λ ν P T D m M).Local S.θ s I T P
      (PilotRegular.orbit (pilotCost S Λ) P) S.b := by
  refine ⟨hd,fun u hu => (h u hu).nonneg,?_,?_⟩
  · intro u hu
    have hg := PilotRegular.weight_regular S Λ (Nat.cast_pos.mp (r₀_pos S.θ)) P
    exact ((h u hu).mean (hg.dominates u)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (decay_pos _ _).le) (zero_le_one.trans (hg.one_le u)))
  · intro w H ha u hu
    apply (h u hu).controls ha hi hn
    · intro J hJ
      exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hJ).1).1).1
    · intro J hJ
      obtain ⟨hr,he⟩ := mem_filter.mp hJ
      exact ⟨he,he ▸ (mem_filter.mp hr).2⟩

theorem retained (h : ∀ u ∈ I.points, Point S Λ c ν P T D u m M)
    (hb : 200 ≤ m) (hf : 2*d ≤ m) (ht : ν ≤ 0.0001)
    (hi : I.n ≤ M) (hn : (I.n:ℝ) ≤ M * ν)
    (ha : H.Admissible I.l I.n (masked T S.b z)) :
    Retained S Λ s d P T (exceptions S Λ ν P T D m M) z H := by
  intro J hJ
  have hu : center H J ∈ I.points := by
    obtain ⟨hl,hr,_⟩ := ha (WeightedLevel.A H.carrier J.card) WeightedLevel.A_ideal
    exact Window.mem_points.mpr ⟨hl,hr⟩
  obtain ⟨hm,hnot⟩ := mem_filter.mp hJ
  obtain ⟨k,hk,hk',hkeep⟩ :=
    (h (center H J) hu).keep ha hi hn (mem_filter.mp hm).1 rfl hnot
  exact ⟨k, site hk hb hf ht hk' hkeep⟩

/-- The only probabilistic input is the uniform local pair estimate.
The box and the band are the same for all masks and both conditions on
the interval. The argument also works on short intervals and masks
containing runs, so the corresponding exclusions are unnecessary. -/
theorem removal_of_pairs (hp : MaskParameters S c ν) (ht : ν ≤ 0.0001)
    (hP : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p)
    (hsetup : Setup S.θ c d j₀ m) (hc : allowance m ≤ s.C)
    (hM : terminal S.ε m n ≤ M) (hR : pairLength M ≤ 2*S.R+1)
    (hpair : PairEstimate S (S.band j₀ (2*S.R+1)) c ν P m M) :
    Removal S (S.band j₀ (2*S.R+1)) n d s P := by
  intro I T hI _ _
  let D := domain I T 0 m M
  let L := S.band j₀ (2*S.R+1)
  have h : ∀ u ∈ I.points, Point S L c ν P T D u m M := by
    intro u hu
    refine ⟨hP,fun k hk => hsetup.eligible k hk T.card,?_⟩
    exact hpair (grid hp ht hP hI.1 hsetup.scales hsetup.band hR (pair_inside hu T 0 m M))
  have hn : (I.n:ℝ) ≤ M * ν := terminal_bound hp hI.box hM
  have hi : I.n ≤ M := Nat.cast_le.mp (hn.trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hp.width_le))
  exact ⟨exceptions S L ν P T D m M, local_estimate h hc hi hn (domain_inside _ _ _ _ _),
    fun _ _ ha => retained h hsetup.big hsetup.fit ht hi hn ha⟩

#print axioms setup_exists
#print axioms local_estimate
#print axioms retained
#print axioms removal_of_pairs

end TransferConnect
