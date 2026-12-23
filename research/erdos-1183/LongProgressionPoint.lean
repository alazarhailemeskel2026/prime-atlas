import TransferConnectBounds
import CarrierCountPairDefs
import LongProgressionCard

/-!
# Progression levels removed at one center

Below the large-weight cutoff the giant envelope applies once.
For the other levels collect only marked dyadic bands whose lower
endpoint is at least the original step. The cost input is promoted
to that lower endpoint. Summing the means uses the convergent dyadic
series and preserves the shifted weight.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
open CarrierCount (dyadic firstIndex PairService PairBound PairInput CostInput
  removedCharge dropPair giantCharge KeptAt)
open TransferConnect (large_index charge_mean allowance)
open scoped Classical
noncomputable section
namespace LongProgression

def marked (S : DefectSystem) (Λ : Finset ℕ) (ν : ℝ) (P : Profile)
    (T : Finset ℤ) (a : ℤ) (q M : ℕ) (w : ℝ) (z : Signs) (u : ℤ) (r : ℕ) : Prop :=
  r < q^25 ∨ dropPair S Λ P T a u ν w (Nat.log 2 r) M z

def charge (S : DefectSystem) (Λ : Finset ℕ) (ν : ℝ) (P : Profile)
    (T : Finset ℤ) (a : ℤ) (q M : ℕ) (w : ℝ) (u : ℤ) (z : Signs) :=
  giantCharge u a S.b ν T q M z +
    ∑ k ∈ Ico (firstIndex q) M, removedCharge S Λ P T a u ν w k M z

structure Point (S : DefectSystem) (Λ : Finset ℕ) (c ν : ℝ) (P : Profile)
    (T D : Finset ℤ) (a u : ℤ) (q m M : ℕ) (A w : ℝ) : Prop where
  large : 2 ≤ q
  start : 2^m ≤ q
  coeff : 1 ≤ A
  cost : PairInput S P Λ T a q A w
  eligible : ∀ k ≥ m, (dyadic k)^(-0.001:ℝ) ≤ w →
    (T.card:ℝ) ≤ (dyadic k)^(0.0005:ℝ)
  service : PairService S Λ c ν P T D a u m M

variable {S : DefectSystem} {Λ : Finset ℕ} {c ν : ℝ}
    {P : Profile} {T D : Finset ℤ} {a u : ℤ} {q m M k : ℕ} {z : Signs}
    {A w : ℝ} {H : Candidate} {I : Window} {J : Finset H.carrier}

theorem first_le (hq : 2 ≤ q) :
    q ≤ 2^firstIndex q ∧ 2^firstIndex q ≤ q^25 := by
  obtain ⟨hl,hu⟩ := CarrierCount.first_bounds (show 1 ≤ q by omega)
  unfold dyadic at hl hu
  have hc : 2^firstIndex q ≤ 2*q := by exact_mod_cast hu
  refine ⟨by exact_mod_cast hl,hc.trans ?_⟩
  rw [pow_succ q 24]
  exact Nat.mul_le_mul_right _ (hq.trans (Nat.le_self_pow (by decide) _))

namespace Point
variable (p : Point S Λ c ν P T D a u q m M A w)
include p

theorem first (h : q ≤ 2^k) : m ≤ k :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (p.start.trans h)

theorem input {e : ℕ} (he : q ≤ e) :
    PairInput S P Λ T a e A w := by
  refine ⟨p.cost.cost,p.cost.cost_le,fun x => (p.cost.general x).trans ?_⟩
  have hp : 0 ≤ S.weight Λ (translate (x+a) P) := zero_le_one.trans (S.one_le_weight _ _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr he)
      (mul_nonneg (by norm_num) S.ε_pos.le))
    (mul_nonneg (zero_le_one.trans p.coeff) (pow_nonneg p.cost.cost _)))
    (Real.rpow_nonneg hp _)

theorem base :
    PairBound S P T D u ν M (giantCharge u a S.b ν T q M)
      (10000 * √A * w * (q:ℝ)^(-10:ℝ) * S.weight Λ (translate (u+a) P))
      (fun _ r n => r < q^25 ∧ q^40 < n) := by
  have hh : q ≤ q^25 := Nat.le_self_pow (by decide) _
  exact p.service.giant p.large (p.first (hh.trans (first_le (p.large.trans hh)).1))
    (p.input hh) p.coeff

theorem step (hk : k ∈ Ico (firstIndex q) M) :
    PairBound S P T D u ν M
      (removedCharge S Λ P T a u ν w k M)
      (10000 * √A * w * (dyadic k)^(-0.002:ℝ) * S.weight Λ (translate (u+a) P))
      (fun z r _ => r < 2^(k+1) ∧ dropPair S Λ P T a u ν w k M z) := by
  obtain ⟨hm,hM⟩ := mem_Ico.mp hk
  have hq := (first_le p.large).1.trans (Nat.pow_le_pow_right (by decide) hm)
  exact p.service.removal (p.first hq) hM (p.input hq) p.coeff (p.eligible k (p.first hq))

theorem nonneg (z : Signs) : 0 ≤ charge S Λ ν P T a q M w u z :=
  add_nonneg (p.base.positive z) (sum_nonneg fun _ hk => (p.step hk).positive z)

theorem mean {G : ℝ} (hg : S.weight Λ (translate (u+a) P) ≤ G) :
    siteMean P D (charge S Λ ν P T a q M w u) ≤ allowance 0 * √A * w * G := by
  have hp := zero_le_one.trans (S.one_le_weight Λ (translate (u+a) P))
  have hw := mul_nonneg (Real.sqrt_nonneg A) p.cost.cost
  rw [mul_assoc (allowance 0) _ w]
  apply charge_mean (R := fun k => removedCharge S Λ P T a u ν w k M)
    (R₀ := giantCharge u a S.b ν T q M) (Ico (firstIndex q) M) hw hp hg
  · refine p.base.mean.trans ?_
    rw [mul_assoc (10000:ℝ) _ w]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hw)) hp
    have h : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from le_trans (by decide) p.large)
    simpa only [dyadic,pow_zero] using Real.rpow_le_one_of_one_le_of_nonpos h
      (by norm_num : (-10:ℝ) ≤ 0)
  intro k hk
  rw [← mul_assoc (10000:ℝ) _ w]
  exact (p.step hk).mean

theorem controls (ha : H.Admissible I.l I.n (masked T S.b z))
    (hi : I.n ≤ M) (hn : (I.n:ℝ) ≤ M * ν)
    (V : Finset (Finset H.carrier)) (hv : V ⊆ WeightedPoset.ideals H.carrier)
    (hq : ∀ J ∈ V, q^40 < activeMass H J)
    (hm : ∀ J ∈ V, center H J = u ∧ marked S Λ ν P T a q M w z u (largest H J)) :
    (V.card:ℝ) ≤ charge S Λ ν P T a q M w u z := by
  let test (J : Finset H.carrier) := largest H J < q^25
  let W := V.filter (fun J => ¬test J)
  let index (J : Finset H.carrier) := Nat.log 2 (largest H J)
  have hmap : W.toSet.MapsTo index (Ico (firstIndex q) M) := by
    intro J hJ
    exact large_index (J := J) ha hi ((first_le p.large).2.trans (le_of_not_gt (mem_filter.mp hJ).2))
  have hw : V.card = (V.filter test).card +
      ∑ k ∈ Ico (firstIndex q) M, (W.filter fun J => index J = k).card := by
    rw [← card_eq_sum_card_fiberwise hmap]
    exact (filter_card_add_filter_neg_card_eq_card (s := V) test).symm
  rw [hw, Nat.cast_add, Nat.cast_sum]
  refine add_le_add (p.base.controls z H ha hn _ ((filter_subset _ _).trans hv) ?_)
    (sum_le_sum ?_)
  · intro J hJ
    obtain ⟨hV,hr⟩ := mem_filter.mp hJ
    exact ⟨(hm J hV).1, hr,hq J hV⟩
  · intro k hk
    apply (p.step hk).controls z H ha hn _
      ((filter_subset _ _).trans ((filter_subset _ _).trans hv))
    intro J hJ
    obtain ⟨hW,rfl⟩ := mem_filter.mp hJ
    obtain ⟨hV,hr⟩ := mem_filter.mp hW
    obtain ⟨he,hd⟩ := hm J hV
    exact ⟨he, Nat.lt_pow_succ_log_self (by decide) _, hd.resolve_left hr⟩

theorem keep (ha : H.Admissible I.l I.n (masked T S.b z))
    (hi : I.n ≤ M) (hn : (I.n:ℝ) ≤ M * ν)
    (hJ : J ∈ WeightedPoset.ideals H.carrier) (hu : center H J = u)
    (hm : ¬marked S Λ ν P T a q M w z u (largest H J)) :
    q^25 ≤ largest H J ∧ ∃ k ≥ m, Band.Top H J.card k ∧ KeptAt S Λ P T a u ν w k z H J := by
  have hq : q^25 ≤ largest H J := le_of_not_gt fun h => hm (.inl h)
  have hr : 2^m ≤ largest H J := p.start.trans ((Nat.le_self_pow (by decide) _).trans hq)
  have hne : (WeightedLevel.U H.carrier J.card).Nonempty := by
    by_contra h
    have hz : largest H J = 0 := by
      simp [largest, not_nonempty_iff_eq_empty.mp h]
    exact (lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^m) hr).ne' hz
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (large_index ha hi hr)
  exact ⟨hq, _, h₁, Band.top_of_sup hne, p.service.keep h₁ h₂ (p.eligible _ h₁)
    z H ha hn J hJ hu (Nat.lt_pow_succ_log_self (by decide) _) (fun h => hm (.inr h))⟩

end Point

#print axioms Point.mean
#print axioms Point.controls
#print axioms Point.keep
end LongProgression
