import TransferConnectGrid

/-!
# Combining the removed charges at one center

Each discarded ideal belongs either to the bounded-scale part or
to exactly one dyadic fiber of its largest active weight. This
partition is independent of how the candidate was chosen. All
probability estimates below are taken over a common finite sign set.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
open CarrierCount (dyadic dyadic_one PairService PairBound PairInput KeptAt
  removedCharge dropPair pairCharge)
open scoped Classical
noncomputable section

namespace TransferConnect

def maskCost (S : DefectSystem) (T : Finset ℤ) := decay (sigma S.θ) T.card

def marked (S : DefectSystem) (Λ : Finset ℕ) (ν : ℝ) (P : Profile)
    (T : Finset ℤ) (m M : ℕ) (z : Signs) (u : ℤ) (r : ℕ) : Prop :=
  r < 2^m ∨ dropPair S Λ P T 0 u ν (maskCost S T) (Nat.log 2 r) M z

def charge (S : DefectSystem) (Λ : Finset ℕ) (ν : ℝ) (P : Profile)
    (T : Finset ℤ) (m M : ℕ) (u : ℤ) (z : Signs) :=
  pairCharge u 0 S.b ν T m M z +
    ∑ k ∈ Ico m M, removedCharge S Λ P T 0 u ν (maskCost S T) k M z

def exceptions (S : DefectSystem) (Λ : Finset ℕ) (ν : ℝ) (P : Profile)
    (T D : Finset ℤ) (m M : ℕ) : Exceptions :=
  ⟨D, marked S Λ ν P T m M, charge S Λ ν P T m M⟩

structure Point (S : DefectSystem) (Λ : Finset ℕ) (c ν : ℝ) (P : Profile)
    (T D : Finset ℤ) (u : ℤ) (m M : ℕ) : Prop where
  profile : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p
  eligible : ∀ k ≥ m, (dyadic k)^(-0.001:ℝ) ≤ maskCost S T →
    (T.card:ℝ) ≤ (dyadic k)^(0.0005:ℝ)
  service : PairService S Λ c ν P T D 0 u m M

variable {S : DefectSystem} {Λ : Finset ℕ} {c ν : ℝ}
    {P : Profile} {T D : Finset ℤ} {u : ℤ} {m M k : ℕ} {z : Signs}
    {H : Candidate} {I : Window} {J : Finset H.carrier}

namespace Point

theorem input (p : Point S Λ c ν P T D u m M) (k : ℕ) :
    PairInput S P Λ T 0 (2^k) 1 (maskCost S T) :=
  (CarrierCount.CostInput.general_mask (S := S) p.profile
    (show 1 ≤ (2:ℕ)^k from Nat.one_le_pow _ _ (by decide)) Λ T 0).pair le_rfl

theorem base (p : Point S Λ c ν P T D u m M) :
    PairBound S P T D u ν M (pairCharge u 0 S.b ν T m M)
      (10000 * maskCost S T * dyadic m * S.weight Λ (translate u P))
      (fun _ r _ => r < 2^(m+1)) := by
  simpa only [Real.sqrt_one, mul_one, add_zero] using p.service.small (p.input m) le_rfl

theorem step (p : Point S Λ c ν P T D u m M) (hk : k ∈ Ico m M) :
    PairBound S P T D u ν M
      (removedCharge S Λ P T 0 u ν (maskCost S T) k M)
      (10000 * maskCost S T * (dyadic k)^(-0.002:ℝ) * S.weight Λ (translate u P))
      (fun z r _ => r < 2^(k+1) ∧ dropPair S Λ P T 0 u ν (maskCost S T) k M z) := by
  obtain ⟨hm,hM⟩ := mem_Ico.mp hk
  simpa only [Real.sqrt_one, mul_one, add_zero] using
    p.service.removal hm hM (p.input k) le_rfl (p.eligible k hm)

theorem nonneg (p : Point S Λ c ν P T D u m M) (z : Signs) :
    0 ≤ charge S Λ ν P T m M u z :=
  add_nonneg (p.base.positive z) (sum_nonneg fun _ hk => (p.step hk).positive z)

theorem mean (p : Point S Λ c ν P T D u m M) {G : ℝ}
    (hg : S.weight Λ (translate u P) ≤ G) :
    siteMean P D (charge S Λ ν P T m M u) ≤ allowance m * maskCost S T * G :=
  charge_mean (R := fun k => removedCharge S Λ P T 0 u ν (maskCost S T) k M)
    (Ico m M) (decay_pos _ _).le (zero_le_one.trans (S.one_le_weight _ _))
    hg p.base.mean (fun _ hk => (p.step hk).mean)

theorem controls (p : Point S Λ c ν P T D u m M)
    (ha : H.Admissible I.l I.n (masked T S.b z))
    (hi : I.n ≤ M) (hn : (I.n:ℝ) ≤ M * ν)
    (V : Finset (Finset H.carrier)) (hv : V ⊆ WeightedPoset.ideals H.carrier)
    (hm : ∀ J ∈ V, center H J = u ∧ marked S Λ ν P T m M z u (largest H J)) :
    (V.card:ℝ) ≤ charge S Λ ν P T m M u z := by
  let test (J : Finset H.carrier) := largest H J < 2^m
  let W := V.filter (fun J => ¬test J)
  let index (J : Finset H.carrier) := Nat.log 2 (largest H J)
  have hmap : W.toSet.MapsTo index (Ico m M) := by
    intro J hJ
    exact large_index (J := J) ha hi (le_of_not_gt (mem_filter.mp hJ).2)
  have hw : V.card = (V.filter test).card +
      ∑ k ∈ Ico m M, (W.filter fun J => index J = k).card := by
    rw [← card_eq_sum_card_fiberwise hmap]
    exact (filter_card_add_filter_neg_card_eq_card (s := V) test).symm
  rw [hw, Nat.cast_add, Nat.cast_sum]
  refine add_le_add (p.base.controls z H ha hn _ ((filter_subset _ _).trans hv) ?_)
    (sum_le_sum ?_)
  · intro J hJ
    obtain ⟨hV,hr⟩ := mem_filter.mp hJ
    exact ⟨(hm J hV).1, lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))⟩
  · intro k hk
    apply (p.step hk).controls z H ha hn _
      ((filter_subset _ _).trans ((filter_subset _ _).trans hv))
    intro J hJ
    obtain ⟨hW,rfl⟩ := mem_filter.mp hJ
    obtain ⟨hV,hr⟩ := mem_filter.mp hW
    obtain ⟨he,hd⟩ := hm J hV
    exact ⟨he, Nat.lt_pow_succ_log_self (by decide) _, hd.resolve_left hr⟩

theorem keep (p : Point S Λ c ν P T D u m M)
    (ha : H.Admissible I.l I.n (masked T S.b z))
    (hi : I.n ≤ M) (hn : (I.n:ℝ) ≤ M * ν)
    (hJ : J ∈ WeightedPoset.ideals H.carrier) (hu : center H J = u)
    (hm : ¬marked S Λ ν P T m M z u (largest H J)) :
    ∃ k ≥ m, Band.Top H J.card k ∧ KeptAt S Λ P T 0 u ν (maskCost S T) k z H J := by
  have hr : 2^m ≤ largest H J := le_of_not_gt fun h => hm (.inl h)
  have hne : (WeightedLevel.U H.carrier J.card).Nonempty := by
    by_contra h
    have hz : largest H J = 0 := by
      simp [largest, not_nonempty_iff_eq_empty.mp h]
    exact (lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^m) hr).ne' hz
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (large_index ha hi hr)
  exact ⟨_, h₁, Band.top_of_sup hne, p.service.keep h₁ h₂ (p.eligible _ h₁)
    z H ha hn J hJ hu (Nat.lt_pow_succ_log_self (by decide) _) (fun h => hm (.inr h))⟩

end Point

#print axioms Point.controls
#print axioms Point.mean
#print axioms Point.keep

end TransferConnect
