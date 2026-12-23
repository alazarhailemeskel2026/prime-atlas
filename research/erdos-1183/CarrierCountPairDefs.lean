import CarrierCountCost
import MaskInductionWindows
import MaskInductionExceptions

/-!
# Local tests for the costs of active levels

The finite sign domain D contains all translated sites used in the
structural tests and in the simultaneous concentration tests. Between
the bottom index m and the terminal index M, each local test is applied
to the symmetric window of radius twice the square of the scale. Above
M the deterministic bound by the number of subsets suffices.

A pair charge bounds every subfamily of the indicated levels of every
admissible candidate, including choices made from the signs. The scale
of the largest active weight is its integer base-two logarithm. The
small and giant bounds cover all lower scales in a single charge.
-/

set_option autoImplicit false
namespace CarrierCount
open Finset Real PilotTransfer MaskInduction
open scoped Classical
noncomputable section

def pairLeft (u : ℤ) (j : ℕ) : ℤ := u - 2 * ((((2:ℕ)^j)^2:ℕ):ℤ)

def pairLength (j : ℕ) : ℕ := 4 * ((2:ℕ)^j)^2 + 1

def passes (u a : ℤ) (b : Bool) (ν : ℝ) (j : ℕ) (w : Signs) : Prop :=
  Controls (retained (sites (pairLeft u j) (pairLength j)) a b w) (dyadic j ^ ν)

/-- Index of the first scale from which all the remaining tests pass. -/
def stop (u a : ℤ) (b : Bool) (ν : ℝ) (k M : ℕ) (w : Signs) : ℕ :=
  max k (((Ico k M).filter fun j => ¬passes u a b ν j w).sup Nat.succ)

/-- The pointwise cost before discarding any levels at this scale. -/
def pairCharge (u a : ℤ) (b : Bool) (ν : ℝ) (T : Finset ℤ) (k M : ℕ)
    (w : Signs) : ℝ :=
  (dyadic (stop u a b ν k M w))^(2*ν) * (if masked T b w u then 1 else 0)

def dropPair (S : DefectSystem) (Λ : Finset ℕ) (P : Profile) (T : Finset ℤ)
    (a u : ℤ) (ν w : ℝ) (k M : ℕ) (z : Signs) : Prop :=
  w < (dyadic k)^(-0.001:ℝ) ∨ S.bad Λ k (PilotTransfer.translate (u+a) P) ∨
    k < stop u a S.b ν k M z ∨ PilotTransfer.exceptional P T u S.b (dyadic_one k) z

def removedCharge (S : DefectSystem) (Λ : Finset ℕ) (P : Profile) (T : Finset ℤ)
    (a u : ℤ) (ν w : ℝ) (k M : ℕ) (z : Signs) : ℝ :=
  if dropPair S Λ P T a u ν w k M z then pairCharge u a S.b ν T k M z else 0

def giantCharge (u a : ℤ) (b : Bool) (ν : ℝ) (T : Finset ℤ) (d M : ℕ)
    (z : Signs) : ℝ :=
  let k := firstIndex (d^25)
  if k < stop u a b ν k M z then pairCharge u a b ν T k M z else 0

def pairSites (T : Finset ℤ) (a u : ℤ) (m M : ℕ) : Finset ℤ :=
  T.image (fun t => u+t) ∪ (Ico m M).biUnion fun j =>
    (sites (pairLeft u j) (pairLength j)).image (fun x => x+a) ∪
      simultaneousSites (dyadic j) T u

structure PairGrid (S : DefectSystem) (Λ : Finset ℕ) (c ν : ℝ) (P : Profile)
    (T D : Finset ℤ) (a u : ℤ) (m M : ℕ) : Prop where
  params : MaskParameters S c ν
  tiny : ν ≤ 0.0001
  profile : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p
  ref : a ∈ T
  scales : ∀ j ≥ m, MaskScale S.θ c (dyadic j)
  concentration : ∀ j ≥ m, 200000 ≤ (dyadic j)^(0.017:ℝ) ∧
    exp (-((dyadic j)^(0.04:ℝ))) ≤ (dyadic j)^(-200:ℝ)
  band : ∀ j, m ≤ j → j < M → j ∈ Λ
  box : ∀ j, m ≤ j → j < M → pairLength j ≤ 2*S.R+1
  inside : pairSites T a u m M ⊆ D

/-- A simultaneous upper envelope for any chosen subfamily at a center. -/
structure PairBound (S : DefectSystem) (P : Profile) (T D : Finset ℤ)
    (u : ℤ) (ν : ℝ) (M : ℕ) (R : Signs → ℝ) (B : ℝ)
    (test : Signs → ℕ → ℕ → Prop) : Prop where
  positive : ∀ z, 0 ≤ R z
  mean : siteMean P D R ≤ B
  controls : ∀ z (H : Candidate) {l : ℤ} {N : ℕ},
    H.Admissible l N (masked T S.b z) → (N:ℝ) ≤ M * ν →
    ∀ E ⊆ WeightedPoset.ideals H.carrier,
      (∀ J ∈ E, center H J = u ∧ test z (largest H J) (activeMass H J)) →
      (E.card:ℝ) ≤ R z

structure KeptAt (S : DefectSystem) (Λ : Finset ℕ) (P : Profile) (T : Finset ℤ)
    (a u : ℤ) (ν w : ℝ) (k : ℕ) (z : Signs) (H : Candidate)
    (J : Finset H.carrier) : Prop where
  eligible : (dyadic k)^(-0.001:ℝ) ≤ w
  size : (T.card:ℝ) ≤ (dyadic k)^(0.0005:ℝ)
  small : ((WeightedPoset.ideals (WeightedLevel.U H.carrier J.card)).card:ℝ) ≤
    (dyadic k)^ν
  good : GoodSite P T S.b z a u (2^k)
  clean : ∀ e : ℕ, (dyadic k)^(0.06:ℝ) ≤ e →
    ∀ x : ℤ, |x - (u+a)| ≤ 3*((((2^k)^2:ℕ)):ℤ) →
      S.Clean Λ e (PilotTransfer.translate x P)

/-- A per-site cost bound at the scale used in the pair estimate.
Changing the cost scale here has no effect on the cleanliness threshold. -/
structure PairInput (S : DefectSystem) (P : Profile) (Λ : Finset ℕ) (T : Finset ℤ)
    (a : ℤ) (d : ℕ) (A w : ℝ) : Prop where
  cost : 0 ≤ w
  cost_le : w ≤ 1
  general : ∀ x, maskProduct P T S.b x ≤ A * w^8 * (d:ℝ)^(8*S.ε) *
    S.weight Λ (PilotTransfer.translate (x+a) P)^(0.1:ℝ)

theorem CostInput.pair {S : DefectSystem} {P : Profile} {Λ : Finset ℕ} {T : Finset ℤ}
    {a : ℤ} {d e : ℕ} {A w : ℝ} (h : CostInput S P Λ T a d A w) (hd : d ≤ e) :
    PairInput S P Λ T a e A w := by
  refine ⟨h.cost,h.cost_le,fun x => (h.general x).trans ?_⟩
  have hp : 0 ≤ S.weight Λ (PilotTransfer.translate (x+a) P) := zero_le_one.trans
    (S.one_le_weight _ _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hd)
      (mul_nonneg (by norm_num) S.ε_pos.le))
    (mul_nonneg h.coeff (pow_nonneg h.cost _))) (rpow_nonneg hp _)

/-- The four estimates used in the mask and progression arguments. -/
structure PairService (S : DefectSystem) (Λ : Finset ℕ) (c ν : ℝ) (P : Profile)
    (T D : Finset ℤ) (a u : ℤ) (m M : ℕ) : Prop where
  removal : ∀ {k : ℕ} {A w : ℝ}, m ≤ k → k < M →
    PairInput S P Λ T a (2^k) A w → 1 ≤ A →
    ((dyadic k)^(-0.001:ℝ) ≤ w → (T.card:ℝ) ≤ (dyadic k)^(0.0005:ℝ)) →
    PairBound S P T D u ν M (removedCharge S Λ P T a u ν w k M)
      (10000 * √A * w * (dyadic k)^(-0.002:ℝ) * S.weight Λ (PilotTransfer.translate (u+a) P))
      (fun z r _ => r < 2^(k+1) ∧ dropPair S Λ P T a u ν w k M z)
  small : ∀ {A w : ℝ}, PairInput S P Λ T a (2^m) A w → 1 ≤ A →
    PairBound S P T D u ν M (pairCharge u a S.b ν T m M)
      (10000 * √A * w * dyadic m * S.weight Λ (PilotTransfer.translate (u+a) P))
      (fun _ r _ => r < 2^(m+1))
  giant : ∀ {d : ℕ} {A w : ℝ}, 2 ≤ d → m ≤ firstIndex (d^25) →
    PairInput S P Λ T a (d^25) A w → 1 ≤ A →
    PairBound S P T D u ν M (giantCharge u a S.b ν T d M)
      (10000 * √A * w * (d:ℝ)^(-10:ℝ) * S.weight Λ (PilotTransfer.translate (u+a) P))
      (fun _ r q => r < d^25 ∧ d^40 < q)
  keep : ∀ {k : ℕ} {w : ℝ}, m ≤ k → k < M →
    ((dyadic k)^(-0.001:ℝ) ≤ w → (T.card:ℝ) ≤ (dyadic k)^(0.0005:ℝ)) →
    ∀ z (H : Candidate) {l : ℤ} {N : ℕ}, H.Admissible l N (masked T S.b z) →
    (N:ℝ) ≤ M * ν → ∀ J ∈ WeightedPoset.ideals H.carrier,
    center H J = u → largest H J < 2^(k+1) → ¬dropPair S Λ P T a u ν w k M z →
    KeptAt S Λ P T a u ν w k z H J

end
end CarrierCount

#print axioms CarrierCount.CostInput.pair
#print axioms CarrierCount.PairService