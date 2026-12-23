import TransferConnectBounds
import CarrierCountPairDefs

/-!
# A common finite domain for all centered tests

The first useful index is chosen before the length. The terminal index
then depends on that length and the pilot slope, and can be enlarged.
The box and the finite band of pilot tests cover every intermediate
index. Each pair uses the same finite set of sign sites, so its mean
bound can be summed directly over all centers and scales.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
open CarrierCount (dyadic dyadic_one dyadic_pos pairLength pairSites PairGrid
  MaskScale MaskParameters PairService)
open scoped Classical
noncomputable section

namespace TransferConnect

/-- The finite sign domain used by every pair for one mask and reference. -/
def domain (I : Window) (T : Finset ℤ) (a : ℤ) (m M : ℕ) : Finset ℤ :=
  maskSites T I.l I.n ∪ I.points.biUnion (fun u => pairSites T a u m M)

def terminal (ε : ℝ) (m n : ℕ) : ℕ := max (m+1) ⌈((n+1:ℕ):ℝ) / ε⌉₊

/-- The only lower thresholds used to choose a domain. -/
structure Scales (θ : Params) (c : ℝ) (m : ℕ) : Prop where
  widths : ∀ j ≥ m, MaskScale θ c (dyadic j)
  concentration : ∀ j ≥ m, 200000 ≤ (dyadic j)^(0.017:ℝ) ∧
    Real.exp (-((dyadic j)^(0.04:ℝ))) ≤ (dyadic j)^(-200:ℝ)

variable {θ : Params} {S : DefectSystem} {c ν ε : ℝ} {Λ : Finset ℕ}
    {j₀ j m M n : ℕ} {P : Profile} {T D : Finset ℤ} {a u : ℤ} {I : Window}

theorem domain_inside (I : Window) (T : Finset ℤ) (a : ℤ) (m M : ℕ) :
    maskSites T I.l I.n ⊆ domain I T a m M :=
  subset_union_left

theorem pair_inside (hu : u ∈ I.points) (T : Finset ℤ) (a : ℤ) (m M : ℕ) :
    pairSites T a u m M ⊆ domain I T a m M := by
  intro x hx
  exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨u,hu,hx⟩))

theorem Scales.mono (h : Scales θ c j) (hm : j ≤ m) :
    Scales θ c m :=
  ⟨fun k hk => h.widths k (hm.trans hk), fun k hk => h.concentration k (hm.trans hk)⟩

theorem length_le (hj : j ≤ M) : pairLength j ≤ pairLength M := by
  have hl : (2:ℕ)^j ≤ 2^M := Nat.pow_le_pow_right (by decide) hj
  unfold pairLength
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)) _

theorem terminal_length (M : ℕ) : M ≤ pairLength M := by
  have hh : M ≤ 2^M := Nat.lt_two_pow_self.le
  have hs : (2:ℕ)^M ≤ (2^M)^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  unfold pairLength
  omega

theorem terminal_bound (hp : MaskParameters S c ν) (hi : I.n ≤ n+1)
    (ht : terminal S.ε m n ≤ M) : (I.n:ℝ) ≤ M * ν := by
  have hx : S.index (n+1) ≤ M := (le_max_right _ _).trans ht
  calc
    _ ≤ ((n+1:ℕ):ℝ) := Nat.cast_le.mpr hi
    _ ≤ S.ε * S.index (n+1) := S.index_lower _
    _ ≤ ν * M := mul_le_mul hp.eps (Nat.cast_le.mpr hx) (Nat.cast_nonneg _) hp.pos.le
    _ = _ := mul_comm _ _

theorem band_contains (hj : j₀ ≤ m) (hR : pairLength M ≤ 2*S.R+1)
    (hj₁ : m ≤ j) (hj₂ : j < M) : j ∈ S.band j₀ (2*S.R+1) :=
  mem_Icc.mpr ⟨hj.trans hj₁, hj₂.le.trans
    ((terminal_length M).trans (hR.trans (S.le_index _)))⟩

theorem grid (hp : MaskParameters S c ν) (ht : ν ≤ 0.0001)
    (hP : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p) (ha : a ∈ T)
    (hs : Scales S.θ c m) (hj : j₀ ≤ m) (hR : pairLength M ≤ 2*S.R+1)
    (hi : pairSites T a u m M ⊆ D) :
    PairGrid S (S.band j₀ (2*S.R+1)) c ν P T D a u m M :=
  ⟨hp,ht,hP,ha,hs.widths,hs.concentration,fun _ h₁ h₂ => band_contains hj hR h₁ h₂,
    fun _ _ h₂ => (length_le h₂.le).trans hR,hi⟩

/-- This implication is supplied by the local structural and concentration
estimates. It is kept separate from the deterministic summation. -/
def PairEstimate (S : DefectSystem) (Λ : Finset ℕ) (c ν : ℝ)
    (P : Profile) (m M : ℕ) : Prop :=
  ∀ {T D : Finset ℤ} {a u : ℤ}, PairGrid S Λ c ν P T D a u m M →
    PairService S Λ c ν P T D a u m M

#print axioms terminal_bound
#print axioms grid

end TransferConnect
