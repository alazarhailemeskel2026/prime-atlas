import LongProgressionRows
import TransferConnectGrid

/-!
# The finite pilot box for the progression estimate

Choose the lower and upper dyadic indices of the common sign domain
before sampling. At every eligible center, the progression cost at the
original step is sufficient input for the local large-weight estimates.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction
open CarrierCount (pairLength MaskParameters CostInput dyadic)
open TransferConnect (Scales terminal PairEstimate domain)
open scoped Classical
noncomputable section
namespace LongProgression

variable {S : DefectSystem} {Λ : Finset ℕ} {c ν : ℝ} {I : Window}
    {P : Profile} {T : Finset ℤ} {a : ℤ} {n m M k d j₀ d₀ : ℕ}

structure Box (S : DefectSystem) (Λ : Finset ℕ) (c ν : ℝ) (P : Profile)
    (n j₀ d₀ m M : ℕ) : Prop where
  band : Λ = S.band j₀ (2*S.R+1)
  params : MaskParameters S c ν
  tiny : ν ≤ 0.0001
  profile : ∀ z, S.θ.p ≤ P z ∧ P z ≤ 1-S.θ.p
  scales : Scales S.θ c m
  start : j₀ ≤ m
  length : pairLength M ≤ 2*S.R+1
  endIndex : terminal S.ε m n ≤ M
  radius : (n+1)^200 ≤ S.R
  power : 8 ≤ S.A
  level : 200 ≤ m
  small : SmallMasks S.θ m
  lower : 2^m ≤ d₀
  pair : PairEstimate S Λ c ν P m M

namespace Box
variable (h : Box S Λ c ν P n j₀ d₀ m M)
include h

theorem large (d : ℕ) : 2 ≤ max d₀ d :=
  ((show 2 ≤ (2:ℕ)^m from Nat.le_self_pow (by have := h.level; omega) _).trans
    h.lower).trans (le_max_left _ _)

theorem inside (ht : Run T k a d) (hs : apSpan d k ≤ 2*S.R+1)
    (hj : j₀ ≤ S.index k) : S.index k ∈ Λ := by
  have hl : k ≤ 2*S.R+1 := by
    have he := Nat.le_mul_of_pos_right (k-1) ht.1
    unfold apSpan at hs
    omega
  rw [h.band]
  exact mem_Icc.mpr ⟨hj,Nat.ceil_mono (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hl) S.ε_pos.le)⟩

theorem rows (hi : I.n ≤ n+1) (ht : Run T k a d) (hk : 0 < k)
    (hs : apSpan d k ≤ 2*S.R+1) :
    Rows S Λ c ν P T (domain I T a m M) a (max d₀ d) m M k d
      (S.coefficient j₀) I := by
  have hm : S.index (n+1) ≤ M := (le_max_right _ _).trans h.endIndex
  have hn := hi.trans ((S.le_index _).trans hm)
  refine ⟨TransferConnect.domain_inside I T a m M,hn,
    TransferConnect.terminal_bound h.params hi h.endIndex,h.level,h.tiny,
    le_max_right _ _,?_⟩
  intro u hu
  refine ⟨h.large _,h.lower.trans (le_max_left _ _),S.coefficient_ge_one _,
    (CostInput.run h.power h.profile ht hk hs (h.inside ht hs)).pair (le_max_right _ _),
    ?_,h.pair ?_⟩
  · intro j hj he
    have he' : ((2^j:ℕ):ℝ)^(-0.001:ℝ) ≤ progCost S.θ k T.card := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat,dyadic] using he
    simpa only [Nat.cast_pow,Nat.cast_ofNat,dyadic] using h.small.prog hj he'
  rw [h.band]
  exact TransferConnect.grid h.params h.tiny h.profile (ht.first hk)
    h.scales h.start h.length (TransferConnect.pair_inside hu _ _ _ _)

end Box

#print axioms Box.rows
end LongProgression
