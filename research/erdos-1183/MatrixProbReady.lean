import MatrixProbWindow
import MatrixProbIndices

/-!
# Scheduled matrix repetition estimate

For fixed c, ρ and side length s with scρ ≥ 512, all deterministic
size conditions hold above a single threshold. Finite frequency grids
then yield the summable bound 1/(m(m+1)) for rank failure. On the
complement, assuming the separate prescribed-vector atom estimate,
the proportion of repeated words is at most 2^(-cρm/3200).
-/

set_option autoImplicit false
open Finset MatrixLabel
open scoped Classical
noncomputable section
namespace MatrixProb

variable {s m d k N L : ℕ} {c ρ C : ℝ} {G : Schedule s c}

structure Plan (s : ℕ) (c ρ C : ℝ) : Prop where
  side : 10 ≤ s
  even : Even s
  nonneg : 0 ≤ c
  positive : 0 < ρ
  unit : ρ ≤ 1
  size : 512 ≤ s*(c*ρ)
  atom : 1 ≤ C

structure Ready (G : Schedule s c) (ρ C : ℝ) (m : ℕ) : Prop extends Plan s c ρ C where
  first : G.first ≤ fourthCap (ρ*m/4)
  low : 64 ≤ fourthCap (ρ*m/4)
  scale : 8*c ≤ (s:ℝ)*fourthCap (ρ*m/4)
  high : 128 ≤ fourthCap m
  length : 2*allowance s ≤ fourthCap m ^ 3
  price : ∃ g : ℕ, charge C s ≤ (2:ℝ)^g ∧ (5+g)*16*s ≤ fourthCap m ^ 3

theorem ready_late (G : Schedule s c) (h : Plan s c ρ C) :
    ∃ start : ℕ, ∀ m ≥ start, Ready G ρ C m := by
  obtain ⟨g,hg⟩ := pow_unbounded_of_one_lt (charge C s) (show (1:ℝ) < 2 by norm_num)
  let A := max (max G.first 64) ⌈8*c⌉₊
  let B := max (max 128 (2*allowance s)) ((5+g)*16*s)
  obtain ⟨z,hz⟩ := exists_nat_gt (4*(A:ℝ)^4/ρ)
  refine ⟨max z (B^4),?_⟩
  intro m hm
  obtain ⟨hz',hb⟩ := max_le_iff.mp hm
  have hρ := h.positive
  have ha : A ≤ fourthCap (ρ*m/4) := by
    rw [le_fourthCap (by positivity)]
    have hl := (div_lt_iff₀ hρ).mp (hz.trans_le (Nat.cast_le.mpr hz'))
    linarith only [hl]
  have hb' : B ≤ fourthCap m := (le_fourthCap (Nat.cast_nonneg _)).mpr (by exact_mod_cast hb)
  have hb3 := hb'.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  dsimp only [A] at ha
  dsimp only [B] at hb' hb3
  simp only [max_le_iff] at ha hb' hb3
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from (by have := h.side; omega))
  have hsc : 8*c ≤ (fourthCap (ρ*m/4):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ha.2)
  exact ⟨h,ha.1.1,ha.1.2,hsc.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hs1),
    hb'.1.1,hb3.1.2,⟨g,hg.le,hb3.2⟩⟩

theorem cap_fourth (m : ℕ) : fourthCap m ^ 4 ≤ m := by
  have h : (fourthCap m:ℝ)^4 ≤ m := (le_fourthCap (Nat.cast_nonneg _)).mp le_rfl
  exact_mod_cast h

theorem Ready.large (h : Ready G ρ C m) : 128 ≤ m := by
  exact h.high.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (cap_fourth m))

theorem Ready.exp (h : Ready G ρ C m) : m ≤ 2^fourthCap m := by
  let t := fourthCap m
  have ht : 128 ≤ t := h.high
  have h1 : m < (t+1)^4 := by exact_mod_cast cap_upper (Nat.cast_nonneg (α:=ℝ) m)
  have ht' : t+1 ≤ t^2 := by nlinarith
  have h2 := h1.le.trans (Nat.pow_le_pow_left ht' 4)
  rw [← pow_mul] at h2
  exact (h2.trans (Nat.pow_le_pow_right (by omega) (by decide : 2*4 ≤ 10))).trans (poly ht)

instance scheduled_prime (G : Schedule s c) (i : Fin L) : Fact (scheduled G i).Q.Prime :=
  ⟨(scheduled_regular G i).prime⟩

theorem Ready.weight (h : Ready G ρ C m) (hL : 0 < L) (hm : m < L) :
    (2:ℝ)^(c*ρ*m/5) ≤ (∏ i ∈ band hL ρ m, ((scheduled G i).Q:ℝ))^s :=
  scheduled_weight G hL hm (by have := h.side; omega) h.nonneg h.positive.le h.unit h.first h.low

/-- Cardinal bounds do not depend on the enumeration chosen for a
function type. In particular, the abstract and concrete instances for
finite products may use different decisions of equality. -/
theorem card_transport {Ω : Type*} {A B : Fintype Ω} {x p : ℝ}
    (h : x ≤ p * (@Fintype.card Ω A:ℝ)) : x ≤ p * (@Fintype.card Ω B:ℝ) := by
  rw [Subsingleton.elim B A]
  exact h

variable {σ X : Type*} [Fintype σ]

set_option maxHeartbeats 500000 in
theorem ready_bound (h : Ready G ρ C m) (hσ : Fintype.card σ = s)
    (hL : 0 < L) (hm : m < L) (hn : 2^m*m^2 ≤ N) :
    ((exceptional (σ := σ) (N := N) (scheduled G) Fin.val (band hL ρ m) m).card : ℝ) ≤
      1 / ((m:ℝ)*(m+1)) * Fintype.card (Fin L → Draw σ (Fin N)) := by
  subst s
  have hs : 0 < Fintype.card σ := by have := h.side; omega
  have hr := scheduled_range G hL hm (by have := h.large; omega)
    hs h.positive.le h.unit h.first h.scale
  have hl := band_small h.length (cap_fourth m) (band_card hL h.positive.le h.unit (m := m))
  have hw : (2:ℝ)^(96*m) ≤
      (∏ i ∈ band hL ρ m, (wt (scheduled G) i:ℝ))^(Fintype.card σ ^ 2) := by
    unfold wt
    exact weight_large h.size (h.weight hL hm)
  have hb := exceptional_bound (σ := σ) (m := m) (N := N) (scheduled G) Fin.val
    (band hL ρ m) h.large h.side h.even
    (fun i _ => (scheduled_regular G i).P_high) hr hn hl hw
  exact card_transport hb

/-- Relative frequency estimate with an arbitrary start set U and any
map from those starts into the real progression coordinate. -/
theorem ready_repeats (h : Ready G ρ C m) (hσ : Fintype.card σ = s)
    (hL : 0 < L) (hm : m < L) (hd : 2^(m-1) < d ∧ d ≤ 2^m)
    (hk : 1 ≤ k) (hk' : k ≤ m^2)
    {ω : Fin L → Draw σ (Fin N)} (U : Finset X) (n : X → ℝ)
    (hω : ω ∉ exceptional (scheduled G) Fin.val (band hL ρ m) m)
    (ha : ∀ a < k, Atoms (scheduled G) Fin.val (band hL ρ m) ω U n d a C) :
    ((repeats (scheduled G) Fin.val (band hL ρ m) ω U n d k).card : ℝ) *
      (2:ℝ)^(c*ρ*m/3200) ≤ U.card := by
  subst s
  obtain ⟨g,hg,hg'⟩ := h.price
  have ha' := zero_le_one.trans (charge_one h.atom (Fintype.card σ))
  have hh := charge_small (by have := h.high; omega : 1 ≤ fourthCap m) (cap_fourth m)
    (band_card hL h.positive.le h.unit (m := m)) hg'
  have hp := price_bound (by have := h.side; omega : 0 < Fintype.card σ)
    h.size (h.weight hL hm) ha' hg hk' h.exp hh
  exact repeated_bound _ _ _ ω U n hω hd hk hk' h.even h.atom (by positivity)
    (fun i _ => (scheduled_regular G i).F_high) hp ha

#print axioms ready_late
#print axioms ready_bound
#print axioms ready_repeats
end MatrixProb
