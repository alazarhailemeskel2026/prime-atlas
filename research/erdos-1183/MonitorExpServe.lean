import MonitorExpLate

/-!
# One family of raw constraints serving every class and scale

The packet chosen for one class is required to serve all realizations
of the present raw signs that satisfy its support tests. Taking unions
therefore preserves all promises. This formulation allows a different
record type in every class and different scale sets at different stages.
-/

set_option autoImplicit false
open Finset StageRaw PredictableSigns
open scoped Classical
noncomputable section
namespace MonitorExp.Late

variable {V β α : Type} [LinearOrder V] {p : ℝ → V → β}
    {m i M₀ : ℕ} {C E : ℝ}

/-- All auxiliary supports prescribed by one class are balanced.
The size follows from the marker estimate and the common cutoff. -/
def Packet.Pass (R : Packet p C E m) (x : Config V) :=
  ∀ U ∈ R.tests, Balanced U x ∧ (m:ℝ) ^ (0.998:ℝ) ≤ 2 * U.card

def Slice.Pass (S : Slice p C E m) (x : Config V) :=
  ∀ U ∈ S.tests, Balanced U x

def emptyPacket (p : ℝ → V → β) (C E : ℝ) (m : ℕ) : Packet p C E m where
  tests := ∅
  fits := by simp
  count := by
    intro v
    simp only [filter_empty,card_empty,Nat.cast_zero]
    positivity

theorem Packet.of_slice {R : Packet p C E m} {S : Slice p C E m}
    (ht : LateThreshold (K C) E M₀) (hm : M₀ ≤ m) (hsub : R.tests ⊆ S.tests)
    {x : Config V} (hx : S.Pass x) : R.Pass x := by
  intro U hu
  refine ⟨hx U (hsub hu),?_⟩
  linarith only [(R.fits U hu).marker, ht.omissions m hm]

theorem all_packets (A : Finset α)
    (ha : (A.card:ℝ) ≤ (2:ℝ) ^ (C * (m:ℝ) ^ (0.28:ℝ)))
    (ok : α → Config V → Prop)
    (one : ∀ a ∈ A, ∃ R : Packet p C E m, ∀ x, R.Pass x → ok a x)
    (hC : 0 ≤ C) (ht : LateThreshold (K C) E M₀) (hm : M₀ ≤ m) :
    ∃ S : Slice p C E m, ∀ x, S.Pass x → ∀ a ∈ A, ok a x := by
  have chooseAll : ∀ a, ∃ R : Packet p C E m, a ∈ A → ∀ x, R.Pass x → ok a x := by
    intro a
    by_cases h : a ∈ A
    · obtain ⟨R,hr⟩ := one a h
      exact ⟨R,fun _ => hr⟩
    · exact ⟨emptyPacket p C E m,fun h' => (h h').elim⟩
  choose R hr using chooseAll
  have hm' : 1 ≤ m := Nat.one_le_two_pow.trans (ht.large.trans hm)
  refine ⟨assemble A R hm' hC ha,?_⟩
  intro x hx a h
  refine hr a h x (Packet.of_slice ht hm ?_ hx)
  intro U hu
  exact mem_assemble.mpr ⟨a,h,hu⟩

/-- Every occurrence of one pair (scale, support) is served by the
same raw test. The collection is finite even if no scales are tested. -/
theorem all_scales (D : Finset ℕ)
    (hd : ∀ m ∈ D, M₀ ≤ m ∧ lateStage m = i)
    (ok : ℕ → Config V → Prop)
    (one : ∀ m ∈ D, ∃ S : Slice p C E m, ∀ x, S.Pass x → ok m x) :
    ∃ F : Finset (ℕ × Finset V),
      LateTests i M₀ (K C) E F Prod.snd Prod.fst ∧ ScaleBlocks p F Prod.snd Prod.fst ∧
      ∀ x, (∀ a ∈ F, Balanced a.2 x) → ∀ m ∈ D, ok m x := by
  have chooseAll : ∀ m, ∃ S : Slice p C E m, m ∈ D → ∀ x, S.Pass x → ok m x := by
    intro m
    by_cases hm : m ∈ D
    · obtain ⟨S,hs⟩ := one m hm
      exact ⟨S,fun _ => hs⟩
    · exact ⟨emptySlice p C E m,fun h => (hm h).elim⟩
  choose S hs using chooseAll
  refine ⟨collect D S,tests D S hd,blocks D S,?_⟩
  intro x hx m hm
  exact hs m hm x fun U hu => hx (m,U) (mem_collect.mpr ⟨hm,hu⟩)

#print axioms all_packets
#print axioms all_scales
end MonitorExp.Late
