import PilotRegularLengths
import PilotRegularWindows
import LevelProductSupport

/-!
# Packing translated moving factors

For an indexed family of cells satisfying the two combinatorial
hypotheses, choose any persistent support point on each cell.
The resulting projected intervals obey both length bounds. Applying
the analytic estimate gives the weighted packing inequality with
absolute constant 21172, including arbitrary individual translations
by at most each moving length. The zero-displacement form is stated
directly in the language of the mask induction.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotRegular

open WeightedPoset WeightedLevel LevelProduct PilotTransfer MaskInduction
namespace Cells

variable {P : Type} [Fintype P] [PartialOrder P] {a : P → ℕ}
  {f : ℕ → Cell P} {S : Finset ℕ} {b r : ℕ} {s : ℤ} {I : Window}
  {e : ℕ → ℤ} {F G : Profile → ℝ} {Q : Profile}

/-- The unshifted moving window on a cell of a candidate with rank offset s. -/
def moving (a : P → ℕ) (s : ℤ) (c : Cell P) : Window :=
  ⟨s + center a c, len a c⟩

theorem projection_inside {c : Cell P} {x : ℤ} (h₀ : I.l ≤ s)
    (h₁ : s + mass a univ < I.l + I.n) (hx : x ∈ supportZ a c.H) :
    ((moving a s c).move x).points ⊆ I.points := by
  obtain ⟨L,hl,rfl⟩ := mem_supportZ.mp hx
  have hm := base_le a (mem_local.mp hl).1
  intro z hz
  simp only [Window.mem_points, Window.move, moving, len] at hz ⊢
  omega

/-- The two length bounds hold for every individual choice of support points. -/
theorem Data.projected (h : Data a S f b) (h₀ : I.l ≤ s)
    (h₁ : s + mass a univ < I.l + I.n)
    (he : ∀ i ∈ S, e i ∈ supportZ a (f i).H) :
    LengthBounds S (fun i => (moving a s (f i)).move (e i)) I b := by
  refine ⟨fun _ _ => Nat.succ_pos _, fun i hi => projection_inside h₀ h₁ (he i hi), ?_, ?_⟩
  · exact (h.lengths (H := univ) (fun _ _ => subset_univ _)).trans
      (Nat.mul_le_mul_left _ (show mass a univ ≤ I.n by omega))
  intro D hd u v hbox
  let W := fun i => (moving a s (f i)).move (e i)
  have hr (i : ℕ) (hi : i ∈ D) : len a (f i) ≤ (Icc u v).card := by
    have hh : (W i).points.card ≤ (Icc u v).card := card_le_card (hbox i hi)
    rw [Window.card_points] at hh
    exact hh
  have sel (i : ℕ) : ∃ L ⊆ (f i).H, i ∈ D → (mass a L : ℤ) = e i := by
    by_cases hi : i ∈ D
    · obtain ⟨L,hl,he'⟩ := mem_supportZ.mp (he i (hd hi))
      exact ⟨L, (mem_local.mp hl).1, fun _ => he'⟩
    · exact ⟨∅, empty_subset _, fun hm => (hi hm).elim⟩
  choose L hL hmass using sel
  have hleft (i : ℕ) (hi : i ∈ D) :
      s + center a (f i) + (mass a (L i) : ℤ) ∈ Icc u v := by
    rw [hmass i hi]
    have hp : 0 < (W i).n := Nat.succ_pos _
    have hm : (W i).l ∈ (W i).points := Window.mem_points.mpr ⟨le_rfl,by omega⟩
    exact hbox i hi hm
  apply (h.restrict hd).local_bound hr (fun i _ => hL i)
  intro i hi j hj
  have hmax := (mem_Icc.mp (hleft i hi)).2
  have hmin := (mem_Icc.mp (hleft j hj)).1
  rw [Int.card_Icc]
  omega

/-- Weighted packing for arbitrary common and individual translates. -/
theorem Data.shifted (h : Data a S f b) (h₀ : I.l ≤ s)
    (h₁ : s + mass a univ < I.l + I.n)
    (he : ∀ i ∈ S, e i ∈ supportZ a (f i).H)
    (hr : 0 < r) (hg : RegularAt F G r Q)
    (x : ℤ) (η : ℕ → ℤ) (hη : ∀ i ∈ S, |η i| ≤ len a (f i)) :
    (∑ i ∈ S, ((((moving a s (f i)).move (e i)).move x).move (η i)).weight (orbit G Q)) ≤
      21172*((b:ℝ)+1)*(2:ℝ)^((3/(r:ℝ))*b) * (I.move x).weight (orbit G Q) :=
  (h.projected h₀ h₁ he).shifted (by omega) hr hg x η hη

/-- The projection hypothesis for one group in the mask induction. -/
theorem Data.packed (h : Data a S f b) (h₀ : I.l ≤ s)
    (h₁ : s + mass a univ < I.l + I.n)
    {θ : Params} (hg : RegularAt F G (r₀ θ) Q) {C : ℝ} (hC : 21172 ≤ C) :
    Packed S (fun i => moving a s (f i)) (fun i => supportZ a (f i).H) I (orbit G Q)
      (C*((b:ℝ)+1)*(2:ℝ)^(packRate θ * b)) :=
  packed_of_lengths (by omega) hg hC (fun _ he => h.projected h₀ h₁ he)

#print axioms Data.projected
#print axioms Data.shifted
#print axioms Data.packed
end Cells
end PilotRegular
