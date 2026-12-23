import StageLawArray
import MonitorListsCharge

/-!
# Reading the individual cap on a complete progression

The normalized score is evaluated only at the balance stage. Restoring
its divisor factor gives the cumulative bound on all retained positions.
The argument uses the realized progression for the trace correspondence
and the original natural-number omission mask. A masked position is
not charged at this step.
-/

set_option autoImplicit false
open Finset LabelPrefix
open MonitorLists (factor Charged incoming)
open LocalDeletion.Marker.Data (balance)
open scoped Classical
noncomputable section
namespace StageLaw.Program

variable {L V W X : Type} {N m : ℕ} {K : Keys L V N} {F : Family K W X}
  [Fintype X] (Z : Program V) {w : History ℕ V}
  {G : LabelPrefix.Group F} {tr : ℕ → V → Option Bool} {a : X} {B : ℝ} {b : Bool}

theorem ordered_cap (O : Finset ℕ)
    (ho : ∀ i < F.len (F.base a), i ∉ O ↔ F.letter (F.base a) i ∈ G.allowed (F.base a))
    (hd : F.Distinct) (ht : ∀ i ≤ balance m, i ∈ Z.stages)
    (htr : ∀ j n, n < N → tr j (K.site j n) = Z.read j n w)
    (b : Bool) :
    (∏ j ∈ Z.through m, ∏ i ∈ range (F.len (F.base a)) \ O,
      factor (1/2) b (Z.read j (F.start a + i * F.step a) w)) =
    G.Y (fun j v => factor (1/2) b (tr j v)) (F.read (balance m) a) *
      (2:ℝ)^(F.D (F.read (balance m) a)) := by
  let U := univ.filter (fun i : Fin (F.len (F.base a)) => i.val ∈ O)
  have hu (i : Fin (F.len (F.base a))) :
      i ∉ U ↔ F.letter (F.base a) i.val ∈ G.allowed (F.base a) := by
    simpa only [U,mem_filter,mem_univ,true_and] using ho i.val i.isLt
  refine Eq.trans ?_ (G.ordered_product (fun j v => factor (1/2) b (tr j v))
    hd a rfl Z.stages ht U hu)
  symm
  refine prod_congr rfl ?_
  intro j _
  apply prod_bij (fun i _ => i.val)
  · intro i hi
    exact mem_sdiff.mpr ⟨mem_range.mpr i.isLt,
      fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  · intro i _ l _ he
    exact Fin.ext he
  · intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact ⟨⟨i,mem_range.mp hi⟩,mem_sdiff.mpr
      ⟨mem_univ _,fun h => hn (mem_filter.mp h).2⟩,rfl⟩
  · intro i _
    exact congrArg (factor (1/2) b) (htr j (F.pos a i.val) (F.fits a i.val i.isLt))

theorem charged_cap (O : Finset ℕ)
    (ho : ∀ i < F.len (F.base a), i ∉ O ↔ F.letter (F.base a) i ∈ G.allowed (F.base a))
    (hd : F.Distinct) (ha : G.select (F.base a))
    (ht : ∀ i ≤ balance m, i ∈ Z.stages)
    (htr : ∀ j n, n < N → tr j (K.site j n) = Z.read j n w)
    (hc : Charged G B m (balance m) (fun j v => factor (1/2) b (tr j v))) :
    (∏ j ∈ Z.through m, ∏ i ∈ range (F.len (F.base a)) \ O,
      factor (1/2) b (Z.read j (F.start a + i * F.step a) w)) ≤
    (2:ℝ)^(B + (4 + 8 * (balance m:ℝ)) * (m:ℝ)^(0.975:ℝ) +
      F.D (F.read (balance m) a)) := by
  rw [Z.ordered_cap O ho hd ht htr b]
  have hr : F.read (balance m) a ∈ G.R (balance m) := by
    rw [G.mem_R,F.root_read]
    exact ha
  refine (mul_le_mul_of_nonneg_right (hc.individual _ hr)
    (by positivity : (0:ℝ) ≤ 2^(F.D (F.read (balance m) a)))).trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply le_of_eq
  congr 1
  unfold incoming MonitorExp.r
  ring

#print axioms ordered_cap
#print axioms charged_cap
end StageLaw.Program
