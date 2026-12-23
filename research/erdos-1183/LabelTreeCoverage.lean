import LabelTreeUpper
import LabelTreeClass
import StageLawPrice

/-!
# Per-stage product cost on the actual tagged classes

A class is taken from the upper slow coordinates at small stages and
from the full current site at larger stages. The dyadic block condition
needed for the early-stage product improves to the actual class map.
The large-stage estimate follows without a separation test.
-/

set_option autoImplicit false
open StageRaw StageLaw
open scoped Classical
noncomputable section

namespace LabelTree.Realization

variable {V L α : Type} [LinearOrder V] {U : ℝ → L → α} {f : V → L}
  (R : Realization (levels (fun r v => U r (f v)))) {m j M : ℕ}

theorem class_early (hu : Nested U) (hm : 1 ≤ m) (hj : short m j)
    (u v : V) (he : R.p ((m : ℝ) ^ (0.80 : ℝ) / 4) u =
      R.p ((m : ℝ) ^ (0.80 : ℝ) / 4) v) :
    readClass U f m j u = readClass U f m j v :=
  (early_class U f m j hj u v).mpr (R.quarter (pullback hu f) hm he)

theorem class_covers (hu : Nested U) (hc : Cheap M) (hm : M ≤ m) (j : ℕ) :
    Signing.Covers (readClass U f m j) (stageBlocks R.p (2^j)) (tau (2^j) M) (price M m j) :=
  hc.covers hm j R.nested (R.class_early hu (hc.positive.trans hm))

#print axioms class_early
#print axioms class_covers

end LabelTree.Realization
