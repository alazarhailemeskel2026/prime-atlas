import RealizedLabelsStages
import RealizedLabelsMarkers
import LabelPrefixBase

/-!
# A single ordered prefix alphabet and outline

The first visit of each position is the assigned marker of its slow
letter. On every later visit the index is the actual stage record.
The last stage dominates both marker horizons and every needed
window scale. These choices include the case of an empty interval.
-/

set_option autoImplicit false
open GeoLabel ForcedWord
open scoped Classical
noncomputable section

namespace RealizedLabels

variable {ε : ℝ} {D : Dimensions ε} {σ γ : Type} [Fintype σ]
  {S : Schedule} {M : Table σ γ} {N j : ℕ} {c : Config}

section
open Erdos1183.CubicLabel.Supply (modulus modulus_valid)

abbrev keys (S : Schedule) (M : Table σ γ) (N : ℕ) :=
  LabelPrefix.realized N (slow S M) modulus modulus_valid

theorem meaning (S : Schedule) (M : Table σ γ) (c : Config) (N : ℕ) :
    LabelPrefix.Meaning (keys S M N) (records S M c N).upper S M :=
  LabelPrefix.realized_meaning S M N modulus modulus_valid

theorem keys_slow (S : Schedule) (M : Table σ γ) (c : Config) (N : ℕ) :
    (keys S M N).slow = (records S M c N).slow := rfl

theorem nested (S : Schedule) (M : Table σ γ) (c : Config) (N : ℕ) :
    StageRaw.Nested (records S M c N).upper :=
  fun _ _ h _ _ e => upper_mono S M h e

theorem ordered (S : Schedule) (M : Table σ γ) (N : ℕ) :
    ∃ o : LinearOrder (Prefix S M N), letI := o; Nonempty (LabelTree.Realization (Levels S M N)) :=
  LabelTree.projected_exists (S:=S) (M:=M) (Prod.fst : Prefix S M N → Sites N (slow S M))

end

namespace Marked

variable (v : Marked D j S M c N)

/-- The base history supplies a total value off the finite stage interval. -/
def outline : StageLaw.Outline (Prefix S M N) where
  last := max N (LocalDeletion.Marker.Data.Words.horizon (records S M c N).word)
  first n := v.first ((keys S M N).slow n)
  base _ _ := false
  index := (keys S M N).site

theorem initial (n : ℕ) : v.outline.first n = v.first ((keys S M N).slow n) := rfl

theorem initial_le (n : ℕ) : v.outline.first n ≤ v.outline.last :=
  (v.result.horizon _).trans (le_max_right _ _)

theorem length : N ≤ v.outline.last := le_max_left _ _

theorem covered {m : ℕ} (hm : m ≤ N) : m < 2^v.outline.last :=
  (hm.trans v.length).trans_lt Nat.lt_two_pow_self

theorem horizon : N ≤ 2^v.outline.last := (v.covered le_rfl).le

theorem index : v.outline.index = (keys S M N).site := rfl

theorem indexed (i n : ℕ) :
    v.outline.index i n = stage N (slow S M) Erdos1183.CubicLabel.Supply.modulus
      (fun l => Erdos1183.CubicLabel.mesh (Erdos1183.CubicLabel.Supply.modulus l)) i n := rfl

end Marked

#print axioms keys
#print axioms meaning
#print axioms nested
#print axioms ordered
#print axioms Marked.initial_le
#print axioms Marked.covered
#print axioms Marked.horizon
#print axioms Marked.indexed

end RealizedLabels
