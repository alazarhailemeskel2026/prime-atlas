import RealizedLabels
import RealizedLabelsTicks
import GeoLabelMatrixData
import GeoLabelPacket

/-!
# The slow letter and all its upper projections

A realized slow letter includes the retained fourth-power matrix
observations, geometric readings and dyadic rounding parities. All
three are evaluated at a common position. The upper projection
restricts the same tuple to indices at least a real threshold.
The finite projected class remembers exactly equality of this tuple,
including at thresholds between consecutive integer indices.
-/

set_option autoImplicit false

open GeoLabel ForcedWord
open scoped Classical
noncomputable section

namespace RealizedLabels

variable {σ γ : Type} {N x y j : ℕ} {u v : ℝ}

/-- The retained set is independent of the frequencies and of the interval. -/
def indices (r s t ℓ : ℕ) : Prop :=
  (∃ j ≥ r, j^4 = ℓ) ∨ (∃ j ≥ s, index j = ℓ) ∨ (∃ j ≥ t, 2^j = ℓ)

structure Retained (c : Config) (S : Schedule) (M : Table σ γ) : Prop where
  matrix : ∀ j ≥ M.first, c.retained (j^4)
  geo : ∀ j ≥ S.geo, c.retained (index j)
  dy : ∀ j ≥ S.dy, c.retained (2^j)

theorem retained_of_indices {c : Config} (S : Schedule) (M : Table σ γ)
    (h : c.retained = indices M.first S.geo S.dy) : Retained c S M := by
  constructor
  · intro j hj
    rw [h]
    exact Or.inl ⟨j, hj, rfl⟩
  · intro j hj
    rw [h]
    exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
  · intro j hj
    rw [h]
    exact Or.inr (Or.inr ⟨j, hj, rfl⟩)

variable (S : Schedule) (M : Table σ γ) [Fintype σ]

abbrev Slow :=
  (∀ j, M.first ≤ j → MatrixLabel.Letter σ) ×
  (∀ j, S.geo ≤ j → GeoData (index j)) × (∀ j, S.dy ≤ j → ℤ)

def slow (n : ℕ) : Slow S M :=
  ((fun j _ => M.value n 0 0 j), (fun j _ => reading (index j) n 0 0),
   (fun j _ => bit (2^j) n 0 0))

/-- The step and origin are irrelevant to a letter once its tick is fixed. -/
private theorem value_of_tick {x d z y e w j : ℕ}
    (ht : (M.sample x d z j).grid.ticks 0 = (M.sample y e w j).grid.ticks 0) :
    M.value x d z j = M.value y e w j := by
  have hx : (M.sample x d z j).x (M.scale j) 0 = (M.sample y e w j).x (M.scale j) 0 := by
    funext t
    exact congrArg (fun n : ℤ => ⌊M.xi j t * (n:ℝ)⌋ % ((M.scale j).Q:ℤ)) ht
  have hy (a : σ) : (M.sample x d z j).Y (M.scale j) 0 a =
      (M.sample y e w j).Y (M.scale j) 0 a := by
    funext t
    exact congrArg (fun n : ℤ => ⌊M.zeta j a t * (n:ℝ)⌋ % ((M.scale j).P:ℤ)) ht
  refine Prod.ext hx (Prod.ext ?_ (congrArg (fun n : ℤ => n % 2) ht))
  funext a
  change (M.sample x d z j).z (M.scale j) 0 a = (M.sample y e w j).z (M.scale j) 0 a
  rw [MatrixLabel.Sample.z, MatrixLabel.Sample.z, hy a, hx]

/-- One matrix letter at the common position, independent of the choice of origin. -/
theorem value_at (M : Table σ γ) (x d z j : ℕ) :
    M.value (x+z*d) 0 0 j = M.value x d z j := by
  have ht : (M.sample (x+z*d) 0 0 j).grid.ticks 0 = (M.sample x d z j).grid.ticks 0 := by
    simp only [Table.sample, MatrixLabel.Grid.actual_ticks, Nat.cast_zero,
      Int.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_mul]
  exact value_of_tick M ht

theorem slow_at {α : Type} (S : Schedule) (M : Table σ γ) (x d : α → ℕ) (a : α) (z : ℕ) :
    slow S M (x a + z*d a) = (M.letters x d a z, S.extra x d a z) :=
  Prod.ext (funext fun j => funext fun _ => value_at M (x a) (d a) z j)
    (Prod.ext (funext fun j => funext fun _ => reading_at (index j) (x a) (d a) z)
      (funext fun j => funext fun _ => bit_at (2^j) (x a) (d a) z))

theorem slow_eq (x y : ℕ) : slow S M x = slow S M y ↔
    (∀ j ≥ M.first, M.value x 0 0 j = M.value y 0 0 j) ∧
    (∀ j ≥ S.geo, reading (index j) x 0 0 = reading (index j) y 0 0) ∧
    (∀ j ≥ S.dy, bit (2^j) x 0 0 = bit (2^j) y 0 0) := by
  constructor
  · intro he
    exact ⟨fun j hj => congrFun (congrFun (congrArg Prod.fst he) j) hj,
      fun j hj => congrFun (congrFun (congrArg (fun t => t.2.1) he) j) hj,
      fun j hj => congrFun (congrFun (congrArg (fun t => t.2.2) he) j) hj⟩
  · rintro ⟨hm, hg, hd⟩
    exact Prod.ext (funext fun j => funext (hm j))
      (Prod.ext (funext fun j => funext (hg j)) (funext fun j => funext (hd j)))

/-- Preserve the predicate structure of the three upper tuples. -/
def high (u : ℝ) (n : ℕ) :=
  ((fun (j : ℕ) (_ : M.first ≤ j) (_ : u ≤ ((j^4:ℕ):ℝ)) => M.value n 0 0 j),
   (fun (j : ℕ) (_ : S.geo ≤ j) (_ : u ≤ (index j:ℝ)) => reading (index j) n 0 0),
   (fun (j : ℕ) (_ : S.dy ≤ j) (_ : u ≤ ((2^j:ℕ):ℝ)) => bit (2^j) n 0 0))

theorem high_eq (u : ℝ) (x y : ℕ) : high S M u x = high S M u y ↔
    (∀ j ≥ M.first, u ≤ ((j^4:ℕ):ℝ) → M.value x 0 0 j = M.value y 0 0 j) ∧
    (∀ j ≥ S.geo, u ≤ (index j:ℝ) → reading (index j) x 0 0 = reading (index j) y 0 0) ∧
    (∀ j ≥ S.dy, u ≤ ((2^j:ℕ):ℝ) → bit (2^j) x 0 0 = bit (2^j) y 0 0) := by
  constructor
  · intro he
    exact ⟨fun j hj h => congrFun (congrFun (congrFun (congrArg Prod.fst he) j) hj) h,
      fun j hj h => congrFun (congrFun (congrFun (congrArg (fun t => t.2.1) he) j) hj) h,
      fun j hj h => congrFun (congrFun (congrFun (congrArg (fun t => t.2.2) he) j) hj) h⟩
  · rintro ⟨hm, hg, hd⟩
    exact Prod.ext (funext fun j => funext fun hj => funext (hm j hj))
      (Prod.ext (funext fun j => funext fun hj => funext (hg j hj))
        (funext fun j => funext fun hj => funext (hd j hj)))

theorem slow_high (u : ℝ) : Projects (slow S M) (high S M u) := by
  intro x y e
  obtain ⟨m,g,d⟩ := (slow_eq S M x y).mp e
  exact (high_eq S M u x y).mpr ⟨fun j h _ => m j h, fun j h _ => g j h, fun j h _ => d j h⟩

theorem high_mono (hu : u ≤ v) : Projects (high S M u) (high S M v) := by
  intro x y e
  obtain ⟨m,g,d⟩ := (high_eq S M u x y).mp e
  exact (high_eq S M v x y).mpr ⟨fun j h t => m j h (hu.trans t),
    fun j h t => g j h (hu.trans t), fun j h t => d j h (hu.trans t)⟩

def upper (u : ℝ) : Sites N (slow S M) → Set (Sites N (slow S M)) :=
  fiber (slow S M) (high S M u)

theorem upper_rep_eq (u : ℝ) {a b : Sites N (slow S M)} :
    upper S M u a = upper S M u b ↔ high S M u (rep a) = high S M u (rep b) :=
  fiber_eq (high S M u)

theorem upper_eq_le (u : ℝ) (hx : x ≤ N) (hy : y ≤ N) :
    upper S M u (site N (slow S M) x) = upper S M u (site N (slow S M) y) ↔
      high S M u x = high S M u y := by
  rw [upper_rep_eq, (slow_high S M u).rep_site hx, (slow_high S M u).rep_site hy]

theorem upper_eq (u : ℝ) (hx : x < N) (hy : y < N) :
    upper S M u (site N (slow S M) x) = upper S M u (site N (slow S M) y) ↔
      high S M u x = high S M u y :=
  (slow_high S M u).fiber_site hx hy

theorem upper_mono (hu : u ≤ v) {a b : Sites N (slow S M)}
    (h : upper S M u a = upper S M u b) : upper S M v a = upper S M v b :=
  (high_mono S M hu).fiber_mono h

variable {S M} {c : Config} {m k : ℕ}

theorem Retained.high_of_agree (r : Retained c S M) (h : Agree c u x y) :
    high S M u x = high S M u y := by
  apply (high_eq S M u x y).mpr
  refine ⟨?_,?_,?_⟩
  · intro j hj hj'
    have hp : 1 ≤ j^4 := one_le_pow₀ (M.positive.trans hj)
    have he : MatrixLabel.Grid.nearest (j^4) x = MatrixLabel.Grid.nearest (j^4) y :=
      h.round hp (r.matrix j hj) hj'
    have ht : (M.sample x 0 0 j).grid.ticks 0 = (M.sample y 0 0 j).grid.ticks 0 := by
      simp only [Table.sample, MatrixLabel.Grid.actual_ticks, Nat.cast_zero,
        Int.cast_zero, zero_mul, add_zero, he]
    exact value_of_tick M ht
  · intro j hj hj'
    exact h.reading ((by decide : 1 ≤ 6).trans (S.large j hj).lower) (r.geo j hj) hj'
  · intro j hj hj'
    exact h.bit (Nat.pow_pos (by decide)) (r.dy j hj) hj'

variable {α : Type} {P : α → Prop}

omit [Fintype σ] in
theorem Retained.table_ordinary (r : Retained c S M) (x d L : α → ℕ)
    (ho : ∀ a, P a → c.ordinary m (x a) (d a) (L a)) :
    M.Ordinary x d L m P := by
  intro a ha j hj hj' z hz w hw
  exact ordinary_ticks (ho a ha) hz hw (r.matrix j hj) hj'

omit [Fintype σ] in
theorem Retained.ordinary (r : Retained c S M) (x d : α → ℕ)
    (ho : ∀ a, P a → c.ordinary m (x a) (d a) k) :
    S.Ordinary x d m k P := by
  constructor
  · intro a ha j hj hj' i t
    rw [ticks_eq, ticks_eq]
    exact ordinary_ticks (ho a ha) i.isLt t.isLt (r.geo j hj) hj'
  · intro a ha j hj hj' i t
    rw [ticks_eq, ticks_eq]
    exact ordinary_ticks (ho a ha) i.isLt t.isLt (r.dy j hj) hj'

#print axioms slow_at
#print axioms slow_eq
#print axioms high_eq
#print axioms upper_eq
#print axioms upper_mono
#print axioms Retained.high_of_agree
#print axioms Retained.table_ordinary
#print axioms Retained.ordinary

end RealizedLabels
