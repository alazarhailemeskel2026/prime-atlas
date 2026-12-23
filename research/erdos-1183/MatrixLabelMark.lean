import MatrixLabelSample
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Option

/-!
# Matrix marking witnesses and canonical omissions

The integer tolerance is exactly equivalent to the circle-distance test
of Section 11. The finite lexicographic minimum gives a canonical witness
whenever a mark is present. A nonzero witness omits at most one position,
and the entire class has at most (k+2)^n possibilities on n indices.
-/

set_option autoImplicit false

namespace MatrixLabel
open Finset
noncomputable section

variable {α σ ι : Type*} {k T : ℕ}

/-- The three cases are unmarked, marked without an omitted position,
and marked with one omitted position. -/
abbrev Class (k : ℕ) := Option (Option (Fin k))

theorem class_cost [Fintype ι] (P : α → Prop) (g : α → ι → Class k) :
    Cost P g ((k+2)^Fintype.card ι) := by
  apply Cost.power
  exact fun _ => ⟨univ,by simp [Class],fun _ _ => mem_univ _⟩

namespace Scale
variable (S : Scale)

def tolerance : ℕ := Nat.sqrt (S.Q ^ 2 / S.P)

/-- A modular error whose distance to zero is at most 1/√P in circle units. -/
def Near (x : ℤ) : Prop :=
  ∃ e : ℤ, |e| ≤ (S.tolerance : ℤ) ∧ x ≡ e [ZMOD (S.Q : ℤ)]

theorem tolerance_iff (e : ℤ) :
    |e| ≤ (S.tolerance : ℤ) ↔ |(e : ℝ)| ≤ (S.Q : ℝ) / Real.sqrt S.P := by
  have hp : 0 < (S.P : ℝ) := by exact_mod_cast S.ppos
  have hs := Real.sqrt_pos.mpr hp
  have he : |(e : ℝ)| = (e.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs,Int.cast_natCast]
  rw [← Int.natCast_natAbs,Int.ofNat_le,tolerance,Nat.le_sqrt',Nat.le_div_iff_mul_le S.ppos,
    he,le_div_iff₀ hs]
  conv_rhs => rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt hp.le]
  norm_cast

theorem near_iff (x : ℤ) :
    S.Near x ↔ ∃ z : ℤ, |(x : ℝ) / S.Q - z| ≤ 1 / Real.sqrt S.P := by
  have hq : 0 < (S.Q : ℝ) := by exact_mod_cast S.qpos
  have h (z : ℤ) :
      |(x : ℝ) / S.Q - z| ≤ 1 / Real.sqrt S.P ↔ |x - S.Q*z| ≤ (S.tolerance : ℤ) := by
    have he : (x : ℝ) / S.Q - z = ((x - S.Q*z : ℤ) : ℝ) / S.Q := by
      push_cast
      rw [sub_div,mul_div_cancel_left₀ _ hq.ne']
    rw [he,abs_div,abs_of_pos hq,div_le_iff₀ hq,tolerance_iff,div_mul_eq_mul_div,one_mul]
  constructor
  · rintro ⟨e,he,hm⟩
    obtain ⟨z,hz⟩ := Int.modEq_iff_add_fac.mp hm.symm
    exact ⟨z,(h z).mpr (by rwa [hz,add_sub_cancel_right])⟩
  · rintro ⟨z,hz⟩
    exact ⟨x-S.Q*z,(h z).mp hz,(Int.modEq_iff_add_fac.mpr ⟨z,(sub_add_cancel _ _).symm⟩).symm⟩

def width (T : ℕ) := 4*T*S.F

structure Witness (T : ℕ) (x h : σ → ℤ) (w : ℤ × ℤ) : Prop where
  first : |w.1| ≤ (S.width T : ℤ)
  second : |w.2| ≤ (S.width T : ℤ)
  nonzero : w.1 ≠ 0 ∨ w.2 ≠ 0
  near : ∀ l, S.Near (w.1 * x l + w.2 * h l)

def pool (T : ℕ) (x h : σ → ℤ) : Finset (ℤ ×ₗ ℤ) := by
  classical
  let I := Icc (-(S.width T : ℤ)) (S.width T : ℤ)
  exact ((I ×ˢ I).image toLex).filter fun w => S.Witness T x h (ofLex w)

theorem mem_pool (T : ℕ) (x h : σ → ℤ) (w : ℤ ×ₗ ℤ) :
    w ∈ S.pool T x h ↔ S.Witness T x h (ofLex w) := by
  classical
  refine ⟨fun hw => (mem_filter.mp hw).2,fun hw => mem_filter.mpr ⟨?_,hw⟩⟩
  exact mem_image.mpr ⟨ofLex w,mem_product.mpr
    ⟨mem_Icc.mpr (abs_le.mp hw.first),mem_Icc.mpr (abs_le.mp hw.second)⟩,rfl⟩

theorem Witness.unique {x h : σ → ℤ} {w : ℤ × ℤ} (hw : S.Witness T x h w)
    {i j : Fin k} (hi : w.2 = i.val * w.1) (hj : w.2 = j.val * w.1) : i = j := by
  have hn : w.1 ≠ 0 := by
    intro hz
    exact hw.nonzero.resolve_left (not_not.mpr hz) (by rw [hi,hz,mul_zero])
  apply Fin.ext
  exact_mod_cast mul_right_cancel₀ hn (hi.symm.trans hj)

def omitAt (k : ℕ) (w : ℤ × ℤ) : Option (Fin k) := by
  classical
  exact if h : ∃ i : Fin k, w.2 = i.val*w.1 then some h.choose else none

def mark (T k : ℕ) (x h : σ → ℤ) : Class k := by
  classical
  exact if hp : (S.pool T x h).Nonempty then some (omitAt k (ofLex ((S.pool T x h).min' hp)))
    else none

theorem unmarked_iff (T k : ℕ) (x h : σ → ℤ) :
    S.mark T k x h = none ↔ ¬ ∃ w, S.Witness T x h w := by
  classical
  have hp : (S.pool T x h).Nonempty ↔ ∃ w, S.Witness T x h w :=
    ⟨fun ⟨w,hw⟩ => ⟨ofLex w,(S.mem_pool _ _ _ _).mp hw⟩,
      fun ⟨w,hw⟩ => ⟨toLex w,(S.mem_pool _ _ _ _).mpr hw⟩⟩
  unfold mark
  split <;> simp_all

theorem active_witness {x h : σ → ℤ} (i : Fin k)
    (hm : S.mark T k x h ≠ none) (hn : S.mark T k x h ≠ some (some i)) :
    ∃ w, S.Witness T x h w ∧ w.2 - i.val*w.1 ≠ 0 := by
  classical
  unfold mark at hm hn
  split at hm
  next hp =>
    rw [dif_pos hp] at hn
    let w := ofLex ((S.pool T x h).min' hp)
    have hw : S.Witness T x h w := (S.mem_pool _ _ _ _).mp (min'_mem _ _)
    refine ⟨w,hw,sub_ne_zero.mpr ?_⟩
    intro hi
    have he : ∃ j : Fin k, w.2 = j.val*w.1 := ⟨i,hi⟩
    apply hn
    change some (omitAt k w) = some (some i)
    unfold omitAt
    rw [dif_pos he, hw.unique S he.choose_spec hi]
  next => exact (hm rfl).elim

end Scale

#print axioms Scale.near_iff
#print axioms Scale.active_witness
#print axioms class_cost

end
end MatrixLabel
