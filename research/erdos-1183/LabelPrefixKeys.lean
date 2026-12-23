import CubicLabelCharge

/-!
# Projecting a full letter to an earlier stage

A key comprises a slow letter and the cubic phase pairs at indices 1
through i. The ambient site type may contain unused elements. Projection
is total, and its required identities concern realized sites. The same
slow letter governs both the first eligible stage and the omission rule.
-/

set_option autoImplicit false
open Finset Erdos1183.CubicLabel
open scoped Classical
noncomputable section
namespace LabelPrefix

/-- The common alphabet can be used for every i. No assumption on values
outside the tested interval is used to infer a cubic label. -/
structure Keys (L V : Type) (N : ℕ) where
  Q : ℕ → ℕ
  valid : ∀ j, Valid (Q j)
  slow : ℕ → L
  site : ℕ → ℕ → V
  forget : V → L
  drop : ∀ i x, forget (site i x) = slow x
  same : ∀ i x y, x < N → y < N →
    (site i x = site i y ↔ slow x = slow y ∧ ∀ j ∈ Icc 1 i,
      pair (Q j) (mesh (Q j)) x = pair (Q j) (mesh (Q j)) y)

namespace Keys

variable {L V : Type} {N : ℕ} (K : Keys L V N) {i j t x y : ℕ}

/-- Agreement at a later index suffices for all previous reads. -/
theorem earlier (hx : x < N) (hy : y < N) (h : K.site i x = K.site i y)
    (hj : j ≤ i) : K.site j x = K.site j y := by
  obtain ⟨hs,hp⟩ := (K.same i x y hx hy).mp h
  apply (K.same j x y hx hy).mpr
  exact ⟨hs,fun a ha => hp a (mem_Icc.mpr
    ⟨(mem_Icc.mp ha).1,(mem_Icc.mp ha).2.trans hj⟩)⟩

theorem first_eq (J : L → ℕ) (h : K.site i x = K.site i y) :
    J (K.slow x) = J (K.slow y) := by
  rw [← K.drop i x,← K.drop i y,h]

theorem zero_eq (hx : x < N) (hy : y < N) :
    K.site 0 x = K.site 0 y ↔ K.slow x = K.slow y := by
  rw [K.same 0 x y hx hy]
  simp

theorem next_eq (hx : x < N) (hy : y < N) :
    K.site (i + 1) x = K.site (i + 1) y ↔ K.site i x = K.site i y ∧
      pair (K.Q (i+1)) (mesh (K.Q (i+1))) x =
        pair (K.Q (i+1)) (mesh (K.Q (i+1))) y := by
  constructor
  · intro h
    exact ⟨K.earlier hx hy h (Nat.le_succ i),
      ((K.same _ _ _ hx hy).mp h).2 _ (mem_Icc.mpr ⟨Nat.succ_pos _, le_rfl⟩)⟩
  · rintro ⟨h,hp⟩
    obtain ⟨hs,hr⟩ := (K.same i x y hx hy).mp h
    apply (K.same _ _ _ hx hy).mpr
    refine ⟨hs,?_⟩
    intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    rcases eq_or_ne j (i+1) with rfl|hne
    · exact hp
    · exact hr j (mem_Icc.mpr ⟨hj₁,by omega⟩)

/-- Outside the realized sites the output can be chosen arbitrarily. -/
def lower (j i : ℕ) (v : V) : V :=
  if h : ∃ x, x < N ∧ K.site i x = v then K.site j h.choose else v

@[simp] theorem lower_read (hj : j ≤ i) (hx : x < N) :
    K.lower j i (K.site i x) = K.site j x := by
  have h : ∃ y, y < N ∧ K.site i y = K.site i x := ⟨x,hx,rfl⟩
  rw [lower,dif_pos h]
  exact K.earlier h.choose_spec.1 hx h.choose_spec.2 hj

@[simp] theorem forget_lower (j i : ℕ) (v : V) :
    K.forget (K.lower j i v) = K.forget v := by
  unfold lower
  split
  · rename_i h
    exact (K.drop _ _).trans ((K.drop _ _).symm.trans (congrArg K.forget h.choose_spec.2))
  · rfl

theorem lower_comp (ht : t ≤ j) (hj : j ≤ i) (hx : x < N) :
    K.lower t j (K.lower j i (K.site i x)) = K.lower t i (K.site i x) := by
  rw [K.lower_read hj hx,K.lower_read ht hx,K.lower_read (ht.trans hj) hx]

#print axioms earlier
#print axioms next_eq
#print axioms lower_read
end Keys
end LabelPrefix
