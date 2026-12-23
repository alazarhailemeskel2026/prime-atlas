import MatrixFreqExpand
import MatrixFreqSelection

/-!
# Restoring the constant terms one scale at a time

Taking the smallest scale in a suffix separates its selected nonconstant
part from its mean times the next suffix product. This deterministic
argument lets a *single sum* of normalized errors control all choices
of tests, including those which omit some scales.
-/

set_option autoImplicit false

universe u v w
namespace MatrixFreq
noncomputable section
open Finset

private def liftTail {T : Finset ℕ} {l : ℕ} (j : T.erase l) : T :=
  ⟨j.val,(mem_erase.mp j.property).2⟩

private theorem factor {T : Finset ℕ} {l : ℕ} {M : Type*} [CommMonoid M]
    (hl : l ∈ T) (f : T → M) :
    (∏ j : T, f j) = f ⟨l,hl⟩ * ∏ j : T.erase l, f (liftTail j) := by
  rw [← mul_prod_erase _ _ (mem_univ (⟨l,hl⟩ : T))]
  congr 1
  symm
  refine prod_bij (fun j _ => liftTail j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    exact fun e => (mem_erase.mp j.property).1 (congrArg Subtype.val e)
  · intro j _ k _ he
    exact Subtype.ext (congrArg (fun x : T => x.val) he)
  · intro j hj
    have h : j.val ≠ l := fun e => (mem_erase.mp hj).1 (Subtype.ext e)
    exact ⟨⟨j.val,mem_erase.mpr ⟨h,j.property⟩⟩,mem_univ _,rfl⟩

namespace Catalog

variable {κ : Type v} (C : Catalog.{u,v,w} κ) {S T : Finset ℕ} {l m U N : ℕ}

/-- Restrict a choice of tests by deleting the scale l. -/
def tail (c : C.Pick T) (l : ℕ) : C.Pick (T.erase l) := fun j => c (liftTail j)

theorem budget_split (c : C.Pick T) (hl : l ∈ T) :
    C.budget T c = C.M l (c ⟨l,hl⟩) * C.budget (T.erase l) (C.tail c l) :=
  factor hl (fun j : T => C.M j.val (c j))

variable [Fintype κ] {ι : Type*}

theorem budget_pos (h : C.Valid S m U) (ht : T ⊆ S) (c : C.Pick T) :
    0 < C.budget T c :=
  prod_pos fun j _ => h.mpos _ (ht j.property) _

theorem output_split (c : C.Pick T) (hl : l ∈ T) (idx : ℕ → ι)
    (z : Space ι κ N) (x : ℝ) :
    C.output T c idx z x = C.wave c l idx z x +
      (C.test l (c ⟨l,hl⟩)).mean * C.output (T.erase l) (C.tail c l) idx z x := by
  let f (j : T) := (C.test j.val (c j)).value (fun i => x * C.theta idx z j.val i)
  let g (j : T) := if j.val = l then f j - (C.test j.val (c j)).mean else f j
  change (∏ j : T, f j) = (∏ j : T, g j) +
    (C.test l (c ⟨l,hl⟩)).mean * ∏ j : T.erase l, f (liftTail j)
  have h : (∏ j : T.erase l, g (liftTail j)) = ∏ j : T.erase l, f (liftTail j) :=
    prod_congr rfl fun j _ => if_neg (mem_erase.mp j.property).1
  have hg : g ⟨l,hl⟩ = f ⟨l,hl⟩ - (C.test l (c ⟨l,hl⟩)).mean := if_pos rfl
  rw [factor hl f,factor hl g,h,hg]
  ring

private theorem cumulative (h : C.Valid S m U) (idx : ℕ → ι) (z : Space ι κ N)
    (e : ℕ → ℝ) (d D b : ℕ) (t : ℝ)
    (hw : ∀ l ∈ S, ∀ c : C.Pick (suffix S l),
      ‖∑ i ∈ residue d D b, C.wave c l idx z (t+i)‖ ≤
        ((residue d D b).card:ℝ) * C.budget (suffix S l) c * e l)
    (T : Finset ℕ) (ht : T ⊆ S) (hu : ∀ j ∈ T, suffix S j ⊆ T) (c : C.Pick T) :
    ‖∑ i ∈ residue d D b, C.output T c idx z (t+i)‖ ≤
      ((residue d D b).card:ℝ) * C.budget T c * (1 + ∑ j ∈ T, e j) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hn : T.Nonempty
    · let l := T.min' hn
      have hl : l ∈ T := T.min'_mem hn
      have hs := ht hl
      have he : T = suffix S l := Subset.antisymm
        (fun j hj => mem_filter.mpr ⟨ht hj,T.min'_le _ hj⟩) (hu l hl)
      have hw' : ∀ y : C.Pick T,
          ‖∑ i ∈ residue d D b, C.wave y l idx z (t+i)‖ ≤
            ((residue d D b).card:ℝ) * C.budget T y * e l := by
        rw [he]
        exact hw l hs
      have hu' : ∀ j ∈ T.erase l, suffix S j ⊆ T.erase l := by
        intro j hj k hk
        obtain ⟨hne,hj'⟩ := mem_erase.mp hj
        have hjk : j ≤ k := (mem_filter.mp hk).2
        have hlj : l < j := lt_of_le_of_ne (T.min'_le _ hj') (Ne.symm hne)
        exact mem_erase.mpr ⟨(hlj.trans_le hjk).ne', hu j hj' hk⟩
      have hi := ih (T.erase l) (erase_ssubset hl) ((erase_subset _ _).trans ht) hu' (C.tail c l)
      simp_rw [C.output_split c hl]
      rw [sum_add_distrib,← mul_sum]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      apply (add_le_add (hw' c)
        (mul_le_mul (h.mean l hs _) hi (norm_nonneg _) (h.mpos l hs _).le)).trans
      rw [C.budget_split c hl,← add_sum_erase T e hl]
      exact le_of_eq (by ring)
    · have he := not_nonempty_iff_eq_empty.mp hn
      subst T
      simp [output,budget]

theorem good_of_errors (h : C.Valid S m U) (idx : ℕ → ι) (z : Space ι κ N)
    (e : ℕ → ℝ) (he : (∑ l ∈ S, e l) ≤ 1)
    (hw : ∀ l ∈ S, ∀ (c : C.Pick (suffix S l)) (D d b : ℕ) (t : ℝ),
      0 < D → D ≤ U → D ≤ d → (2:ℕ)^m ≤ 2*d →
        ‖∑ i ∈ residue d D b, C.wave c l idx z (t+i)‖ ≤
          ((residue d D b).card:ℝ) * C.budget (suffix S l) c * e l) :
    C.Good S m U idx z := by
  intro c D d b t hD hU hd hm
  apply (C.cumulative h idx z e d D b t
    (fun l hl y => hw l hl y D d b t hD hU hd hm)
    S Subset.rfl (fun _ _ => filter_subset _ _) c).trans
  have hp := C.budget_pos h Subset.rfl c
  calc
    _ ≤ ((residue d D b).card:ℝ) * C.budget S c * 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [he]) (by positivity)
    _ = _ := by ring

#print axioms output_split
#print axioms good_of_errors
end Catalog
end
end MatrixFreq