import ForcedWordFamily
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Powerset

/-!
# Positions and finite alphabets for the pilot

A coordinate record can be an infinite tuple with dependent entries.
On an experiment interval we use the image of the positions, including
one endpoint to cover the empty experiment. This realizes the very same
equality tests on the interval. A projection can also have a type that
depends on its cutoff. Its fiber gives a single common codomain for all
cutoffs, retaining both directions of the equality test.
-/

set_option autoImplicit false

open Finset
open scoped Classical
noncomputable section

namespace RealizedLabels

variable {β γ δ : Type} {N i j : ℕ}

abbrev Sites (N : ℕ) (f : ℕ → β) := ↥((range (N+1)).image f)

def site (N : ℕ) (f : ℕ → β) (i : ℕ) : Sites N f :=
  ⟨f (min i N), mem_image.mpr ⟨min i N, mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)), rfl⟩⟩

theorem site_val (f : ℕ → β) (hi : i ≤ N) : (site N f i).val = f i :=
  congrArg f (min_eq_left hi)

theorem site_eq (f : ℕ → β) (hi : i < N) (hj : j < N) :
    site N f i = site N f j ↔ f i = f j := by
  rw [Subtype.ext_iff, site_val f hi.le, site_val f hj.le]

variable {f : ℕ → β} {g : ℕ → γ}

theorem represents (v : Sites N f) : ∃ n, n ≤ N ∧ f n = v.val := by
  obtain ⟨n, hn, e⟩ := mem_image.mp v.property
  exact ⟨n, Nat.le_of_lt_succ (mem_range.mp hn), e⟩

def rep (v : Sites N f) : ℕ := (represents v).choose

theorem rep_le (v : Sites N f) : rep v ≤ N := (represents v).choose_spec.1

theorem rep_val (v : Sites N f) : f (rep v) = v.val := (represents v).choose_spec.2

theorem site_rep (v : Sites N f) : site N f (rep v) = v :=
  Subtype.ext ((site_val f (rep_le v)).trans (rep_val v))

/-- A relation between semantic labels before restricting the alphabet. -/
def Projects (f : ℕ → β) (g : ℕ → γ) : Prop :=
  ∀ ⦃x y⦄, f x = f y → g x = g y

theorem Projects.trans {h : ℕ → δ} (a : Projects f g) (b : Projects g h) : Projects f h :=
  fun _ _ e => b (a e)

theorem Projects.rep_site (h : Projects f g) (hi : i ≤ N) :
    g (rep (site N f i)) = g i :=
  h ((rep_val (site N f i)).trans (site_val f hi))

def fiber (f : ℕ → β) (g : ℕ → γ) (v : Sites N f) : Set (Sites N f) :=
  {w | g (rep w) = g (rep v)}

theorem fiber_eq (g : ℕ → γ) {v w : Sites N f} :
    fiber f g v = fiber f g w ↔ g (rep v) = g (rep w) := by
  constructor
  · intro h
    have hv : v ∈ fiber f g v := rfl
    rw [h] at hv
    exact hv
  · intro h
    ext z
    change g (rep z) = g (rep v) ↔ g (rep z) = g (rep w)
    rw [h]

theorem Projects.fiber_site (h : Projects f g) (hi : i < N) (hj : j < N) :
    fiber f g (site N f i) = fiber f g (site N f j) ↔ g i = g j := by
  rw [fiber_eq, h.rep_site hi.le, h.rep_site hj.le]

theorem Projects.fiber_mono {l : ℕ → δ} (h : Projects g l) {v w : Sites N f}
    (e : fiber f g v = fiber f g w) : fiber f l v = fiber f l w :=
  (fiber_eq l).mpr (h ((fiber_eq g).mp e))

/-- Forgetting coordinates induces a map of the finite site types. -/
def forget (g : ℕ → γ) (v : Sites N f) : Sites N g := site N g (rep v)

theorem Projects.forget_site (h : Projects f g) (hi : i < N) :
    forget g (site N f i) = site N g i := by
  apply Subtype.ext
  rw [forget, site_val g (rep_le _), site_val g hi.le, h.rep_site hi.le]

theorem multiplicity_of_map {c : ForcedWord.Config} (r : γ → β)
    (hr : ∀ i < N, r (g i) = f i) (h : ForcedWord.Multiplicity c N f) :
    ForcedWord.Multiplicity c N g := by
  intro m x d k hm hd hf hk v
  refine (card_le_card ?_).trans (h hm hd hf hk (r v))
  intro a ha
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha, (hr _ (hf a (mem_range.mp ha))).symm.trans (congrArg r he)⟩

theorem multiplicity {c : ForcedWord.Config} (h : ForcedWord.Multiplicity c N f) :
    ForcedWord.Multiplicity c N (site N f) :=
  multiplicity_of_map Subtype.val (fun _ hi => site_val f hi.le) h

#print axioms site_eq
#print axioms Projects.fiber_site
#print axioms Projects.forget_site
#print axioms multiplicity

end RealizedLabels
