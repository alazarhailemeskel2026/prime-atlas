import SentinelGridWindows

/-!
# Selection on arbitrary sets of possible labels

Only the union of test supports needs to be sampled. Restricting tests
to this finite subtype preserves the exact number of tested differences.
All other grid inputs receive numerator zero. Thus potential labels may
carry infinitely many future coordinates, and the same choice remains
valid for every window supplied afterwards.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelGrid
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] {F : Finset (Test V)} {q : V → ℕ}
  {T : Test V} {U : Finset V}

def used (F : Finset (Test V)) := F.biUnion Test.sites

theorem in_used (h : T ∈ F) : T.sites ⊆ used F :=
  fun _ hx => mem_biUnion.mpr ⟨T,h,hx⟩

def trim (U : Finset V) (T : Test V) : Test ↥U :=
  ⟨T.m,T.ell,T.h,U.attach.filter (fun x => x.val ∈ T.sites)⟩

theorem mem_trim {v : ↥U} : v ∈ (trim U T).sites ↔ v.val ∈ T.sites :=
  mem_filter.trans (and_iff_right (mem_attach _ _))

theorem trim_count (h : T.sites ⊆ U) : (trim U T).sites.card = T.sites.card := by
  have he : (trim U T).sites.image Subtype.val = T.sites := by
    ext v
    constructor
    · intro hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
      exact mem_trim.mp hw
    · intro hv
      exact mem_image.mpr ⟨⟨v,h hv⟩,mem_trim.mpr hv,rfl⟩
  exact (card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg card he)

theorem trim_valid (h : T.Valid q) (hu : T.sites ⊆ U) :
    (trim U T).Valid (fun v => q v.val) := by
  refine ⟨h.large,h.bins,fun v hv => h.reach _ (mem_trim.mp hv),?_,?_⟩
  · rw [trim_count hu]
    exact h.enough
  · rw [trim_count hu]
    exact h.few

theorem trim_sparse (h : Sparse F) (U : Finset V) : Sparse (F.image (trim U)) := by
  intro v m
  refine le_trans ?_ (h v.val m)
  refine le_trans (card_le_card ?_) (card_image_le (f := trim U))
  intro A hA
  obtain ⟨hA,hm⟩ := mem_filter.mp hA
  obtain ⟨hA,hv⟩ := mem_filter.mp hA
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hA
  exact mem_image.mpr ⟨T,mem_filter.mpr ⟨mem_filter.mpr ⟨hT,mem_trim.mp hv⟩,hm⟩,rfl⟩

def pad (q : V → ℕ) (U : Finset V) (X : Draw (fun v : ↥U => q v.val)) : Draw q :=
  fun v => if h : v ∈ U then X ⟨v,h⟩ else ⟨0,Nat.two_pow_pos _⟩

theorem pad_mem (q : V → ℕ) (U : Finset V) (X : Draw (fun v : ↥U => q v.val)) (v : ↥U) :
    pad q U X v.val = X v := by rw [pad,dif_pos v.property]

theorem trim_differences (hu : T.sites ⊆ U) (X : Draw (fun v : ↥U => q v.val)) :
    T.observed (pad q U X) = (trim U T).differences (fun v => q v.val) X := by
  ext r
  rw [Test.observed,Test.differences,mem_filter,mem_filter,Test.mem_hit]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h v hv
    have he := h v.val (mem_trim.mp hv)
    rw [pad_mem q U X v] at he
    exact he
  · intro h v hv
    let w : U := ⟨v,hu hv⟩
    have he := h w (mem_trim.mpr hv)
    rw [← pad_mem q U X w] at he
    exact he

theorem select (hf : Sparse F) (hv : ∀ T ∈ F, T.Valid q) :
    ∃ X : Draw q, Certified F X ∧ ∀ v ∉ used F, (X v).val = 0 := by
  let U := used F
  have hh : ∀ A ∈ F.image (trim U), A.Valid (fun v => q v.val) := by
    intro A hA
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hA
    exact trim_valid (hv T hT) (in_used hT)
  obtain ⟨X,hX⟩ := simultaneous (trim_sparse hf U) hh
  refine ⟨pad q U X,?_,?_⟩
  · intro T hT
    rw [trim_differences (in_used hT)]
    exact hX _ (mem_image_of_mem (trim U) hT)
  · intro v hv
    rw [pad,dif_neg hv]

#print axioms trim_count
#print axioms trim_valid
#print axioms trim_sparse
#print axioms trim_differences
#print axioms select

end SentinelGrid
