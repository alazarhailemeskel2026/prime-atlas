import LevelProductCentral

/-!
# Integral rank supports and moving-factor masks

The local supports agree with the supports of the induced orders,
regarded as finite sets of integers. The central choices give a translate
of a sum of supports. In every product the full support and both
endpoints yield tests on the moving factor, even after rebasing the mask.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

variable {P : Type} [PartialOrder P] {W H Q I K : Finset P} {x y z : ℤ}

def sums (X Y : Finset ℤ) : Finset ℤ :=
  (X ×ˢ Y).image (fun p => p.1 + p.2)

theorem mem_sums {X Y : Finset ℤ} : z ∈ sums X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x+y = z := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hm,he⟩ := mem_image.mp h
    exact ⟨x,(mem_product.mp hm).1,y,(mem_product.mp hm).2,he⟩
  · rintro ⟨x,hx,y,hy,he⟩
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,he⟩

def supportZ (a : P → ℕ) (W : Finset P) : Finset ℤ :=
  (localIdeals W).image (fun I => (mass a I : ℤ))

theorem mem_supportZ {a : P → ℕ} :
    z ∈ supportZ a W ↔ ∃ I ∈ localIdeals W, (mass a I : ℤ) = z := mem_image

theorem supportZ_eq (a : P → ℕ) (W : Finset P) :
    supportZ a W = (support (fun p : W => a p.val)).image (fun u : ℕ => (u : ℤ)) := by
  rw [support,image_image]
  ext z
  rw [mem_supportZ,mem_image]
  constructor
  · rintro ⟨I,hi,rfl⟩
    refine ⟨_,local_piece hi,?_⟩
    change (mass (fun p : W => a p.val) (piece W I) : ℤ) = _
    rw [← spread_mass, spread_piece (mem_local.mp hi).1]
  · rintro ⟨C,hc,rfl⟩
    exact ⟨spread C,spread_local hc,congrArg (fun u : ℕ => (u : ℤ)) (spread_mass a C)⟩

theorem supportZ_bounds (a : P → ℕ) (ha : ∀ p, 0 < a p) (W : Finset P) :
    W.card + 1 ≤ (supportZ a W).card ∧ (supportZ a W).card ≤ J W := by
  have hinj : Function.Injective (fun u : ℕ => (u : ℤ)) := by
    intro u v he
    exact Int.ofNat_injective he
  rw [supportZ_eq,card_image_of_injective _ hinj]
  obtain ⟨h₁,h₂,_⟩ := induced_support a ha W
  exact ⟨h₁,h₂⟩

theorem supportZ_range {a : P → ℕ} (hz : z ∈ supportZ a W) :
    0 ≤ z ∧ z ≤ mass a W := by
  obtain ⟨I,hi,rfl⟩ := mem_supportZ.mp hz
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (mass_mono a (mem_local.mp hi).1)⟩

theorem local_empty (W : Finset P) : ∅ ∈ localIdeals W :=
  mem_local.mpr ⟨empty_subset _,fun _ _ _ hy _ => (notMem_empty _ hy).elim⟩

theorem local_full (W : Finset P) : W ∈ localIdeals W :=
  mem_local.mpr ⟨Subset.rfl,fun _ _ hx _ _ => hx⟩

theorem supportZ_endpoints (a : P → ℕ) (W : Finset P) :
    0 ∈ supportZ a W ∧ (mass a W : ℤ) ∈ supportZ a W :=
  ⟨mem_supportZ.mpr ⟨∅,local_empty _,by simp [mass]⟩,
    mem_supportZ.mpr ⟨W,local_full _,rfl⟩⟩

/-- The shift is exactly the total mass of required predecessors. -/
theorem central_translate {a : P → ℕ} (hv : OrderConvex H) (hh : H ⊆ W)
    (hx : x ∈ supportZ a H) (hy : y ∈ supportZ a (Free W H)) :
    (mass a (Pre W H) : ℤ) + x + y ∈ supportZ a W := by
  obtain ⟨I,hi,rfl⟩ := mem_supportZ.mp hx
  obtain ⟨K,hk,rfl⟩ := mem_supportZ.mp hy
  refine mem_supportZ.mpr ⟨_,central_local hv hh hi hk,?_⟩
  rw [central_mass a hi hk,Int.natCast_add,Int.natCast_add]

theorem mask_translate {a : P → ℕ} {T : Finset ℤ} (hv : OrderConvex H) (hh : H ⊆ W)
    (hx : x ∈ sums T (supportZ a H)) (hy : y ∈ supportZ a (Free W H)) :
    (mass a (Pre W H) : ℤ) + x + y ∈ sums T (supportZ a W) := by
  obtain ⟨t,ht,u,hu,rfl⟩ := mem_sums.mp hx
  exact mem_sums.mpr ⟨t,ht,_,central_translate hv hh hu hy,by omega⟩

theorem supportZ_union (a : P → ℕ) (h : Parallel H Q) :
    supportZ a (H ∪ Q) = sums (supportZ a H) (supportZ a Q) := by
  have add (I K : Finset P) (hi : I ∈ localIdeals H) (hk : K ∈ localIdeals Q) :
      (mass a (I ∪ K) : ℤ) = mass a I + (mass a K : ℤ) := by
    have hd := h.disjoint.mono (mem_local.mp hi).1 (mem_local.mp hk).1
    rw [mass,sum_union hd,Int.natCast_add]
    rfl
  ext z
  rw [mem_sums]
  constructor
  · intro hz
    obtain ⟨I,hi,rfl⟩ := mem_supportZ.mp hz
    have hiH := local_restrict (show H ⊆ H ∪ Q from subset_union_left) hi
    have hiQ := local_restrict (show Q ⊆ H ∪ Q from subset_union_right) hi
    refine ⟨_,mem_supportZ.mpr ⟨_,hiH,rfl⟩,_,mem_supportZ.mpr ⟨_,hiQ,rfl⟩,?_⟩
    rw [← add _ _ hiH hiQ,← inter_union_distrib_left,inter_eq_left.mpr (mem_local.mp hi).1]
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨I,hi,rfl⟩ := mem_supportZ.mp hx
    obtain ⟨K,hk,rfl⟩ := mem_supportZ.mp hy
    exact mem_supportZ.mpr ⟨_,local_union h hi hk,add _ _ hi hk⟩

namespace Factor
variable [Fintype P] {L R : Finset P} (h : Factor L R H Q)
include h

theorem ranks (a : P → ℕ) (s : ℤ) :
    (interval L R).image (rank s a) =
      (sums (supportZ a H) (supportZ a Q)).image (fun z => rank s a L + z) := by
  ext z
  constructor
  · intro hz
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨C,hc,E,he,rfl⟩ := h.iff_fill.mp hi
    refine mem_image.mpr ⟨_,mem_sums.mpr ⟨_,mem_supportZ.mpr ⟨_,hc,rfl⟩,
      _,mem_supportZ.mpr ⟨_,he,rfl⟩,rfl⟩,?_⟩
    rw [h.fill_rank hc he,add_assoc]
  · intro hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sums.mp hu
    obtain ⟨I,hi,rfl⟩ := mem_supportZ.mp hx
    obtain ⟨K,hk,rfl⟩ := mem_supportZ.mp hy
    exact mem_image.mpr ⟨_,h.assemble hi hk,by rw [h.fill_rank hi hk,add_assoc]⟩

theorem mask {a : P → ℕ} {s : ℤ} {T : Finset ℤ} {Y : Set ℤ}
    (htest : ∀ I ∈ ideals P, ∀ t ∈ T, rank s a I + t ∈ Y)
    (hk : K ∈ localIdeals Q) (hz : z ∈ sums T (supportZ a H)) :
    rank s a L + mass a K + z ∈ Y := by
  obtain ⟨t,ht,x,hx,rfl⟩ := mem_sums.mp hz
  obtain ⟨I,hi,rfl⟩ := mem_supportZ.mp hx
  have hy := htest _ (mem_interval.mp (h.assemble hi hk)).1 t ht
  rw [h.fill_rank hi hk] at hy
  convert hy using 1
  omega

theorem rebase {a : P → ℕ} {s b : ℤ} {T : Finset ℤ} {Y : Set ℤ}
    (htest : ∀ I ∈ ideals P, ∀ t ∈ T, rank s a I + t ∈ Y)
    (hk : K ∈ localIdeals Q) (hz : z ∈ sums T (supportZ a H)) :
    rank s a L + b + mass a K + (z-b) ∈ Y := by
  have he : rank s a L + b + mass a K + (z-b) = rank s a L + mass a K + z := by omega
  rw [he]
  exact h.mask htest hk hz

theorem endpoints {a : P → ℕ} (s : ℤ) (hb : x ∈ supportZ a H) :
    rank s a L + x ∈ (ideals P).image (rank s a) ∧
    rank s a L + x + mass a Q ∈ (ideals P).image (rank s a) := by
  obtain ⟨I,hi,rfl⟩ := mem_supportZ.mp hb
  refine ⟨mem_image.mpr ⟨_,(mem_interval.mp (h.assemble hi (local_empty Q))).1,?_⟩,
    mem_image.mpr ⟨_,(mem_interval.mp (h.assemble hi (local_full Q))).1,
      h.fill_rank hi (local_full Q) a s⟩⟩
  rw [h.fill_rank hi (local_empty Q)]
  simp [mass]

end Factor

#print axioms supportZ_bounds
#print axioms central_translate
#print axioms mask_translate
#print axioms supportZ_union
#print axioms Factor.ranks
#print axioms Factor.mask
#print axioms Factor.rebase
#print axioms Factor.endpoints

end LevelProduct
