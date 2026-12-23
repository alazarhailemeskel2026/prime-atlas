import LevelProductSpacing

/-!
# Spaced support points and narrow progressions

Every choice of m atoms of weight at least g yields m support points
at pairwise distance at least g. When translating these points by the
free support, omitting a narrow progression removes at most one point
per translate. Counting the remaining pairs by their sum then bounds
the free support in terms of the support outside that progression.
-/

set_option autoImplicit false
open Finset LevelProduct WeightedPoset
open scoped Classical
noncomputable section

namespace MaskInduction

variable {P : Type} [PartialOrder P] {V W : Finset P} {g : ℕ}
    {X Y Z D : Finset ℤ} {κ : ℝ}

private theorem insert_spaced {z : ℤ} (hg : 0 < g) (hx : Spaced X (g:ℝ))
    (hm : ∀ x ∈ X, x + (g:ℤ) ≤ z) :
    z ∉ X ∧ Spaced (insert z X) (g:ℝ) := by
  constructor
  · intro h
    have hh := hm z h
    omega
  intro x h₁ y h₂ hlt
  rcases mem_insert.mp h₁ with rfl|h₃
  · rcases mem_insert.mp h₂ with rfl|h₄
    · exact (lt_irrefl _ hlt).elim
    · have hh := hm y h₄
      omega
  rcases mem_insert.mp h₂ with rfl|h₄
  · have hh := hm x h₃
    exact_mod_cast (show (g:ℤ) ≤ y - x by omega)
  exact hx x h₃ y h₄ hlt

theorem spaced_atoms (a : P → ℕ) (hg : 0 < g) (hv : V ⊆ W)
    (hh : ∀ x ∈ V, g ≤ a x) :
    ∃ X ⊆ supportZ a W, Spaced X (g:ℝ) ∧ X.card = V.card := by
  induction W using Finset.strongInductionOn generalizing V with
  | _ W ih =>
    by_cases hn : W.Nonempty
    · obtain ⟨p,hp,hmax⟩ := W.exists_maximal hn
      obtain ⟨X,hX,hs,he⟩ := ih _ (erase_ssubset hp) (erase_subset_erase p hv)
        (fun x hx => hh x (mem_erase.mp hx).2)
      have hsub : X ⊆ supportZ a W := by
        intro z hz
        obtain ⟨J,hj,rfl⟩ := mem_supportZ.mp (hX hz)
        obtain ⟨hJ,hd⟩ := mem_local.mp hj
        refine mem_supportZ.mpr ⟨J,mem_local.mpr ⟨hJ.trans (erase_subset _ _),?_⟩,rfl⟩
        intro x y hx hy hxy
        refine hd (mem_erase.mpr ⟨?_,hx⟩) hy hxy
        rintro rfl
        obtain ⟨hne,hw⟩ := mem_erase.mp (hJ hy)
        exact hne (le_antisymm (hmax hw hxy) hxy)
      by_cases h : p ∈ V
      · have hm (x : ℤ) (hx : x ∈ X) : x + (g:ℤ) ≤ mass a W := by
          have h₁ := (supportZ_range (hX hx)).2
          have h₂ := hh p h
          have h₃ : mass a (W.erase p) + a p = mass a W := sum_erase_add _ _ hp
          omega
        obtain ⟨hno,hs'⟩ := insert_spaced hg hs hm
        exact ⟨_,insert_subset (supportZ_endpoints a W).2 hsub,hs',
          by rw [card_insert_of_notMem hno,he,card_erase_add_one h]⟩
      exact ⟨X,hsub,hs,by rwa [erase_eq_of_notMem h] at he⟩
    have he : V = ∅ := eq_empty_of_forall_notMem fun _ hx => hn ⟨_,hv hx⟩
    exact ⟨∅,empty_subset _,fun _ hx => (notMem_empty _ hx).elim,by simp [he]⟩

/-- A condition on the diameter, also valid for an empty set. -/
def Narrow (D : Finset ℤ) (g : ℕ) :=
  ∀ x ∈ D, ∀ y ∈ D, y - x < (g:ℤ)

private theorem narrow_one (hx : Spaced X (g:ℝ)) (hd : Narrow D g) (c y : ℤ) :
    (X.filter (fun x => c+x+y ∈ D)).card ≤ 1 := by
  have hlt {u v : ℤ} (hu : u ∈ X) (hv : v ∈ X) (h₁ : c+u+y ∈ D)
      (h₂ : c+v+y ∈ D) (h : u < v) : False := by
    have hs : (g:ℤ) ≤ v - u := by exact_mod_cast hx u hu v hv h
    have ht := hd _ h₁ _ h₂
    omega
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨hu,h₁⟩ := mem_filter.mp hu
  obtain ⟨hv,h₂⟩ := mem_filter.mp hv
  exact le_antisymm (le_of_not_gt (hlt hv hu h₂ h₁)) (le_of_not_gt (hlt hu hv h₁ h₂))

private theorem row_size (hx : Spaced X (g:ℝ)) (hd : Narrow D g)
    (c : ℤ) (y : ℤ) (hy : y ∈ Y) :
    X.card - 1 ≤
      (((X ×ˢ Y).filter (fun p => c+p.1+p.2 ∉ D)).filter fun p => p.2 = y).card := by
  have hh := narrow_one hx hd c y
  have he := filter_card_add_filter_neg_card_eq_card (s := X) (fun x => c+x+y ∈ D)
  have hn : X.card - 1 ≤ (X.filter (fun x => c+x+y ∉ D)).card := by omega
  refine hn.trans (card_le_card_of_injOn (fun x => (x,y)) ?_ ?_)
  · intro x he
    obtain ⟨hu,hd⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hu,hy⟩,hd⟩,rfl⟩
  · exact fun _ _ _ _ he => congrArg Prod.fst he

private theorem column_size {M : ℕ} (hx : Spaced X (g:ℝ)) (hg : 0 < g)
    (hy : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ (M:ℤ)) (c z : ℤ) (D : Finset ℤ) :
    ((((X ×ˢ Y).filter (fun p => c+p.1+p.2 ∉ D)).filter
      (fun p => c+p.1+p.2 = z)).card : ℝ) * g ≤ M + (g:ℝ) := by
  let S := ((X ×ˢ Y).filter (fun p => c+p.1+p.2 ∉ D)).filter
    (fun p => c+p.1+p.2 = z)
  have h₁ (p : ℤ × ℤ) (hp : p ∈ S) :
      p.1 ∈ X ∧ p.2 ∈ Y ∧ c+p.1+p.2 = z := by
    obtain ⟨hm,hz⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hm).1
    exact ⟨ha,hb,hz⟩
  have hi : Set.InjOn Prod.fst (↑S : Set (ℤ × ℤ)) := by
    intro u hu v hv e
    have ha := (h₁ _ hu).2.2
    have hb := (h₁ _ hv).2.2
    exact Prod.ext e (by omega)
  have hX : S.image Prod.fst ⊆ X := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (h₁ _ hp).1

  have hb : ∀ x ∈ S.image Prod.fst,
      (z:ℝ) - c - M ≤ (x:ℝ) ∧ (x:ℝ) ≤ (z:ℝ) - c := by
    intro x hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    obtain ⟨_,hp',he⟩ := h₁ _ hp
    obtain ⟨ha,hb⟩ := hy _ hp'
    exact ⟨by exact_mod_cast (show z-c-(M:ℤ) ≤ p.1 by omega),
      by exact_mod_cast (show p.1 ≤ z-c by omega)⟩
  have ht := hx.interval (Nat.cast_pos.mpr hg) hX _ _ (by simp) hb
  rw [card_image_of_injOn hi] at ht
  change (S.card:ℝ)*g ≤ _
  exact ht.trans (le_of_eq (by ring))

theorem narrow_pairs {M : ℕ} (hx : Spaced X (g:ℝ)) (hg : 0 < g)
    (hd : Narrow D g) (hy : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ (M:ℤ)) (c : ℤ)
    (hadd : ∀ x ∈ X, ∀ y ∈ Y, c+x+y ∈ Z) :
    ((X.card - 1:ℕ):ℝ) * Y.card * g ≤ (Z \ D).card * ((M:ℝ) + g) := by
  let S := (X ×ˢ Y).filter (fun p => c+p.1+p.2 ∉ D)
  let f := fun p : ℤ × ℤ => c+p.1+p.2
  have h₁ : (X.card-1)*Y.card ≤ S.card := by
    have he : S.card = ∑ y ∈ Y, (S.filter fun p => p.2 = y).card :=
      card_eq_sum_card_fiberwise (f := Prod.snd)
        (fun _ hp => (mem_product.mp (mem_filter.mp hp).1).2)
    rw [he]
    exact le_trans (le_of_eq (show (X.card-1)*Y.card = ∑ _y ∈ Y, (X.card-1) by
      rw [sum_const,smul_eq_mul,mul_comm])) (sum_le_sum (fun y hy => row_size hx hd c y hy))
  have h₂ : S.card = ∑ z ∈ Z \ D, (S.filter fun p => f p = z).card := by
    apply card_eq_sum_card_fiberwise
    intro p hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hm
    exact mem_sdiff.mpr ⟨hadd _ h₁ _ h₂,hd⟩
  rw [← Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) (Nat.cast_nonneg _)).trans ?_
  rw [h₂,Nat.cast_sum,sum_mul]
  calc
    _ ≤ ∑ _z ∈ Z \ D, ((M:ℝ) + g) := sum_le_sum fun z _ => column_size hx hg hy c z D
    _ = _ := by rw [sum_const,nsmul_eq_mul]


theorem narrow_estimate {M : ℕ} (hx : Spaced X (g:ℝ)) (hg : 0 < g)
    (hd : Narrow D g) (hy : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ (M:ℤ)) (c : ℤ)
    (hadd : ∀ x ∈ X, ∀ y ∈ Y, c+x+y ∈ Z)
    (hn : 2 ≤ X.card) (hk : 1 / (X.card:ℝ) ≤ κ)
    (hsmall : (M:ℝ) ≤ κ * (g:ℝ) * X.card) :
    (Y.card:ℝ) ≤ 4*κ*(Z \ D).card := by
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < (X.card:ℝ) * g := mul_pos hp (Nat.cast_pos.mpr hg)
  have h₁ : (X.card:ℝ) ≤ 2 * ((X.card-1:ℕ):ℝ) :=
    by exact_mod_cast (show X.card ≤ 2*(X.card-1) by omega)
  have h₂ : (g:ℝ) ≤ κ * g * X.card := by
    have h := (div_le_iff₀ hp).mp hk
    exact (le_mul_of_one_le_left (Nat.cast_nonneg g) h).trans (le_of_eq (by ring))
  have h₃ := narrow_pairs hx hg hd hy c hadd
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ = (X.card:ℝ)*Y.card*g := by ring
    _ ≤ 2*((X.card-1:ℕ):ℝ)*Y.card*g := by gcongr
    _ = 2*(((X.card-1:ℕ):ℝ)*Y.card*g) := by ring
    _ ≤ 2*((Z \ D).card*((M:ℝ)+g)) := by gcongr
    _ ≤ 2*((Z \ D).card*(κ*g*X.card+κ*g*X.card)) := by gcongr
    _ = _ := by ring


theorem free_card {H : Finset P} (a : P → ℕ) (ha : ∀ p, 0 < a p)
    (hv : OrderConvex H) (hh : H ⊆ W) (hg : 0 < g) (hV : V ⊆ H)
    (heavy : ∀ x ∈ V, g ≤ a x) (hn : 0 < V.card) (hk : 1 / (V.card:ℝ) ≤ κ)
    (hsmall : (mass a (Free W H) : ℝ) ≤ κ * g * V.card) :
    ((Free W H).card:ℝ) ≤ 2 * κ * (supportZ a W).card := by
  obtain ⟨X,hX,hx,he⟩ := spaced_atoms a hg hV heavy
  rw [← he] at hn hk hsmall
  refine le_trans (Nat.cast_le.mpr (Nat.le_of_succ_le (supportZ_bounds a ha (Free W H)).1)) ?_
  refine (spaced_estimate hx (Nat.cast_pos.mpr hg) hn
    (fun _ hy => supportZ_range hy) (mass a (Pre W H))
    (fun _ h₁ _ h₂ => central_translate hv hh (hX h₁) h₂) hsmall).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [hk]) (Nat.cast_nonneg _)

theorem free_narrow {H : Finset P} (a : P → ℕ) (ha : ∀ p, 0 < a p)
    (hv : OrderConvex H) (hh : H ⊆ W) (hg : 0 < g) (hV : V ⊆ H)
    (heavy : ∀ x ∈ V, g ≤ a x) (hn : 2 ≤ V.card) (hk : 1 / (V.card:ℝ) ≤ κ)
    (hsmall : (mass a (Free W H) : ℝ) ≤ κ * g * V.card) (hd : Narrow D g) :
    ((Free W H).card:ℝ) ≤ 4 * κ * (supportZ a W \ D).card := by
  obtain ⟨X,hX,hx,he⟩ := spaced_atoms a hg hV heavy
  rw [← he] at hn hk hsmall
  refine le_trans (Nat.cast_le.mpr (Nat.le_of_succ_le (supportZ_bounds a ha (Free W H)).1)) ?_
  exact narrow_estimate hx hg hd (fun _ hy => supportZ_range hy) (mass a (Pre W H))
    (fun _ h₁ _ h₂ => central_translate hv hh (hX h₁) h₂) hn hk hsmall

#print axioms spaced_atoms
#print axioms narrow_pairs
#print axioms narrow_estimate
#print axioms free_card
#print axioms free_narrow
end MaskInduction
