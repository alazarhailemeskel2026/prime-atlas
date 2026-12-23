import SumsetModerateSupport
import SumsetModeratePool
import MaskInductionCentral

/-!
# Small excess identifies the chosen band

The primary band data are used at one assigned level. The induced
factor contains the original persistent order and is contained in
that level's active order. At small support it equals the original
persistent order and the band is top. Otherwise the large
antichain lies in that order and its common step is in the chosen
band. The proof uses a nonempty intersection of the selected row
and the antichain.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction WeightedLevel LevelProduct
open scoped Classical
noncomputable section
namespace SumsetModerate.Setting

variable {s : Setting} {V : Finset (Finset s.H.carrier)}
    {c : Cell s.H.carrier} {g m b : ℕ} {F : Finset s.H.carrier}
    {J : Finset s.H.carrier}

inductive Certified (s : Setting) (c : Cell s.H.carrier) (F : Finset s.H.carrier)
    (g b : ℕ) : Prop where
  | top (same : F = c.H) (band : s.d < 2*g) (none : b = 0)
      (short : 100*(s.enlarged c.H).card < 102*s.k)
  | rich (A : Finset ↥F) (D v : ℕ)
      (size : 1000000 ≤ (supp (persistent s.H F)).card)
      (span : (s.enlarged F).card < 102*(supp (persistent s.H F)).card)
      (dom : Dominance s.T (persistent s.H F) s.a s.d s.k A D v)
      (band : g ≤ D ∧ D < 2*g)
      (inside : spread A ⊆ c.H)
      (light : ∀ x ∈ F, x ∉ c.H → s.H.weight x < g)

theorem off_cell (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b)
    (hj : J ∈ V) (ha : F ⊆ U s.H.carrier J.card)
    (x : s.H.carrier) (hx : x ∈ F) (hn : x ∉ c.H) : s.H.weight x < g := by
  have h₁ := lt_of_not_ge (fun h => hn (hv.heavy J hj x (ha hx) h))
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ s.p.rpos) h₁

theorem certify (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b)
    (hf : c.H ⊆ F) (hj : J ∈ V) (ha : F ⊆ U s.H.carrier J.card)
    (hs : Small s.T (persistent s.H F) s.k) : Certified s c F g b := by
  obtain ⟨X,hx,hc,hw⟩ := hv.row
  have ho := off_cell hv hj ha
  have he := s.large
  rcases small_structure he s.run hs with ⟨_,hz,hdiv⟩ | ⟨hlarge,hz,A,D,v,h⟩
  · have hall (x : s.H.carrier) (hx : x ∈ F) : s.d ≤ s.H.weight x :=
      Nat.le_of_dvd (s.H.positive x) (hdiv ⟨x,hx⟩)
    have hs : F = c.H := by
      apply Subset.antisymm _ hf
      intro x hx
      by_contra hn
      exact (ho x hx hn).not_ge (hv.le.trans (hall x hx))
    have ht : s.d < 2*g := by
      obtain ⟨x,hu⟩ := card_pos.mp (hv.many.trans_eq hc.symm)
      exact (hw x hu).2.elim ((hall x (hf (hx hu))).trans_lt) id
    exact .top hs ht (hv.top ht) (by unfold enlarged; rwa [← hs])
  have ha' : spread A ⊆ F := spread_subset A
  have hw' (x : s.H.carrier) (hx : x ∈ spread A) : s.H.weight x = D := by
    obtain ⟨_,hx'⟩ := mem_spread.mp hx
    exact h.equal.uniform _ hx'
  have hm := hv.maximal J hj (spread A) (ha'.trans ha) D v h.equal.positive h.scale
    (by rw [spread_card]; exact h.overlap) hw'
  have h₂ := h.many
  have h₃ := (s.sizes F).1
  have hmeet : ¬ Disjoint X (spread A) := by
    intro hdis
    have hh := card_le_card (union_subset (hx.trans hf) ha')
    rw [card_union_of_disjoint hdis,spread_card] at hh
    rw [spread_card] at hm
    omega
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hmeet
  have hD := hw x hx
  rw [hw' x hx'] at hD
  have hd : D ≤ s.d := by rw [h.scale]; exact Nat.le_mul_of_pos_left _ h.positive
  have hi : spread A ⊆ c.H := by
    intro y hy
    by_contra hn
    have hh := ho y (ha' hy) hn
    rw [hw' y hy] at hh
    exact hD.1.not_gt hh
  exact .rich A D v (by omega) hz h ⟨hD.1,by omega⟩ hi ho

/-- A nonempty free complement cannot occur in either type of
small-excess factor. This discharges the second partition's test. -/
theorem Certified.no_free (h : Certified s c F g b) {x : s.H.carrier}
    (hx : x ∈ F) (hfree : ∀ y ∈ c.H, ¬y ≤ x ∧ ¬x ≤ y) : False := by
  have hn : x ∉ c.H := fun hy => (hfree x hy).1 le_rfl
  cases h with
  | top hs _ _ _ => exact hn (hs ▸ hx)
  | rich A D v _ _ hd hg hi hl =>
    obtain ⟨y,hy,he⟩ := hd.meets ⟨x,hx⟩ ((hl x hx hn).trans_le hg.1)
    obtain ⟨h₁,h₂⟩ := hfree y.val (hi ((spread_at _).mpr hy))
    exact he.elim h₂ h₁

#print axioms certify
#print axioms Certified.no_free
end SumsetModerate.Setting

/-!
## Uniform estimates passed from a terminal factor to its central pool

Any contributing leaf of small excess suffices. In either branch,
the original cell mask has K isolated shifts at scale g and its
padding ratio plus the higher count is controlled by its own excess.
The statement is independent of the chosen terminal contribution.
-/

namespace SumsetModerate.Setting

variable {s : Setting} {V : Finset (Finset s.H.carrier)}
    {c : Cell s.H.carrier} {g m b : ℕ} {F : Finset s.H.carrier}

structure PoolBound (s : Setting) (c : Cell s.H.carrier) (g b : ℕ) : Prop where
  isolated : ∃ X, Isolated X (s.enlarged c.H) g ∧ s.p.K ≤ X.card
  price : max 1 ((s.d : ℝ)/g) + b ≤ 80*(1+excess s.T (persistent s.H c.H) s.k)

private theorem restrict_antichain {A : Finset ↥F} {D v : ℕ}
    (h : Dominance s.T (persistent s.H F) s.a s.d s.k A D v) (hi : spread A ⊆ c.H) :
    ∃ B : Finset ↥c.H, WeightEqual.AC B ∧ (∀ x ∈ B, s.H.weight x.val = D) ∧
      B.card = A.card := by
  refine ⟨piece c.H (spread A),?_,?_,?_⟩
  · intro x hx y hy hne hxy
    obtain ⟨_,hx'⟩ := mem_spread.mp (mem_piece.mp hx)
    obtain ⟨_,hy'⟩ := mem_spread.mp (mem_piece.mp hy)
    exact hne (Subtype.ext (congrArg (fun w : F => w.val) (h.equal.antichain.eq hx' hy' hxy)))
  · intro x hx
    obtain ⟨_,hx'⟩ := mem_spread.mp (mem_piece.mp hx)
    exact h.equal.uniform _ hx'
  rw [← spread_card,spread_piece hi,spread_card]

theorem Certified.pool (h : Certified s c F g b)
    (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b) (hf : c.H ⊆ F) :
    PoolBound s c g b := by
  have hk := s.exposure.1
  have hkg := s.large
  have hpos : (0 : ℝ) < g := Nat.cast_pos.mpr hv.pos
  have hd : (1 : ℝ) ≤ (s.d : ℝ)/g := (le_div_iff₀ hpos).mpr
    (by rw [one_mul]; exact Nat.cast_le.mpr hv.le)
  have he : 0 ≤ excess s.T (persistent s.H c.H) s.k :=
    (Nat.cast_nonneg _).trans (excess_bound s.run s.kpos _).2
  cases h with
  | top _ hband hb hz =>
    obtain ⟨X,hx,hc⟩ := small_support_isolated (F := persistent s.H c.H) s.run hv.le hz
    refine ⟨⟨X,hx,by omega⟩,?_⟩
    rw [max_eq_right hd, hb, Nat.cast_zero]
    have hu : (s.d : ℝ)/g < 2 := (div_lt_iff₀ hpos).mpr (by exact_mod_cast hband)
    linarith only [he,hu]
  | rich A D v _ _ h hband hi _ =>
    obtain ⟨B,hab,hw,hcard⟩ := restrict_antichain (c := c) h hi
    obtain ⟨hz,hZ⟩ := size_mono (s := s) c.H_convex hf
    have hc := h.core (F := persistent s.H c.H) (by omega) hab hw hcard hz hZ
    obtain ⟨X,hx,hx'⟩ := hc.isolated s.run s.kpos hband.1
    refine ⟨⟨X,hx,by omega⟩,?_⟩
    have hratio : (s.d : ℝ)/g ≤ 2*v := by
      rw [div_le_iff₀ hpos]
      have hh : s.d ≤ 2*v*g := by
        rw [h.scale, Nat.mul_comm 2 v, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hband.2.le
      exact_mod_cast hh
    obtain ⟨Y,hy,hcard',hh⟩ := hv.higher
    have hl (x : ↥c.H) (hx : x ∈ piece c.H Y) : D < (persistent s.H c.H).weight x :=
      hband.2.trans_le (hh _ (mem_piece.mp hx))
    have hcost := hc.band_loss s.run (by omega) g hratio (piece c.H Y) hl
    have heq : (piece c.H Y).card = b := by
      rw [← spread_card,spread_piece hy,hcard']
    rw [heq] at hcost
    rw [max_eq_right hd]
    linarith only [hcost,he]

#print axioms Certified.pool
end SumsetModerate.Setting

/-!
## Exceptional assignments in an actual terminal product

A noncentral row supplies an exceptional atom of the terminal
factor outside the original persistent order. At small excess it
is lighter than the common antichain, hence comparable to at least
one of its elements. Convexity fixes the direction of comparison.
The entire set of persistent projections has the required saving.
-/

namespace SumsetModerate.Setting

variable {s : Setting} {V : Finset (Finset s.H.carrier)}
    {c : Cell s.H.carrier} {p : Leaf s.H.carrier} {g b : ℕ}
    {F : Finset s.H.carrier} {A : Finset ↥F} {D v : ℕ}

private theorem forced_assignment
    (h : Dominance s.T (persistent s.H F) s.a s.d s.k A D v)
    (hi : spread A ⊆ c.H) {I : Finset s.H.carrier} {x : F}
    (hx : s.H.weight x.val < D) (he : c.Exceptional I x.val) :
    WeightEqual.Exceptional A x (piece F I) := by
  obtain ⟨y,hy,hxy⟩ := h.meets x hx
  have hy' : y.val ∈ c.H := hi ((spread_at _).mpr hy)
  rcases he with ⟨hp,hn⟩ | ⟨hp,hn⟩
  · obtain ⟨_,hm,z,hz,hxz⟩ := mem_Pre.mp hp
    have hny : ¬ y ≤ x := fun he => hm (c.H_convex hy' hz he hxz)
    exact .inl ⟨fun hh => hn (mem_piece.mp hh),y,hy,
      lt_of_le_not_ge (hxy.resolve_right hny) hny⟩
  obtain ⟨_,hm,z,hz,hzx⟩ := mem_Post.mp hp
  have hny : ¬ x ≤ y := fun he => hm (c.H_convex hz hy' hzx he)
  exact .inr ⟨mem_piece.mpr hn,y,hy,lt_of_le_not_ge (hxy.resolve_left hny) hny⟩

theorem Certified.restricted (h : Certified s c p.cell.H g b) (hp : p ∈ leaves c)
    (hn : V.Nonempty)
    (hv : ∀ I ∈ V, I ∈ WeightedPoset.ideals s.H.carrier ∧ p.cell.At I.card ∧ I ∉ c.central) :
    Saved s.T (persistent s.H p.cell.H) s.k (projected p.cell.H V).card := by
  have hw (I : Finset s.H.carrier) (hi : I ∈ V) :
      ∃ x ∈ p.cell.H \ c.H, c.Exceptional I x := by
    obtain ⟨hI,ht,ho⟩ := hv I hi
    obtain ⟨x,hx,_,he,_⟩ := (leaves_charged c).toPartition.exceptional hp hI ht ho
    exact ⟨x,hx,he⟩
  cases h with
  | top hs _ _ _ =>
    obtain ⟨I,hI⟩ := hn
    obtain ⟨x,hx,_⟩ := hw I hI
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    exact (h₂ (hs ▸ h₁)).elim
  | rich U D v hz hZ h hg hi hl =>
    right
    apply le_trans _ (h.exceptional_cost hz hZ)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro J hj
    obtain ⟨I,hI,rfl⟩ := projected_mem (H := s.H) (Q := p.cell.H) hj
    obtain ⟨x,hx,he⟩ := hw I hI
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    have hx' := (hl _ h₁ h₂).trans_le hg.1
    exact WeightEqual.mem_exceptionalIdeals.mpr
      ⟨piece_down _ (WeightedPoset.mem_ideals.mp (hv I hI).1), ⟨x,h₁⟩,hx',
        forced_assignment (x := ⟨x,h₁⟩) h hi hx' he⟩

#print axioms Certified.restricted
end SumsetModerate.Setting
