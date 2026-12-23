import SumsetModeratePadding
import SumsetModerateSpacing
import MaskBandModerateData
import LevelProductMain

/-!
# Common support geometry of the two partitions

A product whose persistent order F contains the initial persistent
order of the cell has at least k+m well-spaced support sums. We
transfer the selected sums through the translate of the smaller
support. The same sums bound the size of any additional freely
varying persistent factor of small total mass.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction WeightedLevel LevelProduct
open scoped Classical
noncomputable section
namespace SumsetModerate.Setting

def enlarged (s : Setting) (F : Finset s.H.carrier) :=
  maskSum s.T (supp (persistent s.H F))

variable {s : Setting} {V : Finset (Finset s.H.carrier)}
    {c : Cell s.H.carrier} {g m b : ℕ} {F F₀ E : Finset s.H.carrier}

/-- The number of atoms is strictly smaller than the support and
the enlarged mask, and the support itself is bounded by the size. -/
theorem sizes (s : Setting) (F : Finset s.H.carrier) :
    F.card+1 ≤ (supp (persistent s.H F)).card ∧
      (supp (persistent s.H F)).card ≤ (s.enlarged F).card ∧
      (supp (persistent s.H F)).card ≤ J F := by
  have h₁ := (supportZ_bounds s.H.weight s.H.positive F).1
  rw [← supp_persistent] at h₁
  have hg := growth_support s.run s.kpos (persistent s.H F)
  have ht := s.kpos.trans_le s.run.card
  exact ⟨h₁, by unfold enlarged; omega, supp_size _⟩

theorem shift_support (hc : OrderConvex F₀) (hf : F₀ ⊆ F) :
    ∃ t : ℤ, (∀ x ∈ supp (persistent s.H F₀), t+x ∈ supp (persistent s.H F)) ∧
      ∀ x ∈ s.enlarged F₀, t+x ∈ s.enlarged F := by
  let t : ℤ := WeightedPoset.mass s.H.weight (Pre F F₀)
  have h (x : ℤ) (hx : x ∈ supp (persistent s.H F₀)) :
      t+x ∈ supp (persistent s.H F) := by
    rw [supp_persistent] at hx ⊢
    simpa only [t, add_zero] using
      central_translate hc hf hx (supportZ_endpoints _ _).1
  refine ⟨t,h,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_maskSum.mp hz
  exact mem_maskSum.mpr ⟨x,hx,t+y,h _ hy,by omega⟩

theorem size_mono (hc : OrderConvex F₀) (hf : F₀ ⊆ F) :
    (supp (persistent s.H F₀)).card ≤ (supp (persistent s.H F)).card ∧
      (s.enlarged F₀).card ≤ (s.enlarged F).card := by
  obtain ⟨t,h,h'⟩ := shift_support (s := s) hc hf
  exact ⟨card_le_card_of_injOn (t+·) h (fun _ _ _ _ he => add_left_cancel he),
    card_le_card_of_injOn (t+·) h' (fun _ _ _ _ he => add_left_cancel he)⟩

theorem row_points (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b) :
    ∃ X ⊆ s.enlarged c.H, Separated X g ∧ X.card = s.k+m := by
  obtain ⟨A,ha,hm,hw⟩ := hv.row
  let Y := piece c.H A
  have hy : Y.card = m := by
    unfold Y
    rw [← spread_card,spread_piece ha,hm]
  have hr : ∀ x ∈ Y, g ≤ (persistent s.H c.H).weight x :=
    fun x hx => (hw _ (mem_piece.mp hx)).1
  obtain ⟨X,hx,hg,he⟩ := continue_run (H := persistent s.H c.H)
    s.run s.kpos hv.pos hv.le hr
  exact ⟨X,hx,hg,by rw [he,hy]⟩

private theorem reach_card (s : Setting) {X : Finset ℤ} (h : X.card = s.k+m) :
    1 ≤ s.p.κ*X.card :=
  s.reach.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) s.p.κpos.le)

theorem separated_points (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b)
    (hf : c.H ⊆ F) :
    ∃ X ⊆ s.enlarged F, Separated X (s.limit g m) ∧ s.p.N ≤ X.card := by
  obtain ⟨X,hx,hg,he⟩ := row_points hv
  obtain ⟨t,_,ht⟩ := shift_support (s := s) c.H_convex hf
  obtain ⟨Y,hy,hs,hc⟩ := hg.translate t (fun _ hz => ht _ (hx hz))
  have he' := hc.trans he
  have hu : (s.limit g m : ℝ) ≤ s.p.κ*g*Y.card := by
    rw [he',Nat.cast_add]
    exact s.limit_floor g m
  obtain ⟨W,hw,hw',hn⟩ := separated_scale hs hv.pos (hv.pos.trans_le (s.limit_lower g m))
    s.p.separated (s.reach_card he') hu
  exact ⟨W,hw.trans hy,hw',hn⟩

/-- A free support added to the common factor supplies at most 2κZ
atoms, independent of how the product was obtained. -/
theorem free_count (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b)
    (ht : ∃ t : ℤ, ∀ x ∈ supportZ s.H.weight c.H, ∀ y ∈ supportZ s.H.weight E,
      t+x+y ∈ supportZ s.H.weight F)
    (hm : 100*(WeightedPoset.mass s.H.weight E : ℝ) ≤ s.p.κ*g*m) :
    (E.card : ℝ) ≤ 2*s.p.κ*(s.enlarged F).card := by
  obtain ⟨X,hx,hg,he⟩ := row_points hv
  obtain ⟨t,ht⟩ := ht
  have h₁ := (supportZ_bounds s.H.weight s.H.positive E).1
  have hl : (WeightedPoset.mass s.H.weight E : ℝ) ≤ s.p.κ*g*X.card := by
    rw [he,Nat.cast_add]
    have hp := s.p.κpos
    have hb : 0 ≤ s.p.κ*g*s.k := by positivity
    linarith only [hm,hb,Nat.cast_nonneg (α := ℝ) (WeightedPoset.mass s.H.weight E)]
  have hw (x : ℤ) (hu : x ∈ X) (y : ℤ) (hy : y ∈ supportZ s.H.weight E) :
      t+x+y ∈ s.enlarged F := by
    have h := hx hu
    unfold enlarged at h ⊢
    rw [supp_persistent] at h ⊢
    obtain ⟨u,h₁,v,h₂,rfl⟩ := mem_maskSum.mp h
    exact mem_maskSum.mpr ⟨u,h₁,t+v+y,ht _ h₂ _ hy,by omega⟩
  exact (Nat.cast_le.mpr (Nat.le_of_succ_le h₁)).trans
    (extra_size hg hv.pos (s.reach_card he) (fun _ hy => supportZ_range hy) t hw hl)

#print axioms sizes
#print axioms size_mono
#print axioms separated_points
#print axioms free_count
end SumsetModerate.Setting
