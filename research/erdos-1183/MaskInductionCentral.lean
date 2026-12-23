import MaskBandCells
import MaskInductionSchedule
import LevelProductExceptions

/-!
# Central products and restricted terminal counts

The heavy critical case has an antichain in the initial persistent
set. Its progression controls the longest step of that set. Outside
the central product, the terminal exception forces a choice comparable
with this same antichain. The smaller bound for the projected persistent
ideals then applies to the original assigned ideals.
-/

set_option autoImplicit false
open Finset LevelProduct PilotTransfer WeightedPoset WeightedLevel
open scoped Classical
noncomputable section

namespace MaskInduction

variable {H : Candidate} {V W L M : Finset H.carrier}
    {D : Finset (Finset H.carrier)} {c : Scale} {F G : MaskInduction.Factor}
    {d t i : ℕ} {B : Cells H d} {S : Finset ℕ} {R : Selection B S}

theorem Chosen.restricted (h : Chosen H L M V W D) :
    (projected V D).card ≤ LevelProduct.J V ∧
      D.card ≤ (projected V D).card * (projected W D).card := by
  constructor
  · refine card_le_card ?_
    intro J hj
    obtain ⟨K,hk,rfl⟩ := projected_mem (H := H) (Q := V) hj
    exact mem_ideals.mpr (piece_down V (mem_ideals.mp (h.ideal hk)))
  rw [← card_product]
  apply card_le_card_of_injOn (fun K => (piece V K, piece W K))
  · intro K hk
    exact mem_product.mpr ⟨mem_image_of_mem _ hk, mem_image_of_mem _ hk⟩
  intro K hk J hj he
  have h₁ : K ∩ V = J ∩ V := by
    simpa only [spread_piece_inter] using congrArg spread (Prod.mk.inj he).1
  have h₂ : K ∩ W = J ∩ W := by
    simpa only [spread_piece_inter] using congrArg spread (Prod.mk.inj he).2
  exact (h.product.recover (h.subset hk)).symm.trans
    (by rw [h₁,h₂,h.product.recover (h.subset hj)])

namespace Band

def Dominant (H : Candidate) (V : Finset H.carrier) (F : MaskInduction.Factor)
    (U : Finset ↥V) : Prop :=
  WeightEqual.EqualWeights (fun x : V => H.weight x.val) U F.d ∧
  988 * F.z ≤ 1000 * U.card ∧ (F.z:ℝ)-12 * deficit F.H ≤ U.card

theorem Critical.dominant (hc : Critical c F) (ha : F.H = persistent H V) :
    ∃ U : Finset ↥V, Dominant H V F U := by
  have hex : ∃ U : Finset F.H.carrier,
      WeightEqual.EqualWeights F.H.weight U F.d ∧
      988 * F.z ≤ 1000 * U.card ∧ (F.z:ℝ)-12 * deficit F.H ≤ U.card := by
    obtain ⟨U,hu⟩ := hc.equal
    have hm := hu.large
    rw [← z_eq F,← deficit_eq F] at hm
    exact ⟨U,hu,hc.large hu,hm⟩
  unfold Dominant
  rw [ha] at hex ⊢
  exact hex


variable {U : Finset ↥V}

theorem support_eq (ha : F.H = persistent H V) :
    (WeightedPoset.support (fun x : V => H.weight x.val)).card = F.z := by
  rw [z_eq,ha]
  rfl

theorem Dominant.heavy {u : Finset ↥(R.cell i).H}
    (h : Dominant H (R.cell i).H F u)
    (hi : i ∈ S) (ht : (R.cell i).At t) (hd : 2^R.band i ≤ d*F.d) :
    spread u ⊆ (B.base (R.parent i)).H := by
  intro x hx
  obtain ⟨hx,hu⟩ := mem_spread.mp hx
  have hw : H.weight x = F.d := h.1.uniform _ hu
  exact B.persistent _ (R.belongs _ hi) x
    (mem_filter.mpr ⟨mem_univ _,by rw [hw]; exact hd⟩)
    _ ((R.inside hi).at_parent ht) (Cell.H_active ht hx)

theorem support_le (ha : F.H = persistent H V) (hb : G.H = persistent H W)
    (hv : OrderConvex W) (hw : W ⊆ V) : G.z ≤ F.z := by
  rw [MaskInduction.Factor.z,MaskInduction.Factor.z,ha,hb,supp_persistent,supp_persistent]
  apply card_le_card_of_injOn (fun x => (mass H.weight (Pre V W):ℤ) + x + 0)
  · exact fun _ hx => central_translate hv hw hx (supportZ_endpoints _ _).1
  intro x _ y _ e
  exact add_left_cancel (add_right_cancel e)

theorem Dominant.restrict (h : Dominant H V F U) (hu : spread U ⊆ W) :
    ∃ T : Finset ↥W, T.card = U.card ∧ WeightEqual.AC T ∧
      ∀ x ∈ T, H.weight x.val = F.d := by
  refine ⟨piece W (spread U),?_,?_,?_⟩
  · rw [← spread_card,spread_piece hu,spread_card]
  · intro x hx y hy hne hxy
    obtain ⟨hx',hx''⟩ := mem_spread.mp (mem_piece.mp hx)
    obtain ⟨hy',hy''⟩ := mem_spread.mp (mem_piece.mp hy)
    exact hne (Subtype.ext (congrArg (fun w : V => w.val) (h.1.antichain.eq hx'' hy'' hxy)))
  intro x hx
  obtain ⟨_,hx'⟩ := mem_spread.mp (mem_piece.mp hx)
  exact h.1.uniform _ hx'


theorem Dominant.initial (h : Dominant H V F U) (hc : Critical c F)
    (ha : F.H = persistent H V) (hb : G.H = persistent H W)
    (hv : OrderConvex W) (hw : W ⊆ V) (hu : spread U ⊆ W) :
    c.threshold ≤ G.l ∧ F.d = G.d := by
  obtain ⟨T,he,hac,hweight⟩ := h.restrict hu
  obtain ⟨a,hl⟩ := G.natural
  rw [hb] at hl
  let w := fun x : W => H.weight x.val
  have hr : 988 * F.z ≤ 1000 * T.card := by rw [he]; exact h.2.1
  have ht : 100 * c.threshold < F.z := hc.1
  have hn : T.Nonempty := card_pos.mp (by omega)
  have hs : 5 * (support w).card < 6 * (T.card+1) := by
    have h₁ := support_le ha hb hv hw
    have h₂ : (support w).card = G.z := support_eq hb
    omega
  have hp : ∀ x ∈ T, w x = F.d := hweight
  have hm := hl.2.2 _ _ _ h.1.positive (WeightEqual.equal_progression hac hp)
  exact ⟨by omega, WeightEqual.longest_step hac hn h.1.positive hp hs hl⟩

theorem Critical.initial (hc : Critical c F)
    (ha : F.H = persistent H (R.cell i).H) (hb : G.H = persistent H (B.base (R.parent i)).H)
    (hi : i ∈ S) (ht : (R.cell i).At t) (hd : 2^R.band i ≤ d*F.d) :
    c.threshold ≤ G.l ∧ F.d = G.d := by
  obtain ⟨U,hu⟩ := hc.dominant ha
  exact hu.initial hc ha hb (B.base _).H_convex (R.inside hi).persistent (hu.heavy hi ht hd)

theorem Dominant.comparable (h : Dominant H V F U) (ha : F.H = persistent H V)
    {x : V} (hx : H.weight x.val < F.d) :
    ∃ y ∈ U, x ≤ y ∨ y ≤ x := by
  by_contra! hn
  have he : U ⊆ WeightEqual.free U x :=
    fun y hy => WeightEqual.mem_free.mpr ⟨hy, (hn y hy).1, (hn y hy).2⟩
  have hh := (card_le_card he).trans (h.1.incomparable _ hx)
  rw [support_eq ha] at hh
  have hm := h.2.1
  have hp := card_pos.mpr h.1.nonempty
  omega


theorem Dominant.exceptional (h : Dominant H V F U) (ha : F.H = persistent H V)
    {a : Cell H.carrier} (hu : spread U ⊆ a.H) {I : Finset H.carrier}
    {x : V} (hx : H.weight x.val < F.d) (he : a.Exceptional I x.val) :
    WeightEqual.Exceptional U x (piece V I) := by
  obtain ⟨y,hy,hxy⟩ := h.comparable ha hx
  have hy' : y.val ∈ a.H := hu ((spread_at _).mpr hy)
  rcases he with ⟨hp,hn⟩ | ⟨hp,hn⟩
  · obtain ⟨_,hm,z,hz,hxz⟩ := mem_Pre.mp hp
    have hny : ¬ y ≤ x := fun he => hm (a.H_convex hy' hz he hxz)
    exact .inl ⟨fun hh => hn (mem_piece.mp hh), y,hy,
      lt_of_le_not_ge (hxy.resolve_right hny) hny⟩
  obtain ⟨_,hm,z,hz,hzx⟩ := mem_Post.mp hp
  have hny : ¬ x ≤ y := fun he => hm (a.H_convex hz hy' hzx he)
  exact .inr ⟨mem_piece.mpr hn, y,hy, lt_of_le_not_ge (hxy.resolve_left hny) hny⟩

theorem Dominant.exceptional_bound (h : Dominant H V F U) (ha : F.H = persistent H V) :
    ((WeightEqual.exceptionalIdeals (fun x : V => H.weight x.val) U F.d).card : ℝ) ≤
      F.z * (2:ℝ)^(24 * deficit F.H) := by
  have hh := h.1.exceptional
  rw [support_eq ha] at hh
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hu : U.card ≤ F.z := by
    have hs := card_le_univ U
    have ha' : Fintype.card ↥V < F.z := by
      have ht := F.atoms_lt
      rw [ha] at ht
      exact ht
    exact hs.trans ha'.le
  rw [Nat.cast_mul,Nat.cast_sub hu,Nat.cast_ofNat]
  linarith only [h.2.2]


theorem Critical.restricted (hc : Critical c F) (ha : F.H = persistent H (R.cell i).H)
    (hi : i ∈ S) (ht : (R.cell i).At t) (hq : (R.choice i).isSome = true)
    (hd : 2^R.band i ≤ d*F.d)
    (hD : ∀ I ∈ D, I ∈ ideals H.carrier ∧ (R.cell i).At I.card ∧
      I ∉ (B.base (R.parent i)).central) :
    ((projected (H := H) (R.cell i).H D).card : ℝ) ≤
      F.z * (2:ℝ)^(24 * deficit F.H) := by
  obtain ⟨U,hu⟩ := hc.dominant ha
  have hm := hu.heavy hi ht hd
  have hterm : (R.cell i).Terminal := by
    cases e : R.choice i with
    | none => simp [e] at hq
    | some p =>
      simp only [Selection.cell,e]
      exact (B.partition _ (R.belongs i hi)).terminal p (R.some_mem hi e)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hu.exceptional_bound ha)
  intro J hj
  obtain ⟨I,hI,rfl⟩ := projected_mem (H := H) (Q := (R.cell i).H) hj
  obtain ⟨h₁,h₂,h₃⟩ := hD _ hI
  obtain ⟨x,hx,_,he,_⟩ := Cell.terminal_exception (R.inside hi) hterm h₁ h₂ h₃
  let u : (R.cell i).H := ⟨x,(mem_sdiff.mp hx).1⟩
  have hl : H.weight u.val < F.d := by
    have hv := (mem_filter.mp (extra_light hi ht hx)).2.trans_le hd
    exact lt_of_not_ge (fun h => hv.not_ge (Nat.mul_le_mul_left d h))
  exact WeightEqual.mem_exceptionalIdeals.mpr
    ⟨piece_down _ (mem_ideals.mp h₁),u,hl,hu.exceptional ha hm hl he⟩

end Band
#print axioms Chosen.restricted
#print axioms Band.Critical.initial
#print axioms Band.Critical.restricted
end MaskInduction
