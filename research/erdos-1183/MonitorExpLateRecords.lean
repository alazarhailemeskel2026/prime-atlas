import MonitorExpLateSlice
import LabelPrefixPaths

/-!
# Turning triggering prefixes into a single class of raw tests

Use the earlier product at the projected anchor. Each costly prefix
has one through-sum contribution regardless of how many later records
realize it. At the test stage an extension costs only the cubic lift
bound. Filtering on eligible size ensures the raw constraints only
consume incidence at tests carrying enough markers.
-/

set_option autoImplicit false
open Finset Real LabelPrefix
open scoped Classical
noncomputable section
namespace MonitorExp.Late

variable {L V W X β : Type} [LinearOrder V] [Fintype X]
  {N i m j : ℕ} {k : Keys L V N} {F : Family k W X}
  {p : ℝ → V → β} {C E : ℝ}

/-- A single slow family, parameter and earlier orientation.
The hypothesis on Y is the second monitor conclusion at stage j.
The scale inequalities apply to j at or before the trigger cutoff
and i at the test stage. -/
structure Input (p : ℝ → V → β) (C : ℝ) (m i j : ℕ) (G : LabelPrefix.Group F) where
  B : ℝ
  Y : F.Record j → ℝ
  D : F.Record j → ℝ
  eligible : V → Prop
  scale : 1 ≤ m
  const : 0 ≤ C
  earlier : j ≤ i
  j_bound : (j:ℝ) ≤ 0.990 * logb 2 m
  i_bound : (i:ℝ) ≤ 0.994 * logb 2 m
  volume : ∑ l ∈ Icc 1 i, logb 2 (k.Q l) ≤ C * (2:ℝ)^i
  short : G.Short m
  located : ∀ w ∈ G.R i, ∀ v ∈ G.anchor w, ∀ u ∈ G.anchor w,
    p (2 * (m:ℝ) ^ (1.001:ℝ)) v = p (2 * (m:ℝ) ^ (1.001:ℝ)) u
  positive : ∀ w ∈ G.R j, 0 ≤ Y w
  penalty : ∀ w ∈ G.R j, D w ≤ C * (2:ℝ)^j
  total : ∀ v, (∑ w ∈ G.through j v, Y w) ≤ (2:ℝ) ^ throughExponent B m j

namespace Input
variable {G : LabelPrefix.Group F} (P : Input p C m i j G)

def fires (a : F.Record j) : Prop := cutoff P.B m < P.Y a * (2:ℝ) ^ P.D a

def prefixes (v : V) := (G.through j v).filter P.fires

omit [LinearOrder V] in
theorem prefix_bound (v : V) :
    ((P.prefixes v).card:ℝ) ≤ (2:ℝ) ^ prefixPower C m := by
  apply prefix_count (Y := P.Y) (D := P.D) (B := P.B) P.scale P.const P.j_bound
  · intro a ha
    exact P.penalty a (G.mem_through.mp (mem_filter.mp ha).1).1
  · exact fun a ha => (mem_filter.mp ha).2
  · apply le_trans _ (P.total v)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w hw _ =>
      P.positive w (G.mem_through.mp hw).1

def support (w : F.Record i) := G.sites P.eligible w

def enough (E : ℝ) (w : F.Record i) : Prop :=
  (m:ℝ) ^ (0.998:ℝ) ≤ (P.support w).card + E * (m:ℝ) ^ (0.25:ℝ)

def chosen (E : ℝ) :=
  (G.R i).filter fun w => P.fires (F.cut j w) ∧ P.enough E w

def atSite (E : ℝ) (v : V) :=
  (P.chosen E).filter fun w => v ∈ P.support w

theorem projected {w : F.Record i} {v : V} (h : w ∈ P.atSite E v) :
    F.cut j w ∈ P.prefixes (k.lower j i v) := by
  obtain ⟨h,hv⟩ := mem_filter.mp h
  obtain ⟨hw,ht,_⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨G.cut_through P.earlier
    (G.mem_through.mpr ⟨hw,G.sites_sub P.eligible w hv⟩),ht⟩

theorem at_site_bound (E : ℝ) (v : V) :
    ((P.atSite E v).card:ℝ) ≤ (2:ℝ) ^ classPower C m := by
  have sub : P.atSite E v ⊆ G.R i :=
    (filter_subset _ _).trans (filter_subset _ _)
  refine (count_fibers (d := (2:ℝ)^(6*C*(2:ℝ)^i)) (F.cut j) (P.atSite E v) (G.R i)
    (P.prefixes (k.lower j i v)) sub (fun _ hw => P.projected hw) ?_).trans ?_
  · intro a _
    rw [filter_congr_decidable (G.R i) (fun x => F.cut j x = a)
      (fun _ => Classical.propDecidable _)]
    exact G.fiber_count i a P.volume
  · exact (mul_le_mul_of_nonneg_right (P.prefix_bound _) (by positivity)).trans
      (lift_price P.scale P.const P.i_bound)

def packet (E : ℝ) : Packet p C E m where
  tests := (P.chosen E).image P.support
  fits := by
    intro U hU
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hU
    obtain ⟨h,_,he⟩ := mem_filter.mp hw
    have hs : P.support w ⊆ G.anchor w := G.sites_sub _ _
    exact ⟨(card_le_card hs).trans (G.size P.short w h),he,
      fun v hv u hu => P.located w h v (hs hv) u (hs hu)⟩
  count := by
    intro v
    have sub : ((P.chosen E).image P.support).filter (fun U => v ∈ U) ⊆
        (P.atSite E v).image P.support := by
      intro U hU
      obtain ⟨h,hv⟩ := mem_filter.mp hU
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,hv⟩,rfl⟩
    exact ((Nat.cast_le (α := ℝ)).mpr ((card_le_card sub).trans card_image_le)).trans
      (P.at_site_bound E v)

theorem tested {w : F.Record i} (hw : w ∈ G.R i) (hs : P.enough E w)
    (ht : P.fires (F.cut j w)) : P.support w ∈ (P.packet E).tests :=
  mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,ht,hs⟩,rfl⟩

/-- The positions used for a raw test are exactly the images of the
eligible nonomitted positions under the realized full-letter map. -/
def active (w : F.Record i) :=
  (G.placed (F.root w)).filter fun z => P.eligible (F.value w z)

theorem support_active (w : F.Record i) :
    P.support w = (P.active w).image (F.value w) := by
  ext v
  constructor
  · intro h
    obtain ⟨ha,he⟩ := G.mem_sites.mp h
    obtain ⟨z,hz,rfl⟩ := G.mem_anchor.mp ha
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,he⟩,rfl⟩
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact G.mem_sites.mpr ⟨G.mem_anchor.mpr ⟨z,hz,rfl⟩,he⟩

/-- The marker count may refer to the entire word. Remove at most
E m^0.25 omitted positions. Distinct letters let us use the remaining
markers as a lower bound for the number of eligible sites. -/
theorem enough_of_markers {w : F.Record i} (hd : F.Distinct)
    {J : L → ℕ} (he : ∀ v : V, J (k.forget v) = i → P.eligible v)
    (hJ : (m:ℝ) ^ (0.998:ℝ) ≤ ((range (F.len (F.root w))).filter
      fun z => J (F.letter (F.root w) z) = i).card)
    (ho : (((range (F.len (F.root w))) \ G.placed (F.root w)).card:ℝ) ≤
      E * (m:ℝ) ^ (0.25:ℝ)) :
    P.enough E w := by
  let T := range (F.len (F.root w))
  let O := T \ G.placed (F.root w)

  have su : T.filter (fun z => J (F.letter (F.root w) z) = i) ⊆ P.active w ∪ O := by
    intro z hz
    obtain ⟨ht,hz⟩ := mem_filter.mp hz
    by_cases hg : z ∈ G.placed (F.root w)
    · have eq : J (k.forget (F.value w z)) = i := by
        rw [F.forget_value w (mem_range.mp ht)]
        exact hz
      exact mem_union_left _ (mem_filter.mpr ⟨hg,he _ eq⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ht,hg⟩)
  have hi : Set.InjOn (F.value w) (↑(P.active w) : Set ℕ) := by
    apply (F.value_inj hd w).mono
    intro z hz
    exact mem_range.mpr (G.mem_placed.mp (mem_filter.mp hz).1).1
  have hc := (Nat.cast_le (α := ℝ)).mpr ((card_le_card su).trans (card_union_le _ _))
  rw [Nat.cast_add] at hc
  unfold enough
  rw [P.support_active w,card_image_of_injOn hi]
  exact hJ.trans (hc.trans (add_le_add le_rfl ho))

omit [LinearOrder V] in
/-- Equivalently one may use the slow alphabet conclusion of the
deletion argument, without choosing positions of the marked letters. -/
theorem enough_of_assignment [DecidableEq L] {w : F.Record i}
    {J : L → ℕ} {U O : Finset L}
    (hs : ¬ LocalDeletion.Marker.Data.poor J m U)
    (ho : (O.card:ℝ) ≤ E * (m:ℝ) ^ (1/4:ℝ))
    (ha : U \ O ⊆ (G.anchor w).image k.forget)
    (he : ∀ v : V, J (k.forget v) = LocalDeletion.Marker.Data.target m → P.eligible v) :
    P.enough E w := by
  have sub : LocalDeletion.Marker.Data.supply J m (U \ O) ⊆
      (P.support w).image k.forget := by
    intro u hu
    obtain ⟨h,hJ⟩ := mem_filter.mp hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (ha h)
    exact mem_image.mpr ⟨v,G.mem_sites.mpr ⟨hv,he v hJ⟩,rfl⟩
  have h := (LocalDeletion.Marker.Data.supply_lower hs ho).trans
    ((Nat.cast_le (α := ℝ)).mpr ((card_le_card sub).trans card_image_le))
  rw [show (998/1000:ℝ) = 0.998 by norm_num,show (1/4:ℝ) = 0.25 by norm_num] at h
  unfold enough
  exact sub_le_iff_le_add.mp h

#print axioms enough_of_assignment
#print axioms prefix_bound
#print axioms at_site_bound
#print axioms packet
#print axioms tested
#print axioms enough_of_markers
end Input
end MonitorExp.Late
