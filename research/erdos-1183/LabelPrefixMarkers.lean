import LabelPrefixGroup
import LocalDeletionSection

/-!
# From the simultaneous marker assignment to ordered monitor classes

Filter a fixed length and tier only after taking the marker counts.
The allowed slow letters at regular tiers exclude omissions. A repeated
tier keeps every letter. Agreement of slow projections preserves the
allowed set, all supply counts and the number of late positions.
-/

set_option autoImplicit false
open Finset LocalDeletion.Marker.Data LocalDeletion.Marker.Scale
open scoped Classical
noncomputable section
namespace LabelPrefix

variable {L V W X H : Type} {N : ℕ} {K : Keys L V N} {F : Family K W X}
  [DecidableEq L] {A : W → Word L H}

structure Aligned (F : Family K W X) (A : W → Word L H) : Prop where
  distinct : F.Distinct
  sites : ∀ w, (range (F.len w)).image (F.letter w) = (A w).line.sites

namespace Aligned

variable (P : Aligned F A) (R : W → Prop) (J : L → ℕ) (m k : ℕ) (t : Tier H)

def allow (a : Word L H) : Tier H → Finset L
  | .poor _ => a.anchors
  | .supplied _ => a.anchors
  | .repeated => a.line.sites

def applyTier (w : W) : Tier H → Prop
  | .poor d => (A w).regular ∧ (A w).matrix = d ∧ poor J m (A w).line.sites
  | .supplied d => (A w).regular ∧ (A w).matrix = d ∧ ¬ poor J m (A w).line.sites
  | .repeated => R w

theorem allow_sub (a : Word L H) : allow a t ⊆ a.line.sites := by
  cases t with
  | poor _ | supplied _ => exact sdiff_subset
  | repeated => exact Subset.rfl

include P in
theorem len_eq (w : W) : F.len w = (A w).line.sites.card := by
  rw [← P.sites,card_image_of_injOn (P.distinct _),card_range]

def block : Group F where
  select w := (A w).line.scale = m ∧ F.len w = k ∧ applyTier (A := A) R J m w t ∧
    (allow (A w) t).Nonempty
  allowed w := allow (A w) t
  nonempty w h := by
    obtain ⟨u,hu⟩ := h.2.2.2
    have hv := allow_sub t (A w) hu
    rw [← P.sites w] at hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact ⟨z,mem_range.mp hz,hu⟩

theorem short (hk : k ≤ m) : (P.block R J m k t).Short m :=
  fun _ h => h.2.1.trans_le hk

theorem active {w : W} (hm : (A w).line.scale = m) (hk : F.len w = k)
    (ha : applyTier (A := A) R J m w t) (ho : (A w).omitted.card < k) :
    (P.block R J m k t).select w := by
  refine ⟨hm,hk,ha,?_⟩
  have h : ((A w).line.sites \ (A w).omitted).Nonempty := by
    apply sdiff_nonempty.mpr
    intro he
    have hh := (P.len_eq w).trans_le (card_le_card he)
    rw [hk] at hh
    exact (not_le_of_gt ho) hh
  cases t with
  | poor _ | supplied _ => exact h
  | repeated => exact h.mono sdiff_subset

theorem in_tier [Fintype W] (u : L) :
    (P.block R J m k t).initial u ⊆ selected J A R m u t := by
  intro w hw
  obtain ⟨⟨hm,_,ht,_⟩,z,hz,hu⟩ := (mem_filter.mp hw).2
  have ha : u ∈ allow (A w) t := hu ▸ ((P.block R J m k t).mem_placed.mp hz).2
  cases t with
  | poor d =>
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        ⟨hm,ht.1,ht.2.1,ha⟩⟩,ht.2.2⟩
  | supplied d =>
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        ⟨hm,ht.1,ht.2.1,ha⟩⟩,ht.2.2⟩
  | repeated =>
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,hm⟩,ht⟩

variable [Fintype X] {i : ℕ}

theorem project (w : F.Record i) :
    ((P.block R J m k t).anchor w).image K.forget = allow (A (F.root w)) t := by
  let G := P.block R J m k t
  ext u
  constructor
  · intro hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨z,hz,rfl⟩ := G.mem_anchor.mp hv
    rw [F.forget_value w (G.mem_placed.mp hz).1]
    exact (G.mem_placed.mp hz).2
  · intro hu
    have hs := allow_sub t (A (F.root w)) hu
    rw [← P.sites] at hs
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨_,G.mem_anchor.mpr ⟨z,G.mem_placed.mpr ⟨mem_range.mp hz,hu⟩,rfl⟩,
      F.forget_value _ (mem_range.mp hz)⟩

theorem filtered (w : F.Record i) (p : L → Prop) [DecidablePred p] :
    (((P.block R J m k t).anchor w).filter fun v => p (K.forget v)).card =
      ((allow (A (F.root w)) t).filter p).card := by
  rw [← P.project R J m k t w,filter_image]
  exact (card_image_of_injOn (((P.block R J m k t).project_inj P.distinct w).mono
    (filter_subset _ _))).symm

theorem available {d : H} {w : F.Record i}
    (hw : w ∈ (P.block R J m k (.supplied d)).R i) (eligible : V → Prop)
    (he : ∀ v ∈ (P.block R J m k (.supplied d)).anchor w,
      J (K.forget v) = target m → eligible v) :
    need m - (A (F.root w)).omitted.card ≤
      (((P.block R J m k (.supplied d)).sites eligible w).card:ℝ) := by
  let G := P.block R J m k (.supplied d)
  have hp : ¬ poor J m (A (F.root w)).line.sites := (G.mem_R.mp hw).2.2.1.2.2
  apply le_trans (remaining (O := (A (F.root w)).omitted) hp)
  apply Nat.cast_le.mpr
  change ((allow (A (F.root w)) (.supplied d)).filter fun u => J u = target m).card ≤ _
  rw [← P.filtered R J m k (.supplied d) w (fun u => J u = target m)]
  apply card_le_card
  intro v hv
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
  exact G.mem_sites.mpr ⟨h₁,he v h₁ h₂⟩

variable [Fintype W] {D : Type} {S : D → Segment L} {B : ℕ → H → ℝ} {e : ℕ → ℝ}
  {β ℓ : ℝ} {n₀ : ℕ} {p : Constants} {f : ∀ d, ↥(S d).keep → Fin (S d).M}

theorem late (h : Assignment A S B β J f)
    {w : F.Record i} (hw : w ∈ (P.block R J m k t).R i) (j : ℕ) :
    ((((P.block R J m k t).anchor w).filter fun v => j < J (K.forget v)).card:ℝ)
      ≤ k * β := by
  have hk : F.len (F.root w) = k := ((P.block R J m k t).mem_R.mp hw).2.1
  have hw' := (h.words (F.root w)).late j
  rw [← P.len_eq,hk] at hw'
  rw [P.filtered R J m k t w (fun u => j < J u)]
  exact (Nat.cast_le.mpr (card_le_card
    (filter_subset_filter _ (allow_sub t (A (F.root w)))))).trans hw'

omit [Fintype X] in
theorem incidence (h : Conclusion A S B R p β ℓ e n₀ J f) (hm : n₀ ≤ m) (u : L) :
    (((P.block R J m k t).initial u).card:ℝ) ≤
      bits (exponent B (repeatCost p ℓ) m t + e m) :=
  (Nat.cast_le.mpr (card_le_card (P.in_tier R J m k t u))).trans (h.incidence m hm u t)

#print axioms project
#print axioms available
#print axioms late
#print axioms incidence
end Aligned
end LabelPrefix
