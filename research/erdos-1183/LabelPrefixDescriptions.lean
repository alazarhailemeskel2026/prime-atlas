import LabelPrefixTemplate
import LabelPrefixActual
import MonitorExpCodes

/-!
# Instantiating the geometric descriptions

The full word stores exactly one matrix code and the segment stores
only its original length and offset. Width, span and ordinary rounding
are recovered from any witness. The extension of a selected segment is
used only for its existence and the elementary length bounds.
-/

set_option autoImplicit false
open Finset GeoLabel MarkerReal LocalDeletion.Marker.Data
open scoped Classical
noncomputable section
namespace LabelPrefix

variable {L V σ γ : Type} [DecidableEq L] (E : Experiment L)
  (K : Keys L V E.N) (hK : K.slow = E.slow) {m : ℕ}

omit [DecidableEq L] in
/-- A slow stamp has no uncontrolled data beyond its written fields. -/
theorem stamp_eq {w v : Stamp L} (hs : w.scale = v.scale) (hk : w.original = v.original)
    (ho : w.off = v.off) (hl : w.len = v.len) (hc : w.code = v.code)
    (he : ∀ z, w.letter z = v.letter z) : w = v := by
  cases w
  cases v
  rw [Stamp.mk.injEq]
  exact ⟨hs,hk,ho,hl,funext he,hc⟩

omit [DecidableEq L] in
theorem stamp_letters {w v : Stamp L}
    (hw : 0 < w.len) (hl : w.len = v.len)
    (hw' : ∀ z, w.len ≤ z → w.letter z = w.letter 0)
    (hv' : ∀ z, v.len ≤ z → v.letter z = v.letter 0)
    (he : ∀ z < w.len, w.letter z = v.letter z) : ∀ z, w.letter z = v.letter z := by
  intro z
  rcases lt_or_ge z w.len with hz|hz
  · exact he z hz
  · rw [hw' z hz,hv' z (by rwa [← hl]),he 0 hw]

def wordAt (m : ℕ) (w : E.W) := w.val.scale = m
def sideAt (m : ℕ) (w : E.D) := w.val.scale = m

def wordTag (w : E.W) := (w.val.len, (0:ℕ), Tier.supplied (E.matrix w), false, false)
def sideTag (w : E.D) := (w.val.original,w.val.off)

omit [DecidableEq L] in
theorem word_default (w : E.W) (z : ℕ) (h : w.val.len ≤ z) : w.val.letter z = w.val.letter 0 := by
  obtain ⟨a,rfl⟩ := E.get_full w
  change a.val.k ≤ z at h
  simp [Experiment.base,Experiment.full,not_lt.mpr h]

theorem side_default (w : E.D) (z : ℕ) (h : w.val.len ≤ z) : w.val.letter z = w.val.letter 0 := by
  obtain ⟨a,rfl⟩ := E.get_cut w
  change a.val.len ≤ z at h
  simp [Experiment.sub,Experiment.cut,not_lt.mpr h]

omit [DecidableEq L] in
theorem full_pos (w : E.W) : 0 < w.val.len := by
  obtain ⟨a,rfl⟩ := E.get_full w
  exact (by decide : 0 < 2).trans_le (E.word_ok a).1.length

theorem side_pos (w : E.D) : 0 < w.val.len := by
  obtain ⟨a,rfl⟩ := E.get_cut w
  change 0 < a.val.len
  have h₁ := (E.side_ok a).long
  have h₂ := (E.side_ok a).valid.length
  omega

omit [DecidableEq L] in
theorem word_recover (w : E.W) (hw : wordAt E m w) (v : E.W) (hv : wordAt E m v)
    (hl : w.val.len = v.val.len) (ht : wordTag E w = wordTag E v)
    (he : ∀ z < w.val.len, w.val.letter z = v.val.letter z) : w = v := by
  have hcode : E.matrix w = E.matrix v :=
    Tier.supplied.inj (congrArg (fun t => t.2.2.1) ht)
  have hc : w.val.code = v.val.code := congrArg Subtype.val hcode
  apply Subtype.ext
  apply stamp_eq (Eq.trans hw (Eq.symm hv)) _ _ hl hc
    (stamp_letters (full_pos E w) hl (word_default E w) (word_default E v) he)
  · obtain ⟨a,rfl⟩ := E.get_full w
    obtain ⟨b,rfl⟩ := E.get_full v
    exact hl
  · obtain ⟨a,rfl⟩ := E.get_full w
    obtain ⟨b,rfl⟩ := E.get_full v
    rfl

theorem side_recover (w : E.D) (hw : sideAt E m w) (v : E.D) (hv : sideAt E m v)
    (hl : w.val.len = v.val.len) (ht : sideTag E w = sideTag E v)
    (he : ∀ z < w.val.len, w.val.letter z = v.val.letter z) : w = v := by
  apply Subtype.ext
  apply stamp_eq (Eq.trans hw (Eq.symm hv)) (congrArg Prod.fst ht) (congrArg Prod.snd ht)
    hl _ (stamp_letters (side_pos E w) hl (side_default E w) (side_default E v) he)
  obtain ⟨a,rfl⟩ := E.get_cut w
  obtain ⟨b,rfl⟩ := E.get_cut v
  rfl

theorem side_cost (hm : 1 ≤ m) :
    Bits (sideAt E m) (sideTag E) (3080 * (m:ℝ)^(0.28:ℝ)) := by
  have h := MonitorExp.Classes.count_power (n := 0) hm
    (by rw [Nat.cast_zero]; positivity) (le_refl (3080:ℝ))
  let T := range (m+2)
  have hh : (T ×ˢ T).card ≤ (m+2)^(0+40) := by
    unfold T
    rw [card_product,card_range,← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨_,⟨T ×ˢ T,hh,?_⟩,h⟩
  intro w hw
  obtain ⟨a,rfl⟩ := E.get_cut w
  change a.val.m = m at hw
  have hs := (E.side_ok a).inside
  have ht := (E.side_ok a).valid.short
  exact mem_product.mpr ⟨mem_range.mpr (show a.val.k < m+2 by omega),
    mem_range.mpr (show a.val.off < m+2 by omega)⟩

theorem side_frame (hm : 1 ≤ m) (hc : E.c.start ≤ m) :
    Frame (E.cutFamily K hK) (sideAt E m) (sideTag E) E.c m := by
  refine ⟨?_,?_,?_,side_cost E hm,side_recover E⟩
  · intro w hw
    obtain ⟨a,rfl⟩ := E.get_cut w
    change a.val.m = m at hw
    change a.val.len ≤ m
    have h := (E.side_ok a).inside
    have h' := (E.side_ok a).valid.short
    omega
  · intro a ha
    change a.val.m = m at ha
    exact E.c.internal_ordinary hc (ha ▸ (E.side_ok a).internal)
  · intro a ha
    change a.val.m = m at ha
    have h : a.val.len ≤ a.val.k := (Nat.le_add_left _ _).trans (E.side_ok a).inside
    have hq := (E.side_ok a).valid.span
    rw [ha] at hq
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr h) le_rfl)
      (Nat.cast_nonneg (α := ℝ) a.val.d)) hq

variable (M : Table σ γ)

omit [DecidableEq L] in
theorem word_cost (ha : MonitorExp.Classes.Actual E M) (hm : 1 ≤ m)
    (hu : E.c.U m ≤ 2*m) :
    Bits (wordAt E m) (wordTag E) (3080 * (m:ℝ)^(0.28:ℝ)) := by
  have h := MonitorExp.Classes.catalogue_bound E M ha hm hu (le_refl (3080:ℝ))
  refine ⟨_,⟨MonitorExp.Classes.catalogue E m,le_rfl,?_⟩,h⟩
  intro w hw
  exact (MonitorExp.Classes.full_member E (w := w) (m := m)
    hw (Nat.zero_le _) false false).1

omit [DecidableEq L] in
theorem word_frame (ha : MonitorExp.Classes.Actual E M) (hm : 1 ≤ m)
    (hu : E.c.U m ≤ 2*m) :
    Frame (E.fullFamily K hK) (wordAt E m) (wordTag E) E.c m := by
  refine ⟨?_,?_,?_,word_cost E M ha hm hu,word_recover E⟩
  · intro w hw
    obtain ⟨a,rfl⟩ := E.get_full w
    exact (E.word_ok a).1.short.trans_eq hw
  · intro a h
    change a.val.m = m at h
    rw [← h]
    exact (E.word_ok a).1.ordinary
  · intro a h
    change a.val.m = m at h
    rw [← h]
    exact (E.word_ok a).1.span

theorem block_frame (ha : MonitorExp.Classes.Actual E M) (hm : 1 ≤ m)
    (hu : E.c.U m ≤ 2*m) (J : L → ℕ) (k : ℕ) (t : Tier E.H) :
    Frame (E.fullFamily K hK) (block E K hK J m k t).select (wordTag E) E.c m :=
  (word_frame E K hK M ha hm hu).restrict
    (fun _ hw => (selected_scale E K hK J m k t hw).1)

#print axioms side_frame
#print axioms word_frame
#print axioms block_frame
end LabelPrefix
