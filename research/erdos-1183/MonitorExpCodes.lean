import MonitorExpClasses
import MarkerRealRecords
import MarkerRealCodes

/-!
# The actual matrix codes at a fixed scale

Restrict the experiment's all-scale alphabet to attained codes at m.
At each length the matrix cover uses k+2 possibilities per retained
index. Summing over the allowed lengths and adding the other class
parameters gives the same bound independently of the total interval
length and the number of other scales.
-/

set_option autoImplicit false
open Finset MarkerReal MatrixLabel
open LocalDeletion.Marker.Data (Tier)
open scoped Classical
noncomputable section
namespace MonitorExp.Classes

variable {L σ γ : Type} (E : Experiment L) (A : GeoLabel.Table σ γ)
  {m k : ℕ} {C : ℝ}

def atLength (m k : ℕ) :=
  E.words.filter fun a => a.m = m ∧ a.k = k

def allCodes (m : ℕ) : Finset Code :=
  (range (m+1)).biUnion fun k => (atLength E m k).image E.classOf

def codes (m : ℕ) : Finset E.H :=
  univ.filter fun c => c.val ∈ allCodes E m

theorem member {w : E.W} (hw : w.val.scale = m) : E.matrix w ∈ codes E m := by
  obtain ⟨a,rfl⟩ := E.get_full w
  change a.val.m = m at hw
  have hk := (E.word_ok a).1.short.trans_eq hw
  refine mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨a.val.k,mem_range.mpr
    (Nat.lt_succ_of_le hk),?_⟩⟩
  exact mem_image.mpr ⟨a.val,mem_filter.mpr ⟨a.property,hw,rfl⟩,rfl⟩

def Actual : Prop :=
  ∀ a ∈ E.words, E.classOf a = MarkerReal.code A E.c a.m a.k a.x a.d

theorem atLength_bound (h : Actual E A) (hk : k ≤ m) :
    ((atLength E m k).image E.classOf).card ≤ (m+2)^(A.early (E.c.U m)).card := by
  let observe (a : Run) := MarkerReal.encode A (E.c.h m) (E.c.U m) k a.x a.d
  have hc : Cost (fun _ => True) observe ((k+2)^(A.early (E.c.U m)).card) :=
    MarkerReal.encode_cost A _ _ _ _ Run.x Run.d
  have he : (atLength E m k).image E.classOf = (atLength E m k).image observe := by
    apply image_congr
    intro a ha
    obtain ⟨ha,hm,hk'⟩ := mem_filter.mp ha
    rw [h a ha,hm,hk']
    rfl
  rw [he]
  exact (hc.card_image _ (fun _ _ => trivial)).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right hk 2) _)

theorem codes_bound (h : Actual E A) (m : ℕ) :
    (codes E m).card ≤ (m+1) * (m+2)^(A.early (E.c.U m)).card := by
  have sub : (codes E m).card ≤ (allCodes E m).card :=
    card_le_card_of_injOn Subtype.val (fun c hc => (mem_filter.mp hc).2)
      Subtype.val_injective.injOn
  apply sub.trans
  apply (card_biUnion_le_card_mul (range (m+1))
    (fun k => (atLength E m k).image E.classOf) _
    (fun k hk => atLength_bound E A h (Nat.le_of_lt_succ (mem_range.mp hk)))).trans
  rw [card_range]

/-- A finite scale-specific catalogue, as required by both
the product tests and the late balance tests. -/
def catalogue (E : Experiment L) (m : ℕ) := tags (codes E m) m

theorem catalogue_bound (h : Actual E A) (hm : 1 ≤ m) (hU : E.c.U m ≤ 2*m)
    (hC : 3080 ≤ C) :
    ((catalogue E m).card:ℝ) ≤ (2:ℝ) ^ (C * (m:ℝ)^(0.28:ℝ)) := by
  have hn := A.early_card hU
  rw [Fintype.card_coe] at hn
  exact tags_count _ hm hn hC (codes_bound E A h m)

/-- Every full word appears at its own length. -/
theorem full_member {w : E.W} (hw : w.val.scale = m)
    {j : ℕ} (hj : j ≤ m) (a b : Bool) :
    (w.val.len,j,Tier.supplied (E.matrix w),a,b) ∈ catalogue E m ∧
    (w.val.len,j,Tier.poor (E.matrix w),a,b) ∈ catalogue E m ∧
    (w.val.len,j,Tier.repeated,a,b) ∈ catalogue E m := by
  have hk : w.val.len ≤ m := by
    obtain ⟨x,rfl⟩ := E.get_full w
    exact (E.word_ok x).1.short.trans_eq hw
  have hc := member E hw
  exact ⟨mem_tags.mpr ⟨hk,hj,supplied hc⟩,
    mem_tags.mpr ⟨hk,hj,poor hc⟩,mem_tags.mpr ⟨hk,hj,repeated _⟩⟩

#print axioms catalogue_bound
#print axioms full_member
end MonitorExp.Classes
