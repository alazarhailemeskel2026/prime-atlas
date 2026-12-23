import MonitorListsSummary

/-!
# Rows of a single class, length, parameter and prior orientation

Each member of R carries all its allowed letters as anchors. The eligible
subset contributes the product for the present stage. The assignment of
a nonnegative mass has total at most one at each anchor separately.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace MonitorLists

structure Family (α V β : Type) where
  R : Finset α
  anchor : α → Finset V
  sites : α → Finset V
  cls : V → β
  p : α → ℝ
  m : ℕ
  lim : ℕ
  used : ∀ w ∈ R, (anchor w).Nonempty
  size : ∀ w ∈ R, (anchor w).card ≤ m
  sub : ∀ w ∈ R, sites w ⊆ anchor w
  inj : ∀ w ∈ R, Set.InjOn cls (sites w)
  pos : ∀ w ∈ R, 0 < p w
  total : ∀ v : V, (∑ w ∈ R with v ∈ anchor w, p w) ≤ 1
  four : ∀ v : V, ∀ B : Finset β, B.card = 4 →
    ((R.filter fun w => v ∈ anchor w).filter fun w => B ⊆ (sites w).image cls).card ≤ lim

namespace Family
variable {α V β : Type} (P : Family α V β)

def through (v : V) : Finset α := P.R.filter fun w => v ∈ P.anchor w

theorem through_iff {v : V} {w : α} :
    w ∈ P.through v ↔ w ∈ P.R ∧ v ∈ P.anchor w := mem_filter

theorem mem {v : V} {w : α} (hw : w ∈ P.through v) : w ∈ P.R := (P.through_iff.mp hw).1

theorem active_size {w : α} (hw : w ∈ P.R) : (P.sites w).card ≤ P.m :=
  (card_le_card (P.sub w hw)).trans (P.size w hw)

theorem mass_le {w : α} (hw : w ∈ P.R) : P.p w ≤ 1 := by
  obtain ⟨v,hv⟩ := P.used w hw
  apply le_trans _ (P.total v)
  exact single_le_sum (f := P.p) (fun w hw => (P.pos w (P.mem hw)).le)
    (P.through_iff.mpr ⟨hw,hv⟩)

def data (v : V) : System α β where
  U := P.through v
  labels w := (P.sites w).image P.cls
  m := P.m
  lim := P.lim
  length _ hw := card_image_le.trans (P.active_size (P.mem hw))
  four := P.four v
  p := P.p
  nonneg w hw := (P.pos w (P.mem hw)).le
  subprob := P.total v

/-- For unused pairs the default value v never enters a test. -/
def point (v : V) (y : α × β) : V :=
  if h : ∃ u ∈ P.sites y.1, P.cls u = y.2 then h.choose else v

theorem point_spec {v : V} {w : α} {b : β} (hb : b ∈ (P.data v).labels w) :
    P.point v (w,b) ∈ P.sites w ∧ P.cls (P.point v (w,b)) = b := by
  have h := mem_image.mp hb
  rw [point,dif_pos h]
  exact h.choose_spec

theorem point_eq {w : α} (hw : w ∈ P.R) {u : V} (hu : u ∈ P.sites w) (v : V) :
    P.point v (w,P.cls u) = u := by
  have h := P.point_spec (v := v) (w := w) (mem_image_of_mem _ hu)
  exact P.inj w hw h.1 hu h.2

theorem value_eq (v : V) (f : V → ℝ) {w : α} (hw : w ∈ P.R) :
    (P.data v).value (f ∘ P.point v) w = ∏ u ∈ P.sites w, f u := by
  change (∏ b ∈ (P.sites w).image P.cls, f (P.point v (w,b))) = _
  rw [prod_image (P.inj w hw)]
  exact prod_congr rfl fun u hu => congrArg f (P.point_eq hw hu v)

theorem class_of_pair (v : V) {l : List α} {y : α × β} (hy : y ∈ (P.data v).row l) :
    P.point v y ∈ P.sites y.1 ∧ P.cls (P.point v y) = y.2 :=
  P.point_spec ((P.data v).source hy).2

theorem point_inj (v : V) (l : List α) :
    Set.InjOn (P.point v) ((P.data v).row l) := by
  intro x hx y hy e
  apply (P.data v).separated l hx hy
  exact (P.class_of_pair v hx).2.symm.trans
    ((congrArg P.cls e).trans (P.class_of_pair v hy).2)

def listSites (v : V) (l : List α) : Finset V :=
  ((P.data v).row l).image (P.point v)

theorem list_separated (v : V) (l : List α) :
    Set.InjOn P.cls (P.listSites v l) := by
  intro x hx y hy e
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact congrArg (P.point v) ((P.data v).separated l ha hb
    ((P.class_of_pair v ha).2.symm.trans (e.trans (P.class_of_pair v hb).2)))

theorem list_size {v : V} {l : List α} (h : valid (P.data v).step l) :
    (P.listSites v l).card ≤ l.length * P.m :=
  card_image_le.trans ((P.data v).row_length h)

/-- An incident list was constructed for an anchor that occurs
together with this site in one of the original records. -/
theorem list_anchor {v u : V} {l : List α} (h : valid (P.data v).step l)
    (hu : u ∈ P.listSites v l) :
    v ∈ (P.through u).biUnion P.anchor := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  have ha := (P.data v).valid_sub h (List.mem_toFinset.mpr ((P.data v).source hy).1)
  have hw := P.mem ha
  exact mem_biUnion.mpr ⟨y.1,P.through_iff.mpr ⟨hw,
    P.sub y.1 hw (P.class_of_pair v hy).1⟩,(P.through_iff.mp ha).2⟩

#print axioms value_eq
#print axioms list_anchor
end Family
end MonitorLists
