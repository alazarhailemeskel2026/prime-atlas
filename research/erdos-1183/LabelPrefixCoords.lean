import LabelPrefixKeys

/-!
# Positional records without multiplicity of witnesses

X indexes progressions and W the underlying ordered slow records. The
latter may include a matrix class, original length, segment offset, or
other slow data. At stage i the record observes the index in W, all
letters in order and precisely the i divisor classes at indices 1 to i.
Projection and evaluation are computed using an arbitrary realizing
progression. Their values coincide for every choice of representative.
-/

set_option autoImplicit false
open Finset Erdos1183.CubicLabel
open scoped Classical
noncomputable section
namespace LabelPrefix
variable {L V W X : Type} {N : ℕ} {K : Keys L V N}

structure Family (K : Keys L V N) (W X : Type) where
  len : W → ℕ
  letter : W → ℕ → L
  base : X → W
  start : X → ℕ
  step : X → ℕ
  fits : ∀ a z, z < len (base a) → start a + z * step a < N
  agrees : ∀ a z, z < len (base a) → K.slow (start a + z * step a) = letter (base a) z

namespace Family

variable (F : Family K W X) {i j z : ℕ} {a b : X}

def Distinct : Prop :=
  ∀ w, Set.InjOn (F.letter w) (↑(range (F.len w)) : Set ℕ)

def pos (a : X) (z : ℕ) := F.start a + z * F.step a

def observe (i : ℕ) (a : X) : W × (ℕ → Option V) × (ℕ → Option ℕ) :=
  (F.base a,
    (fun z => if z < F.len (F.base a) then some (K.site i (F.pos a z)) else none),
    fun j => if j ∈ Icc 1 i then some (level (K.Q j) (F.step a)) else none)

/-- The length is part of the slow data and all coordinates are retained,
including omitted positions. -/
theorem observe_eq :
    F.observe i a = F.observe i b ↔
    F.base a = F.base b ∧
    (∀ z < F.len (F.base a), K.site i (F.pos a z) = K.site i (F.pos b z)) ∧
    ∀ j ∈ Icc 1 i, level (K.Q j) (F.step a) = level (K.Q j) (F.step b) := by
  constructor
  · intro h
    obtain ⟨hw,hf⟩ := Prod.mk.inj h
    obtain ⟨hp,hd⟩ := Prod.mk.inj hf
    refine ⟨hw,?_,?_⟩
    · intro z hz
      have hz' := congrFun hp z
      simpa only [← hw,if_pos hz,Option.some.injEq] using hz'
    · intro j hj
      simpa only [if_pos hj,Option.some.injEq] using congrFun hd j
  · rintro ⟨hw,hp,hd⟩
    refine Prod.ext hw (Prod.ext ?_ ?_)
    · funext z
      change (if z < F.len (F.base a) then some (K.site i (F.pos a z)) else none) =
        (if z < F.len (F.base b) then some (K.site i (F.pos b z)) else none)
      rw [← hw]
      by_cases h : z < F.len (F.base a)
      · rw [if_pos h,if_pos h,hp z h]
      · rw [if_neg h,if_neg h]
    · funext j
      change (if j ∈ Icc 1 i then some (level (K.Q j) (F.step a)) else none) =
        (if j ∈ Icc 1 i then some (level (K.Q j) (F.step b)) else none)
      by_cases h : j ∈ Icc 1 i
      · rw [if_pos h,if_pos h,hd j h]
      · rw [if_neg h,if_neg h]

theorem observe_zero (a b : X) : F.observe 0 a = F.observe 0 b ↔ F.base a = F.base b := by
  rw [F.observe_eq]
  refine ⟨And.left,fun h => ⟨h,?_,?_⟩⟩
  · intro z hz
    have hz' : z < F.len (F.base b) := h ▸ hz
    exact (K.zero_eq (F.fits a _ hz) (F.fits b _ hz')).mpr
      ((F.agrees a z hz).trans ((congrArg (fun w => F.letter w z) h).trans
        (F.agrees b z hz').symm))
  · intro j hj
    simp at hj

theorem observe_earlier (hj : j ≤ i) (h : F.observe i a = F.observe i b) :
    F.observe j a = F.observe j b := by
  obtain ⟨hw,hp,hd⟩ := F.observe_eq.mp h
  refine F.observe_eq.mpr ⟨hw,?_,?_⟩
  · intro z hz
    exact K.earlier (F.fits a _ hz) (F.fits b _ (hw ▸ hz)) (hp z hz) hj
  · intro t ht
    exact hd t (mem_Icc.mpr ⟨(mem_Icc.mp ht).1,(mem_Icc.mp ht).2.trans hj⟩)

variable [Fintype X]

abbrev Record (i : ℕ) := ↥(univ.image (F.observe i))

def read (i : ℕ) (a : X) : F.Record i :=
  ⟨F.observe i a,mem_image_of_mem _ (mem_univ a)⟩

theorem read_eq : F.read i a = F.read i b ↔ F.observe i a = F.observe i b :=
  Subtype.ext_iff

theorem realized (w : F.Record i) : ∃ a : X, F.read i a = w := by
  obtain ⟨a,_,ha⟩ := mem_image.mp w.property
  exact ⟨a,Subtype.ext ha⟩

def rep (w : F.Record i) : X := (F.realized w).choose

@[simp] theorem read_rep (w : F.Record i) : F.read i (F.rep w) = w :=
  (F.realized w).choose_spec

def root (w : F.Record i) := F.base (F.rep w)
def origin (w : F.Record i) := F.start (F.rep w)
def stride (w : F.Record i) := F.step (F.rep w)
def coordinate (w : F.Record i) (z : ℕ) := F.pos (F.rep w) z
def value (w : F.Record i) (z : ℕ) := K.site i (F.coordinate w z)
def divisor (w : F.Record i) (j : ℕ) := level (K.Q j) (F.stride w)

theorem coordinate_eq (w : F.Record i) (z : ℕ) :
    F.coordinate w z = F.origin w + z * F.stride w := rfl

theorem inside (w : F.Record i) (hz : z < F.len (F.root w)) : F.coordinate w z < N :=
  F.fits (F.rep w) _ hz

theorem forget_value (w : F.Record i) (hz : z < F.len (F.root w)) :
    K.forget (F.value w z) = F.letter (F.root w) z :=
  (K.drop _ _).trans (F.agrees (F.rep w) _ hz)

theorem agree (w : F.Record i) (h : F.read i a = w) :
    F.root w = F.base a ∧
    (∀ z < F.len (F.root w), F.value w z = K.site i (F.pos a z)) ∧
    ∀ j ∈ Icc 1 i, F.divisor w j = level (K.Q j) (F.step a) :=
  F.observe_eq.mp (F.read_eq.mp ((F.read_rep w).trans h.symm))

@[simp] theorem root_read (i : ℕ) (a : X) : F.root (F.read i a) = F.base a :=
  (F.agree _ rfl).1

theorem value_read (i : ℕ) (a : X) (hz : z < F.len (F.base a)) :
    F.value (F.read i a) z = K.site i (F.pos a z) :=
  (F.agree _ rfl).2.1 _ (by rwa [F.root_read])

theorem divisor_read (i : ℕ) (a : X) (hj : j ∈ Icc 1 i) :
    F.divisor (F.read i a) j = level (K.Q j) (F.step a) :=
  (F.agree _ rfl).2.2 _ hj

theorem ext {w v : F.Record i} (hw : F.root w = F.root v)
    (hz : ∀ z < F.len (F.root w), F.value w z = F.value v z)
    (hd : ∀ j ∈ Icc 1 i, F.divisor w j = F.divisor v j) : w = v :=
  (F.read_rep w).symm.trans ((F.read_eq.mpr (F.observe_eq.mpr
    ⟨hw,hz,hd⟩)).trans (F.read_rep v))

theorem zero_inj : Function.Injective (fun w : F.Record 0 => F.root w) := by
  intro w v h
  exact (F.read_rep w).symm.trans ((F.read_eq.mpr ((F.observe_zero _ _).mpr h)).trans
    (F.read_rep v))

/-- Project to the first j stages. The projection identities use j ≤ i. -/
def cut (j : ℕ) (w : F.Record i) : F.Record j := F.read j (F.rep w)

theorem cut_read (hj : j ≤ i) (a : X) :
    F.cut j (F.read i a) = F.read j a :=
  F.read_eq.mpr (F.observe_earlier hj (F.read_eq.mp (F.read_rep _)))

@[simp] theorem cut_self (w : F.Record i) : F.cut i w = w := F.read_rep w

theorem cut_cut {t : ℕ} (ht : t ≤ j) (w : F.Record i) :
    F.cut t (F.cut j w) = F.cut t w := F.cut_read ht _

@[simp] theorem root_cut (j : ℕ) (w : F.Record i) : F.root (F.cut j w) = F.root w :=
  F.root_read _ _

theorem value_cut (j : ℕ) (w : F.Record i) (hz : z < F.len (F.root w)) :
    F.value (F.cut j w) z = K.site j (F.coordinate w z) := F.value_read _ _ hz

theorem lower_value (hj : j ≤ i) (w : F.Record i) (hz : z < F.len (F.root w)) :
    K.lower j i (F.value w z) = F.value (F.cut j w) z := by
  rw [F.value_cut j w hz]
  exact K.lower_read hj (F.inside w hz)

theorem divisor_cut {t : ℕ} (w : F.Record i) (ht : t ∈ Icc 1 j) :
    F.divisor (F.cut j w) t = F.divisor w t := F.divisor_read _ _ ht

theorem value_inj (hd : F.Distinct) (w : F.Record i) :
    Set.InjOn (F.value w) (↑(range (F.len (F.root w))) : Set ℕ) := by
  intro z hz t ht he
  apply hd _ hz ht
  rw [← F.forget_value w (mem_range.mp hz),← F.forget_value w (mem_range.mp ht),he]

#print axioms cut_read
#print axioms ext
#print axioms lower_value
#print axioms divisor_cut
end Family
end LabelPrefix
