import RealizedLabelsSlow
import GeoLabelAux
import GeoLabelForced
import RealizedLabelsWindow
import ForcedWordPilot

/-!
# Enlarged letters and upper sentinel classes

A chosen dyadic frequency table extends the slow alphabet by the norm
and auxiliary coordinates. The projection retains every entry with
index at least m^.9. Its exact fibers are finite classes for calibrating
the sentinel law. The multiplicity proof uses only the geometric entries
and holds uniformly in the choice of matrix and auxiliary frequencies.
-/

set_option autoImplicit false
open GeoLabel
open scoped Classical
noncomputable section

namespace RealizedLabels

variable {σ γ : Type} [Fintype σ] {N m x y : ℕ}
variable (S : Schedule) (M : Table σ γ) (F : Aux (Slow S M))

abbrev enlarged := GeoLabel.extend (slow S M) S.geo F

def threshold (m : ℕ) : ℝ := (m:ℝ)^(9/10:ℝ)

def enlargedHigh (m n : ℕ) :=
  (high S M (threshold m) n,
   (fun (j : ℕ) (_ : S.geo ≤ j) (_ : threshold m ≤ (index j:ℝ)) =>
     sphere (index j) n),
   (fun (j : ℕ) (_ : F.first ≤ j) (_ : threshold m ≤ ((2^j:ℕ):ℝ)) =>
     F.label (slow S M) j n))

theorem enlargedHigh_eq (m x y : ℕ) :
    enlargedHigh S M F m x = enlargedHigh S M F m y ↔
      high S M (threshold m) x = high S M (threshold m) y ∧
      (∀ j ≥ S.geo, threshold m ≤ (index j:ℝ) →
        sphere (index j) x = sphere (index j) y) ∧
      (∀ j ≥ F.first, threshold m ≤ ((2^j:ℕ):ℝ) →
        F.label (slow S M) j x = F.label (slow S M) j y) := by
  constructor
  · intro he
    exact ⟨congrArg Prod.fst he,
      fun j hj h => congrFun (congrFun (congrFun (congrArg (fun t => t.2.1) he) j) hj) h,
      fun j hj h => congrFun (congrFun (congrFun (congrArg (fun t => t.2.2) he) j) hj) h⟩
  · rintro ⟨hm,hg,hd⟩
    exact Prod.ext hm (Prod.ext (funext fun j => funext fun hj => funext (hg j hj))
      (funext fun j => funext fun hj => funext (hd j hj)))

theorem enlarged_high (m : ℕ) : Projects (enlarged S M F) (enlargedHigh S M F m) := by
  intro x y e
  apply (enlargedHigh_eq S M F m x y).mpr
  exact ⟨slow_high S M _ (congrArg Prod.fst e),
    fun j hj _ => congrFun (congrFun (congrArg (fun t => t.2.1) e) j) hj,
    fun j _ _ => congrFun (congrArg (fun t => t.2.2) e) j⟩

def cl (m : ℕ) : Sites N (enlarged S M F) → Set (Sites N (enlarged S M F)) :=
  fiber (enlarged S M F) (enlargedHigh S M F m)

theorem cl_eq (m : ℕ) (hx : x < N) (hy : y < N) :
    cl S M F m (site N (enlarged S M F) x) = cl S M F m (site N (enlarged S M F) y) ↔
      enlargedHigh S M F m x = enlargedHigh S M F m y :=
  (enlarged_high S M F m).fiber_site hx hy

theorem cl_high {u : ℝ} (hx : x < N) (hy : y < N) (hu : threshold m ≤ u)
    (e : cl S M F m (site N (enlarged S M F) x) =
      cl S M F m (site N (enlarged S M F) y)) :
    high S M u x = high S M u y := by
  have he := (cl_eq S M F m hx hy).mp e
  exact high_mono S M hu (congrArg Prod.fst he)

theorem cl_upper {u : ℝ} (hx : x < N) (hy : y < N) (hu : threshold m ≤ u)
    (e : cl S M F m (site N (enlarged S M F) x) =
      cl S M F m (site N (enlarged S M F) y)) :
    upper S M u (site N (slow S M) x) = upper S M u (site N (slow S M) y) :=
  (upper_eq S M u hx hy).mpr (cl_high S M F hx hy hu e)

theorem cl_aux {j : ℕ} (hx : x < N) (hy : y < N) (hj : F.first ≤ j)
    (hu : threshold m ≤ ((2^j:ℕ):ℝ))
    (e : cl S M F m (site N (enlarged S M F) x) =
      cl S M F m (site N (enlarged S M F) y)) :
    F.label (slow S M) j x = F.label (slow S M) j y :=
  ((enlargedHigh_eq S M F m x y).mp ((cl_eq S M F m hx hy).mp e)).2.2 j hj hu

theorem enlarged_norms (x y : ℕ) (he : enlarged S M F x = enlarged S M F y) :
    geometricNorms S.geo x = geometricNorms S.geo y := by
  funext j hj
  have hobs := ((slow_eq S M x y).mp (congrArg Prod.fst he)).2.1 j hj
  have hs : sphere (index j) x = sphere (index j) y :=
    congrFun (congrFun (congrArg (fun t => t.2.1) he) j) hj
  unfold geometricNorms normKey
  apply Prod.ext
  · funext t
    simp only [← yObs_eq]
    exact congrFun (congrArg (fun t => t.2.1) hobs) t
  · simp only [← sphere_eq, hs]

/-- All components and both frequency choices can vary with the experiment.
The threshold depends only on B and the first geometric exponent. -/
theorem multiplicity_after (B J : ℕ) :
    ∃ M₀ : ℕ, ∀ c : ForcedWord.Config, c.B = B → M₀ ≤ c.start →
      ∀ {σ γ : Type} [Fintype σ] (S : Schedule) (M : Table σ γ) (F : Aux (Slow S M)),
        S.geo = J → ∀ N,
        ForcedWord.Multiplicity c N (site N (enlarged S M F)) := by
  obtain ⟨M₀,h⟩ := forced_multiplicity B J
  refine ⟨M₀, ?_⟩
  intro c hc hm σ γ _ S M F he N
  subst J
  exact multiplicity (h c hc hm _ (enlarged S M F) (enlarged_norms S M F) N)

#print axioms enlargedHigh_eq
#print axioms cl_eq
#print axioms cl_upper
#print axioms cl_aux
#print axioms multiplicity_after

end RealizedLabels

end

/-!
# Geometry and prescribed observations in ordinary windows

The comparison data here identify the relations used by a moment
schedule with the realized coordinates of the experiment. They imply
within-word separation on regular starts, refinement on all starts
and the letter prescriptions used by the pair and triple counts.
-/

set_option autoImplicit false
open GeoLabel Finset PilotTransfer Erdos1183.CubicLabel
open scoped Classical
noncomputable section

namespace RealizedLabels

variable {σ γ V U : Type} [Fintype σ] {N d k m origin : ℕ} {L : ℝ}

def lowCut (m : ℕ) : ℝ := (m:ℝ)^(8/10:ℝ)
def stageCut (m : ℕ) : ℝ := 76/100 * Real.logb 2 m

theorem position_lt (h : origin + windowSpan d k ≤ N) (s : Fin d) (a : Fin k) :
    position origin s a < N :=
  ForcedWord.window_inside h s.isLt a.val a.isLt

theorem regular_iff (S : Schedule) (M : Table σ γ) {u : ℝ}
    (hf : origin + windowSpan d k ≤ N) (s : Fin d) :
    Function.Injective (fun i : Fin k =>
      upper S M u (site N (slow S M) (position origin s i))) ↔
    Function.Injective (fun i : Fin k => high S M u (position origin s i)) := by
  constructor
  · intro h i j he
    exact h ((upper_eq S M u (position_lt hf s i) (position_lt hf s j)).mpr he)
  · intro h i j he
    exact h ((upper_eq S M u (position_lt hf s i) (position_lt hf s j)).mp he)

theorem low_visible (hm : 1 ≤ m) (hv : threshold m ≤ (m:ℝ)/L) :
    lowCut m ≤ (m:ℝ)/L := by
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm : (1:ℝ) ≤ m)
    (by norm_num : (8/10:ℝ) ≤ 9/10)).trans hv

/-- Schedule data at one window. The equalities allow any lossless
recoding of the actual upper and stage coordinates. -/
structure Matches (S : Schedule) (M : Table σ γ) (F : Aux (Slow S M))
    (Q P : ℕ → ℕ) (N origin m : ℕ) (L : ℝ) (W : WindowMoment.Schedule V U d k) : Prop where
  fit : origin + windowSpan d k ≤ N
  low : lowCut m ≤ (m:ℝ)/L
  high : threshold m ≤ (m:ℝ)/L
  regular : ∀ s, W.regular s → Function.Injective (fun i : Fin k =>
    upper S M ((m:ℝ)/L) (site N (slow S M) (position origin s i)))
  sentinel : ∀ s t i j, W.upper s i = W.upper t j ↔
    cl S M F m (site N (enlarged S M F) (position origin s i)) =
    cl S M F m (site N (enlarged S M F) (position origin t j))
  potential_eq : ∀ j s t a b, W.label j s a = W.label j t b ↔
    potential (slow S M) Q P (upper (N:=N) S M (lowCut m)) (stageCut m) j (position origin s a) =
    potential (slow S M) Q P (upper (N:=N) S M (lowCut m)) (stageCut m) j (position origin t b)

namespace Matches

variable {S : Schedule} {M : Table σ γ} {F : Aux (Slow S M)}
  {Q P : ℕ → ℕ} {W : WindowMoment.Schedule V U d k}
  (h : Matches S M F Q P N origin m L W)

include h

theorem geometry : W.Geometry := by
  refine schedule_geometry (slow S M) Q P (upper (N:=N) S M (lowCut m)) (stageCut m)
    W origin (fun x => upper S M ((m:ℝ)/L) (site N (slow S M) x))
    (position_lt h.fit) h.regular ?_ ?_ h.potential_eq
  · intro x _ y _ he
    exact upper_mono S M h.low he
  · intro s a b he
    exact cl_upper S M F (position_lt h.fit s a) (position_lt h.fit s b)
      h.high ((h.sentinel s s a b).mp he)

variable {s t : Fin d} {a b : Fin k} {i : ℕ}

theorem sentinel_high (he : W.upper s a = W.upper t b) :
    RealizedLabels.high S M (threshold m) (position origin s a) =
      RealizedLabels.high S M (threshold m) (position origin t b) :=
  cl_high S M F (position_lt h.fit s a) (position_lt h.fit t b) le_rfl
    ((h.sentinel s t a b).mp he)

theorem potential_high (he : W.label i s a = W.label i t b) :
    RealizedLabels.high S M (lowCut m) (position origin s a) =
      RealizedLabels.high S M (lowCut m) (position origin t b) := by
  apply (upper_eq S M _ (position_lt h.fit s a) (position_lt h.fit t b)).mp
  exact potential_lo (slow S M) Q P (upper (N:=N) S M (lowCut m)) (stageCut m)
    ((h.potential_eq i s t a b).mp he)

theorem sentinel_matrix (he : W.upper s a = W.upper t b) :
    ∀ j ≥ M.first, threshold m ≤ ((j^4:ℕ):ℝ) →
      M.value (position origin s a) 0 0 j = M.value (position origin t b) 0 0 j :=
  ((high_eq S M _ _ _).mp (h.sentinel_high he)).1

theorem potential_matrix (he : W.label i s a = W.label i t b) :
    ∀ j ≥ M.first, lowCut m ≤ ((j^4:ℕ):ℝ) →
      M.value (position origin s a) 0 0 j = M.value (position origin t b) 0 0 j :=
  ((high_eq S M _ _ _).mp (h.potential_high he)).1

theorem later_stage (hi : stageCut m < i) (he : W.label i s a = W.label i t b) :
    stage N (slow S M) Q P i (position origin s a) =
      stage N (slow S M) Q P i (position origin t b) :=
  (potential_late (slow S M) Q P (upper (N:=N) S M (lowCut m)) (stageCut m)
    hi _ _).mp ((h.potential_eq i s t a b).mp he)

theorem stage_slots (hi : stageCut m < i) (he : W.label i s a = W.label i t b) :
    ∀ j ∈ Icc 1 i, pair (Q j) (P j) (position origin s a) =
      pair (Q j) (P j) (position origin t b) :=
  ((stage_eq_raw (slow S M) Q P i (position_lt h.fit s a)
    (position_lt h.fit t b)).mp (h.later_stage hi he)).2

theorem stage_slots_of_large (hi : ⌊(990/1000:ℝ)*Real.logb 2 m⌋₊ < i)
    (he : W.label i s a = W.label i t b) :
    ∀ j ∈ Icc 1 i, pair (Q j) (P j) (position origin s a) =
      pair (Q j) (P j) (position origin t b) := by
  refine h.stage_slots ?_ he
  have hv : 0 < (i:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hi)
  have ht := (Nat.lt_floor_add_one ((990/1000:ℝ)*Real.logb 2 m)).trans_le
    (show ((⌊(990/1000:ℝ)*Real.logb 2 m⌋₊:ℕ):ℝ)+1 ≤ i by exact_mod_cast Nat.succ_le_of_lt hi)
  unfold stageCut
  linarith

end Matches

#print axioms Matches.geometry
#print axioms Matches.potential_matrix
#print axioms Matches.sentinel_matrix
#print axioms Matches.stage_slots_of_large

end RealizedLabels
