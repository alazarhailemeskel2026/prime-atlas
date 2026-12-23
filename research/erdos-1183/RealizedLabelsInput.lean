import RealizedLabelsGrid
import ForcedWordGrid
import ForcedWordTransport
import ForcedWord

/-!
# Finite pilot input from realized coordinates

Transport the two word-count estimates from the actual coordinate
functions to their finite image. The interval, coordinates and
stage law used here are kept definitionally unchanged by the pilot
constructor. The hypotheses are precisely the counts on the semantic
letters, the multiplicity estimate, the grid property and the array tail.
We prove the grid and class consistency properties from the retained
indices and the common draw.
-/

set_option autoImplicit false
open GeoLabel ForcedWord
open scoped Classical
noncomputable section

namespace RealizedLabels

section

variable {σ γ : Type} [Fintype σ] {N C : ℕ} {c : Config}
  (S : Schedule) (M : Table σ γ) (hC : 9 ≤ C) (X : Draw S M N C)

theorem selected_grid (r : Retained c S M) :
    ForcedWord.Through.Grid c N C S.geo (slow S M) (selected S M hC X) := by
  refine ⟨hC, r.geo, r.dy, ?_, ?_⟩
  · intro j hj n hn
    let v := upper S M ((2^j:ℕ):ℝ) (site N (slow S M) n)
    refine ⟨((X (2^j,v)).val:ℤ), ?_⟩
    rw [theta_at S M hC X j hn,
      (SentinelGrid.frequency_grid ((by decide : 2 ≤ 9).trans hC) X (2^j) v).2.2,
      div_mul_cancel₀ _ (by positivity), Int.cast_natCast]
  · intro j hj x hx y hy h
    have ha : Agree c ((2^j:ℕ):ℝ) x y := by
      intro l hl hu
      exact h l hl (by exact_mod_cast hu)
    have hu := (upper_eq S M _ hx hy).mpr (r.high_of_agree ha)
    rw [theta_at S M hC X j hx, theta_at S M hC X j hy, hu]

variable {S M} {F : Aux (Slow S M)}

theorem classes (r : Retained c S M)
    (g : ForcedWord.Through.Grid c N C S.geo (slow S M) F) :
    ForcedWord.Classes c N (site N (enlarged S M F)) (cl S M F) := by
  intro m x y _ hx hy h
  have he : Agree c (threshold m) x y := h
  apply (cl_eq S M F m hx hy).mpr
  apply (enlargedHigh_eq S M F m x y).mpr
  refine ⟨r.high_of_agree he, ?_, ?_⟩
  · intro j hj hu
    exact he.norm ((by decide : 1 ≤ 6).trans (S.large j hj).lower) (r.geo j hj) hu
  · intro j hj hu
    exact g.high_label j hj x hx y hy (he.high hu)

#print axioms selected_grid
#print axioms classes

end

variable {σ γ Ω : Type} [Fintype σ] {N n C : ℕ} {β p : ℝ}
  {c : Config} {S : Schedule} {M : Table σ γ} {F : Aux (Slow S M)}

def incidenceRate (C : ℕ) : ℝ := 2 * (C:ℝ) + 40

theorem fixed_counts
    (hw : Through.Whole c N (enlarged S M F) (incidenceRate C))
    (hh : Through.Heavy c N (slow S M) (enlarged S M F) p) :
    FixedCounts c N (site N (slow S M)) (site N (enlarged S M F)) (incidenceRate C) p := by
  have he : ∀ i < N, ∀ j < N, enlarged S M F i = enlarged S M F j ↔
      site N (enlarged S M F) i = site N (enlarged S M F) j :=
    fun _ hi _ hj => (site_eq _ hi hj).symm
  have hs : ∀ i < N, ∀ j < N, slow S M i = slow S M j ↔
      site N (slow S M) i = site N (slow S M) j :=
    fun _ hi _ hj => (site_eq _ hi hj).symm
  have hc : 1 ≤ incidenceRate C := by
    unfold incidenceRate
    linarith [Nat.cast_nonneg (α := ℝ) C]
  exact Through.fixed_counts hc (hw.transport he) (hh.transport hs he)

def input
    (r : Retained c S M)
    (g : Through.Grid c N C S.geo (slow S M) F)
    (hr : LengthRoom c (ForcedWord.Mixture.rate (Alphabet n)))
    (hv : Multiplicity c N (site N (enlarged S M F)))
    (hw : Through.Whole c N (enlarged S M F) (incidenceRate C))
    (hh : Through.Heavy c N (slow S M) (enlarged S M F) (ForcedWord.Mixture.rate (Alphabet n)))
    (μ : WindowMoment.Law Ω) (s : Ω → Sign)
    (ha : ArrayTail c N (site N (slow S M)) μ s β) :
    Input c n (incidenceRate C) β N where
  V := Sites N (enlarged S M F)
  L := Sites N (slow S M)
  D := Set (Sites N (enlarged S M F))
  Ω := Ω
  slow := site N (slow S M)
  label := site N (enlarged S M F)
  cl := cl S M F
  stages := μ
  signs := s
  mult := hv
  counts := (fixed_counts hw hh).counts hr
  classes := classes r g
  tail := ha

#print axioms fixed_counts
#print axioms input

end RealizedLabels

end

/-!
# Joining an ordinary-window signing to a finite input

The signing specifies its law before any choice of the independent
sentinels. Its window estimate is uniform over all calibrated sentinels
satisfying the deterministic tests. In particular it applies to the
finite words supplied by the forcing construction.
-/

set_option autoImplicit false
open GeoLabel ForcedWord Finset
open PilotTransfer (Params windowSpan)
open WindowMoment (Law)
open scoped Classical
noncomputable section

namespace RealizedLabels

variable {σ γ : Type} [Fintype σ] {N n C : ℕ} {H q : ℝ} {c : Config}
  {S : Schedule} {M : Table σ γ} {F : Aux (Slow S M)}

structure Signing (c : Config) (N : ℕ) (p q H : ℝ)
    (S : Schedule) (M : Table σ γ) (F : Aux (Slow S M)) where
  Ω : Type
  law : Law Ω
  signs : Ω → Sign
  tail : ArrayTail c N (site N (slow S M)) law signs 1
  windows : ∀ θ : Params, θ.p = q → H ≤ θ.c1 →
    ∀ {Y : Type} (ν : Law Y) (ξ : Y → Sites N (enlarged S M F) → Option Bool),
      Calibrated c p (cl S M F) ν ξ →
      Supports c N (site N (slow S M)) p ν (fun y i => ξ y (site N (enlarged S M F) i)) →
      ∀ (b : Bool) (m d k : ℕ), c.start ≤ m → AtScale m d →
        3 ≤ k → k < 2*c.t m → ∀ x ∈ range N, x + windowSpan d k ≤ N →
          (∀ i < d, c.ordinary m (x+i) d k) →
          Nonempty (LocalWindow θ (restrictedPilot law ν signs (site N (enlarged S M F)) ξ θ.p)
            b m x d k (exception 1 m))

theorem Signing.to_input
    (Z : Signing c N (Mixture.rate (Alphabet n)) q H S M F)
    (r : Retained c S M) (g : Through.Grid c N C S.geo (slow S M) F)
    (hr : LengthRoom c (Mixture.rate (Alphabet n)))
    (hv : Multiplicity c N (site N (enlarged S M F)))
    (hw : Through.Whole c N (enlarged S M F) (incidenceRate C))
    (hh : Through.Heavy c N (slow S M) (enlarged S M F) (Mixture.rate (Alphabet n))) :
    ∃ E : Input c n (incidenceRate C) 1 N,
      ∀ θ : Params, θ.p = q → H ≤ θ.c1 → E.Windows θ := by
  refine ⟨input (n:=n) r g hr hv hw hh Z.law Z.signs Z.tail, ?_⟩
  intro θ hq hH ν hν
  exact Z.windows θ hq hH ν (symbols (unit n)) hν.2 hν.1

#print axioms Signing.to_input

end RealizedLabels
