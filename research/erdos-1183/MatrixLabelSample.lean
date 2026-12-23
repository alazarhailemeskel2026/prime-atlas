import MatrixLabelRows

/-!
# Matrix letters on a normalized progression

This file defines the literal matrix construction at one scale, with signed
offsets from an arbitrary anchor. Matrix multiplication is a finite sum of
integer row products. A deterministic class function records any mark and
omission selected from the initial vector and slope. The auxiliary layout
stores the small errors, quotient and parity words. The full layout has
polynomially many choices as the start, step and frequencies vary.
-/

set_option autoImplicit false

namespace MatrixLabel
noncomputable section

variable {σ ι γ : Type*} {T : ℕ}

/-- The scalar, matrix and parity components of a letter. -/
abbrev Letter (σ : Type*) := (σ → ℤ) × (σ → ℤ) × ℤ

/-- Normalized frequencies ξ Q H and ζ P H. -/
structure Sample (σ : Type*) where
  grid : Grid
  xi : σ → ℝ
  zeta : σ → σ → ℝ

/-- The complete rounding data, indexed first by coordinate. -/
structure Layout (ι σ : Type*) where
  parity : ι → ℤ
  e : σ → ι → ℤ
  E : σ → σ → ι → ℤ
  W : σ → σ → ι → ℤ

/-- Explicit polynomial price of a layout. -/
def layoutPrice (s k T : ℕ) : ℕ :=
  floorPrice k (T+1) 2 *
    ((floorPrice k (T+2) 3 ^ s)^s *
      ((4 * floorPrice k (T+2) 3 ^ s) * (floorPrice k (2*T+3) 2 ^ s)^s))

namespace Sample
variable (M : Sample σ) (S : Scale)

structure Valid : Prop where
  xi_bound : ∀ l, |M.xi l| ≤ 1
  zeta_bound : ∀ a l, |M.zeta a l| ≤ 1

def x (j : ℤ) : σ → ℤ := fun l => M.grid.cell S.Q (M.xi l) j

def h : σ → ℤ := fun l => M.grid.slope S.Q (M.xi l)

def Y (j : ℤ) (a : σ) : σ → ℤ := fun l => M.grid.cell S.P (M.zeta a l) j

def row (a : σ) : Row σ :=
  ⟨M.Y S 0 a,fun l => M.grid.slope S.P (M.zeta a l)⟩

def layout (J : ι → ℤ) : Layout ι σ where
  parity i := M.grid.parity (J i)
  e l i := M.grid.error (M.xi l) (J i)
  E a l i := M.grid.error (M.zeta a l) (J i)
  W a l i := M.grid.wrap S.P (M.zeta a l) (J i)

theorem row_valid (a : σ) : (M.row S a).Valid S :=
  ⟨fun _ => M.grid.cell_range _ _ _ S.ppos,fun _ => M.grid.slope_range _ _ S.ppos⟩

theorem h_range (l : σ) : 0 ≤ M.h S l ∧ M.h S l < S.Q :=
  M.grid.slope_range _ _ S.qpos

theorem x_range (j : ℤ) (l : σ) : 0 ≤ M.x S j l ∧ M.x S j l < S.Q :=
  M.grid.cell_range _ _ _ S.qpos

theorem x_eq (j : ℤ) (l : σ) :
    M.x S j l = (M.x S 0 l + j * M.h S l + M.grid.error (M.xi l) j) % (S.Q : ℤ) :=
  M.grid.cell_eq _ _ _

variable [Fintype σ]

def z (j : ℤ) (a : σ) : ℤ := bin S.F S.Q (dot (M.Y S j a) (M.x S j))

def letter (j : ℤ) : Letter σ := (M.x S j,M.z S j,M.grid.parity j)

/-- A word plus its canonical class data. -/
def record (J : ι → ℤ) (first : ι) (mark : (σ → ℤ) → (σ → ℤ) → γ) :
    (ι → Letter σ) × γ :=
  (fun i => M.letter S (J i),mark (M.x S (J first)) (M.h S))

theorem z_literal (j : ℤ) (a : σ) :
    M.z S j a = ⌊(S.F : ℝ) * Int.fract ((dot (M.Y S j a) (M.x S j) : ℝ) / S.Q)⌋ :=
  bin_literal S.fpos _ _

variable [Fintype ι] {U : Sample σ → Prop}

theorem layout_cost (J : ι → ℤ) (hJ : ∀ i, |J i| ≤ (T : ℤ))
    (hv : ∀ M, U M → M.Valid) :
    Cost U (fun M => M.layout S J) (layoutPrice (Fintype.card σ) (Fintype.card ι) T) := by
  have hc := Grid.carry_cost (P := U) Sample.grid hJ
  apply hc.branch
  intro p
  let A (N : Sample σ) := U N ∧ (fun i => N.grid.carry (J i)) = p
  have hp (N : Sample σ) (hn : A N) (i : ι) : N.grid.carry (J i) = p i := congrFun hn.2 i
  have hpar := Grid.parity_cost (P := A) Sample.grid p hp
  have he : Cost A (fun N => (N.layout S J).e)
      (floorPrice (Fintype.card ι) (T+2) 3 ^ Fintype.card σ) :=
    Cost.power fun l => Grid.error_cost Sample.grid (fun N => N.xi l) hJ
      (fun N hn => (hv N hn.1).xi_bound l) p hp
  have hE : Cost A (fun N => (N.layout S J).E)
      ((floorPrice (Fintype.card ι) (T+2) 3 ^ Fintype.card σ) ^ Fintype.card σ) :=
    Cost.power fun a => Cost.power fun l => Grid.error_cost Sample.grid
      (fun N => N.zeta a l) hJ (fun N hn => (hv N hn.1).zeta_bound a l) p hp
  apply hE.branch
  intro E
  let B (N : Sample σ) := A N ∧ (N.layout S J).E = E
  have hW : Cost B (fun N => (N.layout S J).W)
      ((floorPrice (Fintype.card ι) (2*T+3) 2 ^ Fintype.card σ) ^ Fintype.card σ) :=
    Cost.power fun a => Cost.power fun l => Grid.wrap_cost Sample.grid
      (fun N => N.zeta a l) S.ppos hJ (fun N hn => (hv N hn.1.1).zeta_bound a l)
      (E a l) (fun _ hn i => congrFun (congrFun (congrFun hn.2 a) l) i)
  apply (((hpar.pair he).restrict (Q := B) (fun _ hb => hb.1)).pair hW).determines
  intro X hX Y hY hxy
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hxy
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₁
  have h₅ := hX.2.trans hY.2.symm
  change (X.layout S J).parity = (Y.layout S J).parity at h₃
  generalize X.layout S J = x' at h₂ h₃ h₄ h₅ ⊢
  generalize Y.layout S J = y' at h₂ h₃ h₄ h₅ ⊢
  cases x'
  cases y'
  rw [Layout.mk.injEq]
  exact ⟨h₃,h₄,h₅,h₂⟩

end Sample

namespace Layout
variable [Fintype σ] (L : Layout ι σ) (S : Scale) (J : ι → ℤ) (x h : σ → ℤ)

def vector (i : ι) : σ → ℤ := fun l => (x l + J i * h l + L.e l i) % (S.Q : ℤ)

def track (a : σ) : Track ι σ where
  J := J
  D i := dot (fun l => L.E a l i - S.P * L.W a l i) (L.vector S J x h i)
  e i l := L.e l i
  x := x
  h := h

end Layout

namespace Sample
variable (M : Sample σ) (S : Scale) (J : ι → ℤ)
  {L : Layout ι σ} {X H : σ → ℤ}

theorem vector_eq (hl : M.layout S J = L) (hx : M.x S 0 = X) (hh : M.h S = H) (i : ι) :
    M.x S (J i) = L.vector S J X H i := by
  subst L X H
  exact funext fun l => M.x_eq S _ _

theorem layout_error (hJ : ∀ i, |J i| ≤ (T : ℤ)) (hv : M.Valid)
    (hl : M.layout S J = L) (i : ι) (l : σ) : |L.e l i| ≤ ((T+2 : ℕ) : ℤ) := by
  subst L
  exact M.grid.error_bound _ _ (hv.xi_bound l) (hJ i)

variable [Fintype σ]

/-- The exact phase of each matrix row is represented by the fixed track
and the initial row and step, with the hidden matrix still free to vary. -/
theorem track_eq (hl : M.layout S J = L) (hx : M.x S 0 = X) (hh : M.h S = H)
    (a : σ) (i : ι) :
    (L.track S J X H a).word S (M.row S a) i = M.z S (J i) a := by
  have hvec := M.vector_eq S J hl hx hh i
  subst L X H
  unfold Track.word z
  apply bin_congr _ S.qpos
  simp only [Layout.track,phase,← hvec]
  unfold dot
  rw [← Finset.sum_add_distrib]
  apply sum_mod
  intro l
  have hx' : M.x S 0 l + J i * M.h S l + (M.layout S J).e l i ≡ M.x S (J i) l
      [ZMOD (S.Q : ℤ)] := by
    rw [M.x_eq S (J i) l]
    exact (Int.mod_modEq _ _).symm
  have hy : M.Y S (J i) a l =
      advance (M.row S a).y (M.row S a).v (J i) l + (M.layout S J).E a l i -
      S.P * (M.layout S J).W a l i :=
    M.grid.cell_exact _ _ _
  rw [hy]
  apply Int.ModEq.trans (Int.ModEq.add_left _ (hx'.mul_left _))
  unfold Int.ModEq
  congr 1
  ring

end Sample

#print axioms Sample.layout_cost
#print axioms Sample.track_eq
#print axioms Sample.z_literal

end
end MatrixLabel
