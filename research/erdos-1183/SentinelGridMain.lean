import SentinelGridExtension
import SentinelGridDyadic

/-!
# Auxiliary grid choice for all ordinary regular windows

The input table is a finite set of slow records with a projected input
map at each scale. Its two counts bound letter completions and records
through a letter. The dyadic frequencies are chosen jointly before the
test window, origin, step, eligible starts or list of classes. An upper
label only has to determine the chosen projection and the actual bin.
All cardinality estimates use the full number d of possible starts.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelGrid
open Finset Real Filter
open scoped Classical

variable {W D V K : Type} {a L : ℝ} {M C m d k : ℕ}

namespace Table
variable (A : Table W D V)

/-- Eligibility requires the slow record and distinct projected labels only
at starts which are counted. -/
structure Eligible (m : ℕ) (R : Fin d → Prop) (row : Fin d → Fin k → D) : Prop where
  record : ∀ x, R x → ∃ w, A.scale w = m ∧ ∀ i, row x i ∈ A.letters w
  distinct : ∀ x, R x → Function.Injective (fun i => A.key m (row x i))

def inputs (L : ℝ) (m : ℕ) (row : Fin d → Fin k → D) (x : Fin d) (i : Fin k) :=
  (index L m,A.key m (row x i))

/-- Equality of the fine label implies equality of both observed coordinates. -/
def Reads (X : Sample C V) (L : ℝ) (m : ℕ) (origin : ℝ)
    (R : Fin d → Prop) (row : Fin d → Fin k → D) (upper : Fin d → Fin k → K) : Prop :=
  ∀ x, R x → ∀ y, R y → ∀ i, upper x i = upper y i →
    A.key m (row x i) = A.key m (row y i) ∧
    aux X (index L m) (A.key m (row x i)) (argument origin x i) =
    aux X (index L m) (A.key m (row y i)) (argument origin y i)

variable {A} {X : Sample C V} {origin : ℝ} {R : Fin d → Prop}
  {row : Fin d → Fin k → D} {upper : Fin d → Fin k → K}

theorem Reads.refines (hr : A.Reads X L m origin R row upper) :
    Refines X (index L m) (exponent (index L m)) origin R (A.inputs L m row) upper := by
  intro x hx y hy i he
  obtain ⟨hu,hb⟩ := hr x hx y hy i he
  rw [← hu] at hb
  exact ⟨Prod.ext rfl hu,hb⟩

variable [Fintype W]

theorem Eligible.covered_by (h : A.Eligible m R row) (p : Grid) :
    Covers (A.tests p) m (p.ell m) (p.h m) (p.t m) R
      (fun x i => A.key m (row x i)) := by
  intro x hx s hs
  obtain ⟨w,hw,hmem⟩ := h.record x hx
  let f := fun i => A.key m (row x i)
  have hinj : Function.Injective f := h.distinct x hx
  refine mem_biUnion.mpr ⟨w,mem_univ _,?_⟩
  change (⟨m,p.ell m,p.h m,s.image f⟩ : Test V) ∈
    ((A.keys w).powersetCard (p.t (A.scale w))).image
      (fun b => (⟨A.scale w,p.ell (A.scale w),p.h (A.scale w),b⟩ : Test V))
  rw [hw]
  refine mem_image.mpr ⟨s.image f,mem_powersetCard.mpr ⟨?_,?_⟩,rfl⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨row x i,hmem i,congrArg (fun n => A.key n (row x i)) hw⟩
  · rw [card_image_of_injective _ hinj,hs]

theorem Eligible.covered (h : A.Eligible m R row) (L : ℝ) :
    Covers ((A.indexed L).tests (dyadic L)) m (index L m) (exponent (index L m))
      (probes m (index L m)) R (A.inputs L m row) := by
  have he : (A.indexed L).Eligible m R row :=
    ⟨h.record,fun x hx _ _ eq => h.distinct x hx (congrArg Prod.snd eq)⟩
  exact he.covered_by (dyadic L)

theorem window (g : Regime a L m) (hL : 8 ≤ L)
    (hg : Certified ((A.indexed L).tests (dyadic L)) X)
    (hd : 2^(m-1) ≤ d) (hd' : d ≤ 2^m) (hk : a*m ≤ k) (hk' : 50000*k ≤ m)
    (he : A.Eligible m R row) (hr : A.Reads X L m origin R row upper) :
    FrequentBound R upper m (threshold m) := by
  have hl : 0 < L := by linarith
  have hm := g.large
  have hfix := hg.fixed (he.covered L) hr.refines g.pos hd hd' (g.low hL)
    (show 90*k+2 ≤ m/16 by omega)
  exact hfix.frequent (g.probes_le hl) (g.prescriptions hl hk (by omega))

end Table

/-- A single sample controlling every later choice of window and upper labels. -/
structure Uniform (A : Table W D V) (a L : ℝ) (M : ℕ) (X : Sample C V) : Prop where
  grid : ∀ i v, 0 ≤ frequency X i v ∧
    frequency X i v < 1 / ((2:ℝ)^i * 2^exponent i) ∧
    frequency X i v = (X (i,v)).val / ((2:ℝ)^(C*i))
  visible : ∀ m ≥ M, (m:ℝ)^(9/10:ℝ) < index L m ∧ (index L m:ℝ) ≤ m/L
  bound : ∀ {K : Type} {m d k : ℕ}, M ≤ m → 2^(m-1) ≤ d → d ≤ 2^m →
    a*m ≤ k → 50000*k ≤ m → ∀ {origin : ℝ} {R : Fin d → Prop}
    {row : Fin d → Fin k → D} {upper : Fin d → Fin k → K},
    A.Eligible m R row → A.Reads X L m origin R row upper →
      FrequentBound R upper m (threshold m)

theorem cap_of_parameter {α : ℝ} (hα : α ≤ 1/100000) (hk : (k:ℝ) ≤ 2*α*m) :
    50000*k ≤ m := by
  have he : 50000 * (k:ℝ) ≤ m := by
    linarith only [hk,mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg m)]
  exact_mod_cast he

theorem choose_grid [Fintype W] [DecidableEq D] (A : Table W D V)
    (hL : 8 ≤ L) (hC : 4*L ≤ C) (hg : ∀ m ≥ M, Regime a L m)
    (hm : ∀ w, M ≤ A.scale w) (hl : ∀ w, (A.letters w).card ≤ A.scale w)
    (hc : A.Counts M) : ∃ X : Sample C V, Uniform A a L M X := by
  have hL' : 0 < L := by linarith
  have hC' : 2 ≤ C := by exact_mod_cast (show (2:ℝ) ≤ C by linarith)
  have h₁ := A.ready hL hC (fun w => hg _ (hm w)) hl
  have h₂ := A.budget hL' (fun w => hg _ (hm w)) hm hc
  obtain ⟨X,hX,_⟩ := select ((A.indexed L).sparse (dyadic L) h₁ h₂)
    ((A.indexed L).valid (dyadic L) h₁)
  refine ⟨X,frequency_grid hC' X,fun n hn =>
    ⟨(hg n hn).high hL',(index_range hL' (hg n hn).above).1⟩,?_⟩
  intro K m d k hn hd hd' hk hk' origin R row upper he hr
  exact Table.window (hg _ hn) hL hX hd hd' hk hk' he hr

/-- The threshold depends on the fixed coefficients, independently of the
finite experiment, all incidences meeting the two count bounds, and C. -/
theorem auxiliary (ha : 0 < a) (hL : 8 ≤ L) :
    ∃ M : ℕ, ∀ {C : ℕ}, 4*L ≤ C → ∀ {W D V : Type} [Fintype W] [DecidableEq D]
      (A : Table W D V), (∀ w, M ≤ A.scale w) →
      (∀ w, (A.letters w).card ≤ A.scale w) → A.Counts M →
        ∃ X : Sample C V, Uniform A a L M X := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (regime_eventually ha L)
  refine ⟨M,?_⟩
  intro C hC W D V _ _ A
  exact choose_grid A hL hC hM

#print axioms Table.Reads.refines
#print axioms Table.Eligible.covered_by
#print axioms Table.Eligible.covered
#print axioms Table.window
#print axioms cap_of_parameter
#print axioms choose_grid
#print axioms auxiliary

end SentinelGrid
