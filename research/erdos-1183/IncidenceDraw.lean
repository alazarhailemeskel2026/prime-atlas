import IncidenceCodes
import IncidenceEdge
import MatrixLabelWindow
import ForcedWordTable

/-!
# Translating the fourth-power draw into window data

The uniform weight on a subset of the d starts is always 1/d. The
actual matrix code through the rounded cutoff fixes the markedness
required by PairControl. Its exponent is exactly the exponent paid
by the monitor, including the information from unmarked scales.
-/

set_option autoImplicit false
open Finset Real
open scoped Classical
noncomputable section

namespace Incidence
open MarkerReal ForcedWord.Band
variable {σ γ V Q : Type} [Fintype σ] {m d k x₀ L s N : ℕ} {c : ℝ}
    {W : WindowMoment.Schedule V Q d k} {p : ForcedWord.Config}

theorem start_injective (x₀ : ℕ) : Function.Injective (start (d := d) x₀) := by
  intro x y he
  exact Fin.ext (Nat.add_left_cancel he)

theorem start_atom (x₀ : ℕ) (E : Finset (Fin d)) (i : ℕ) :
    (∑ x ∈ E with start x₀ x = i, (d:ℝ)⁻¹) ≤ 1/(d:ℝ) := by
  have h : (E.filter fun x => start x₀ x = i).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a ha b hb
    exact start_injective x₀ ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

def window (hd : ForcedWord.AtScale m d) (x₀ : ℕ) (E : Finset (Fin d)) :
    MatrixLabel.Window (Fin d) m where
  E := E
  start := start x₀
  weight _ := (d:ℝ)⁻¹
  left := x₀
  d := d
  step := hd
  nonneg _ _ := by positivity
  inside x _ := ⟨Nat.le_add_right _ _, Nat.add_lt_add_left x.isLt _⟩
  atom := start_atom x₀ E

variable (hL : 0 < L) (G : MatrixLabel.Schedule s c)
    (w : Fin L → MatrixProb.Draw σ (Fin N))
    (mark : ℕ → ℕ → (σ → ℤ) → (σ → ℤ) → γ)

omit [Fintype σ] in
theorem roots (U : ℕ) :
    G.prefixRoots U = (table hL G w mark).early U := by
  ext j
  exact G.prefixRoots_iff.trans (table hL G w mark).early_iff.symm

/-- The same principal exponent in the matrix pair estimate and the
weighted prefix cap. -/
theorem cost_agrees (hs : Fintype.card σ = s) (p : ForcedWord.Config) (m : ℕ) (f : Code) :
    G.bits (p.U m) (fun j => f j ≠ none) = B (table hL G w mark) p m f := by
  rw [MatrixLabel.Schedule.bits, B_eq, roots hL G w mark]
  refine sum_congr rfl ?_
  intro j _
  rw [hs]
  unfold MatrixLabel.Schedule.bitsAt
  by_cases hj : f j = none
  · rw [if_neg (not_not.mpr hj), if_pos hj]
    simp only [MatrixLabel.Schedule.qBits,MatrixLabel.Schedule.fBits,MatrixLabel.price,
      Charge.Q,Charge.F,table,mul_assoc]
  · rw [if_pos hj,if_neg hj]
    rfl

theorem mark_ne {a : MatrixLabel.Class k} : forgetFin a ≠ none ↔ a ≠ none := by
  cases a <;> simp [forgetFin]

variable {hL G w mark} (u : Uses W (table hL G w mark) p m x₀)

theorem marks_match (hm : m < L) {j : ℕ} (hj : j ∈ G.prefixRoots m)
    {f : Code} {x : Fin d} (hx : x ∈ u.classes.cell f) :
    let M := MatrixLabel.atRoot hL w (start x₀ x) d j
    (G.scale j).mark (p.h m) k (M.x (G.scale j) 0) (M.h (G.scale j)) ≠ none ↔
      f j ≠ none := by
  have h₁ := G.prefixRoots_iff.mp hj
  have h₂ : j ∈ (table hL G w mark).early (p.U m) :=
    (table hL G w mark).early_iff.mpr
      ⟨h₁.1,h₁.2.trans (by unfold ForcedWord.Config.U ForcedWord.edge; omega)⟩
  dsimp only [MatrixLabel.atRoot]
  rw [u.cell_agrees hx h₂,mark_ne,table_sample hL G w mark (h₁.2.trans_lt hm)]
  rfl

theorem table_letters {i i' : Fin k} {x y : Fin d} {j : ℕ}
    (hjl : j^4 < L)
    (h :
      (table hL G w mark).value (start x₀ x) d i.val j =
        (table hL G w mark).value (start x₀ y) d i.val j ∧
      (table hL G w mark).value (start x₀ x) d i'.val j =
        (table hL G w mark).value (start x₀ y) d i'.val j) :
    let A := MatrixLabel.atRoot hL w (start x₀ x) d j
    let D := MatrixLabel.atRoot hL w (start x₀ y) d j
    A.letter (G.scale j) i.val = D.letter (G.scale j) i.val ∧
    A.letter (G.scale j) i'.val = D.letter (G.scale j) i'.val := by
  simpa only [MatrixLabel.atRoot,table_word hL G w mark hjl] using h

#print axioms start_atom
#print axioms cost_agrees
#print axioms marks_match
#print axioms table_letters
end Incidence
