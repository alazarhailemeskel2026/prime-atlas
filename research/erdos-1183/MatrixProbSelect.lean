import MatrixProbReady
import MatrixFreqFailure

/-!
# A shared finite draw for ranks and Fourier tests

Every window in a finite set gets the same normalized frequencies.
The conditions on the Fourier catalog and those on the rank estimate
are checked separately. No independence between their failures is
assumed. The resulting statement has no free probability bounds.
-/

set_option autoImplicit false
open Finset MatrixLabel
open scoped Classical
noncomputable section
universe u v w
namespace MatrixProb

variable {σ : Type v} [Fintype σ] {s L N : ℕ} {c ρ C : ℝ}

/-- A common denominator valid for all m < L. -/
def denominator (L : ℕ) := 2^L*L^2

theorem denominator_le {m : ℕ} (hm : m ≤ L) : 2^m*m^2 ≤ denominator L :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hm) (Nat.pow_le_pow_left hm 2)

/-- Joint rank and Fourier choice on arbitrarily many finite windows. -/
theorem select (G : Schedule s c) (T : MatrixFreq.Catalog.{u,v,w} (σ ⊕ σ × σ))
    (J : Finset ℕ) (scales : ℕ → Finset ℕ) (cap : ℕ → ℕ) (hL : 0 < L)
    (hσ : Fintype.card σ = s) (hn : denominator L ≤ N)
    (hm : ∀ m ∈ J, MatrixFreq.minWindow ≤ m ∧ m < L)
    (h : ∀ m ∈ J, Ready G ρ C m)
    (hv : ∀ m ∈ J, T.Valid (scales m) m (cap m)) :
    ∃ ω : Fin L → Draw σ (Fin N), ∀ m ∈ J,
      ω ∉ exceptional (scheduled G) Fin.val (band hL ρ m) m ∧
      T.Good (scales m) m (cap m) (index hL) ω := by
  have hp : 0 < denominator L := by unfold denominator; positivity
  have hab (m : ℕ) (hj : m ∈ J) : max MatrixFreq.minWindow 3 ≤ m :=
    max_le (hm m hj).1 ((by decide : 3 ≤ 128).trans (h m hj).large)
  have hi (m : ℕ) (hj : m ∈ J) : Set.InjOn (index hL) ↑(scales m) := by
    intro i hi j hj' he
    have hi' := ((hv m hj).below i hi).trans_lt (hm m hj).2
    have hj'' := ((hv m hj).below j hj').trans_lt (hm m hj).2
    exact (index_val hL hi').symm.trans ((congrArg Fin.val he).trans (index_val hL hj''))
  have hs (m : ℕ) (hj : m ∈ J) : 2^m*m^2 ≤ N :=
    (denominator_le (hm m hj).2.le).trans hn
  have hN (m : ℕ) (hj : m ∈ J) : 2^m ≤ N := by
    have h3 := (max_le_iff.mp (hab m hj)).2
    have hm' : 0 < m := by omega
    exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < m^2)).trans (hs m hj)
  exact T.simultaneous (ι := Fin L) (N := N) J scales cap (index hL)
    (fun m => exceptional (σ := σ) (N := N) (scheduled G) Fin.val (band hL ρ m) m)
    (hp.trans_le hn) hab hv hi hN
    (fun m hj => card_transport (ready_bound (h m hj) hσ hL (hm m hj).2 (hs m hj)))

#print axioms select
end MatrixProb
