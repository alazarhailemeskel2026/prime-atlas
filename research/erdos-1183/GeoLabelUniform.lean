import MatrixLabelCarries

/-!
# Two observations in the uniform geometric mesh

The statement uses the signed offsets of the rounding lemma. A known
difference of cells at two distinct positions, together with any one
anchor, suffices. This covers both two prescriptions and a repeated
pair outside a retained segment. We use the same integer rounding
errors and wrap quotients as the matrix labels. Once their two words
are fixed, two equations determine the integral slope and the anchor
fixes the intercept. All three costs are polynomial in the length and
independent of the number of cells.
-/

set_option autoImplicit false

namespace GeoLabel

open MatrixLabel

noncomputable section

/-- Costs for a length-k word with positions in the usual range. -/
def carryPrice (k : ℕ) := floorPrice k (k+1) 2

def uniformPrice (k : ℕ) :=
  carryPrice k * (floorPrice k (k+2) 3 * floorPrice k (2*k+3) 2)

def atPos {k : ℕ} (i : Fin k) : ℤ := i.val

theorem atPos_le {k : ℕ} (i : Fin k) : |atPos i| ≤ (k : ℤ) := by
  unfold atPos
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast i.isLt.le

variable {α : Type*} {P : α → Prop} {k R : ℕ} {u : ℝ}

theorem carries (G : α → Grid) :
    Cost P (fun a (i : Fin k) => (G a).carry (atPos i)) (carryPrice k) := by
  simpa only [carryPrice, Fintype.card_fin] using
    Grid.carry_cost (P := P) G (atPos_le (k := k))

theorem parities (G : α → Grid) :
    Cost P (fun a (i : Fin k) => (G a).parity (atPos i)) (carryPrice k * 4) := by
  refine (carries G).branch ?_
  intro p
  exact Grid.parity_cost G p (fun _ h => congrFun h.2)

private theorem same_cells (A B : Grid) {i j r : Fin k} (hij : i ≠ j)
    (he : ∀ s : Fin k, A.error u (atPos s) = B.error u (atPos s))
    (hw : ∀ s : Fin k, A.wrap R u (atPos s) = B.wrap R u (atPos s))
    (hd : A.cell R u (atPos i) - A.cell R u (atPos j) =
          B.cell R u (atPos i) - B.cell R u (atPos j))
    (hr : A.cell R u (atPos r) = B.cell R u (atPos r)) :
    ∀ s : Fin k, A.cell R u (atPos s) = B.cell R u (atPos s) := by
  have h (s : Fin k) :
      A.cell R u (atPos s) - B.cell R u (atPos s) =
      (A.cell R u 0 - B.cell R u 0) + atPos s * (A.slope R u - B.slope R u) := by
    rw [A.cell_exact R u (atPos s), B.cell_exact R u (atPos s), he, hw]
    ring
  have hne : atPos i - atPos j ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    exact hij (Fin.ext (Int.ofNat_inj.mp e))
  have hs : A.slope R u - B.slope R u = 0 := by
    have hm : (atPos i - atPos j) * (A.slope R u - B.slope R u) = 0 := by
      linear_combination -(h i) + h j + hd
    exact (mul_eq_zero.mp hm).resolve_left hne
  intro s
  have ht := h s
  have hr' := h r
  rw [hs, mul_zero, add_zero] at ht hr'
  linarith only [ht, hr', hr]

/-- No assumption that the anchor is between the constrained positions. -/
theorem uniform_word (G : α → Grid) (hR : 0 < R) (hu : |u| ≤ 1)
    (i j r : Fin k) (hij : i ≠ j)
    (hd : ∀ a, P a → ∀ b, P b →
      (G a).cell R u (atPos i) - (G a).cell R u (atPos j) =
      (G b).cell R u (atPos i) - (G b).cell R u (atPos j))
    (hr : ∀ a, P a → ∀ b, P b →
      (G a).cell R u (atPos r) = (G b).cell R u (atPos r)) :
    Cost P (fun a (s : Fin k) => (G a).cell R u (atPos s)) (uniformPrice k) := by
  refine (carries (k:=k) G).branch ?_
  intro p
  have he := Grid.error_cost (P := fun a => P a ∧
      (fun s : Fin k => (G a).carry (atPos s)) = p) G (fun _ => u) atPos_le
    (fun _ _ => hu) p (fun _ h => congrFun h.2)
  rw [Fintype.card_fin] at he
  refine he.branch ?_
  intro e
  have hw := Grid.wrap_cost (P := fun a => (P a ∧
      (fun s : Fin k => (G a).carry (atPos s)) = p) ∧
      (fun s : Fin k => (G a).error u (atPos s)) = e) G (fun _ => u) hR atPos_le
    (fun _ _ => hu) e (fun _ h => congrFun h.2)
  rw [Fintype.card_fin] at hw
  apply hw.determines
  intro a ha b hb h
  exact funext (same_cells (G a) (G b) hij (congrFun (ha.2.trans hb.2.symm))
    (congrFun h) (hd a ha.1.1 b hb.1.1) (hr a ha.1.1 b hb.1.1))

/-- Pair prescriptions can be equal or different. -/
theorem uniform_pair (G : α → Grid) (hR : 0 < R) (hu : |u| ≤ 1)
    (i j : Fin k) (hij : i ≠ j)
    (hi : ∀ a, P a → ∀ b, P b →
      (G a).cell R u (atPos i) = (G b).cell R u (atPos i))
    (hj : ∀ a, P a → ∀ b, P b →
      (G a).cell R u (atPos j) = (G b).cell R u (atPos j)) :
    Cost P (fun a (s : Fin k) => (G a).cell R u (atPos s)) (uniformPrice k) := by
  apply uniform_word G hR hu i j i hij _ hi
  intro a ha b hb
  rw [hi a ha b hb, hj a ha b hb]

theorem uniform_repeat (G : α → Grid) (hR : 0 < R) (hu : |u| ≤ 1)
    (i j r : Fin k) (hij : i ≠ j)
    (hd : ∀ a, P a → (G a).cell R u (atPos i) = (G a).cell R u (atPos j))
    (hr : ∀ a, P a → ∀ b, P b →
      (G a).cell R u (atPos r) = (G b).cell R u (atPos r)) :
    Cost P (fun a (s : Fin k) => (G a).cell R u (atPos s)) (uniformPrice k) := by
  apply uniform_word G hR hu i j r hij _ hr
  intro a ha b hb
  rw [hd a ha, hd b hb, sub_self, sub_self]

#print axioms uniform_word
#print axioms uniform_pair
#print axioms uniform_repeat

end
end GeoLabel
