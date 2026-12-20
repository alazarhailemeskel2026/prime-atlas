import S17Defs
set_option autoImplicit false

/-!
# Cyclic cancellation for three distances

Truncating every distance at ten preserves the triangle inequalities.
Cyclically reindexing the ordered triples therefore cancels any correction
whose sum over the three choices of first vertex vanishes. This argument
does not require the correction to be symmetric in its first two inputs.
-/
namespace Cube.S17

private theorem validLength : ∀ d : Fin 16, d.val % 2 = 0 → d.val ≠ 0 → valid (kind d.val) := by
  decide +kernel

theorem validEdge (C : Code) (he : EvenCode C) (hd : Distinct C)
    (i j : Ix) (h : j ≠ i) : valid (edge C i j) := by
  have p : dist (C i) (C j) % 2 = 0 := by
    rw [dist_parity]
    have hi := he i
    have hj := he j
    omega
  have nz : dist (C i) (C j) ≠ 0 := fun z => h (hd i j ((dist_zero _ _).mp z)).symm
  exact validLength ⟨_, Nat.lt_succ_of_le (dist_le _ _)⟩ p nz

private theorem side {n : Nat} (x y z : W n) :
    dist x y ≤ dist x z + dist y z := by
  induction x with
  | nil => cases y; cases z; exact Nat.le_refl 0
  | cons a x ih =>
    cases y with
    | cons b y =>
      cases z with
      | cons c z =>
        have h := ih y z
        cases a <;> cases b <;> cases c <;> simp [dist] <;> omega

theorem eligibleEdge (C : Code) (i j k : Ix) :
    eligible (edge C i j) (edge C i k) (edge C j k) := by
  have a := side (C i) (C j) (C k)
  have b := side (C i) (C k) (C j)
  have c := side (C j) (C k) (C i)
  rw [dist_symm (C k) (C j)] at b
  rw [dist_symm (C j) (C i), dist_symm (C k) (C i)] at c
  unfold eligible edge kind
  exact ⟨by omega, by omega, by omega⟩

private def total (g : Ix → Ix → Ix → Int) : Int :=
  s17 (fun i => s17 (fun j => s17 (fun k => g i j k)))

private theorem rot (g : Ix → Ix → Ix → Int) :
    total (fun i j k => g j k i) = total g := by
  unfold total
  rw [s17_comm]
  apply s17_congr
  intro i
  rw [s17_comm]

private theorem cyclic (g : Ix → Ix → Ix → Int)
    (h : ∀ i j k, g i j k + g j k i + g k i j = 0) : total g = 0 := by
  have rot2 : total (fun i j k => g k i j) = total g :=
    (rot (fun i j k => g j k i)).trans (rot g)
  have e : total g + total (fun i j k => g j k i) + total (fun i j k => g k i j) = 0 := by
    calc
      _ = total (fun i j k => g i j k + g j k i + g k i j) := by
        simp only [total, s17_add]
      _ = 0 := by simp only [total, h, s17_const, Int.mul_zero]
  rw [rot g, rot2] at e
  omega

private theorem rotatePair (i j k : Ix) : onPair j k i = onPair i j k := by
  have h : (k ≠ j ∧ i ≠ j ∧ i ≠ k) ↔ (j ≠ i ∧ k ≠ i ∧ k ≠ j) :=
    ⟨fun ⟨a,b,c⟩ => ⟨b.symm,c.symm,a⟩, fun ⟨a,b,c⟩ => ⟨c,a.symm,b.symm⟩⟩
  simp only [onPair, ind, h]

theorem cancel (C : Code) (he : EvenCode C) (hd : Distinct C)
    (f : Nat → Nat → Nat → Int)
    (hf : ∀ a b c, valid a → valid b → valid c → eligible a b c →
      f a b c + f c a b + f b c a = 0) :
    s17 (fun i => s17 (fun j => s17 (fun k =>
      onPair i j k * f (edge C i j) (edge C i k) (edge C j k)))) = 0 := by
  apply cyclic
  intro i j k
  have rev (u v : Ix) : edge C u v = edge C v u := by
    unfold edge
    rw [dist_symm]
  rw [rotatePair j k i, rotatePair i j k, rev j i, rev k i, rev k j,
    ← Int.mul_add, ← Int.mul_add]
  by_cases h : j ≠ i ∧ k ≠ i ∧ k ≠ j
  · obtain ⟨a,b,c⟩ := h
    rw [hf _ _ _ (validEdge C he hd i j a) (validEdge C he hd i k b)
      (validEdge C he hd j k c) (eligibleEdge C i j k), Int.mul_zero]
  · simp [onPair, ind, h]

end Cube.S17
#print axioms Cube.S17.validEdge
#print axioms Cube.S17.eligibleEdge
#print axioms Cube.S17.cancel
