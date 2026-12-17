import S128PriceDefs
import S128Six
import S17Cancel
set_option autoImplicit false

/-!
# Charging both endpoints of a sixth-shell overlap

Keep the center i fixed. The lower bound F is symmetric in its two
neighbor arguments. After exchanging j and k, the two weighted terms
coincide. Each single endpoint then uses its own sixth-shell bound.
-/
namespace Cube.S17.Adv

private theorem symCheck : ∀ a b c : Fin 11, F a.val b.val c.val = F b.val a.val c.val := by
  decide +kernel

private theorem symEdge (C : Code) (i j k : Ix) :
    F (edge C i j) (edge C i k) (edge C j k) =
      F (edge C i k) (edge C i j) (edge C k j) := by
  have lim (x y : Ix) : edge C x y < 11 := by unfold edge kind; omega
  rw [show edge C k j = edge C j k by unfold edge; rw [dist_symm]]
  exact symCheck ⟨_, lim i j⟩ ⟨_, lim i k⟩ ⟨_, lim j k⟩

private theorem symPair (i j k : Ix) : onPair i j k = onPair i k j := by
  have h : (j≠i ∧ k≠i ∧ k≠j) ↔ (k≠i ∧ j≠i ∧ j≠k) :=
    ⟨fun ⟨a,b,c⟩ => ⟨b,a,c.symm⟩, fun ⟨a,b,c⟩ => ⟨b,a,c.symm⟩⟩
  simp only [onPair, ind, h]

theorem rowF (C : Code) (he : EvenCode C) (hd : Distinct C) (hh : holes C ≤ 127)
    (i : Ix) (U : Nat → Int) (hu : ∀ a, valid a → 0 ≤ U a) :
    s17 (fun j => s17 (fun k => onPair i j k *
      ((U (edge C i j) + U (edge C i k)) * F (edge C i j) (edge C i k) (edge C j k)))) ≤
      2 * s17 (fun j => ind (j≠i) * (U (edge C i j) * row6 C i)) := by
  let f (j k : Ix) := onPair i j k *
    (U (edge C i j) * F (edge C i j) (edge C i k) (edge C j k))
  have cut (j : Ix) : s17 (f j) ≤ ind (j≠i) * (U (edge C i j) * row6 C i) := by
    by_cases h : j = i
    · subst j
      simp [f, onPair, ind, s17_const]
    · rw [show ind (j≠i) = 1 from if_pos h, Int.one_mul]
      have aux := Int.mul_le_mul_of_nonneg_left (shell6 C he hd hh i j h)
        (hu _ (validEdge C he hd i j h))
      rw [← mul_s17] at aux
      apply Int.le_trans _ aux
      apply Int.le_of_eq
      exact s17_congr (fun _ => Int.mul_left_comm _ _ _)
  have sym (j k : Ix) : f j k + f k j = onPair i j k *
      ((U (edge C i j) + U (edge C i k)) * F (edge C i j) (edge C i k) (edge C j k)) := by
    unfold f
    rw [symPair i k j, symEdge C i k j, Int.add_mul, Int.mul_add]
  apply Int.le_trans _ (Int.mul_le_mul_of_nonneg_left (s17_le cut) (show (0:Int) ≤ 2 by decide))
  apply Int.le_of_eq
  rw [Int.two_mul]
  conv =>
    rhs; rhs; rw [s17_comm]
  simp only [← s17_add]
  exact s17_congr (fun j => s17_congr (fun k => (sym j k).symm))

#print axioms rowF
end Cube.S17.Adv
