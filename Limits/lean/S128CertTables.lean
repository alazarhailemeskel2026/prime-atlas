import S128CertData
set_option Elab.async false
set_option autoImplicit false
namespace Cube.S17.Adv

private def d (a : Fin 5) : Nat := 2 * (a.val + 1)
private def g (x : Nat) : Int := x - (8 : Int)
private def t (x : Fin 16) : Int := x.val + (2 : Int)

private theorem numD {a : Nat} (h : valid a) : ∃ k, a = d k := by
  rcases h with h|h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩

private theorem numG {z : Int} (lo : -8 ≤ z) (hi : z ≤ 19) : ∃ k, k < 28 ∧ z = g k := by
  refine ⟨(z+8).toNat,by omega, ?_⟩
  simp only [g]
  omega

private theorem numT {z : Int} (lo : 2 ≤ z) (hi : z ≤ 17) : ∃ k, z = t k := by
  refine ⟨⟨(z-2).toNat,by omega⟩, ?_⟩
  simp only [t]
  omega

private def rowFacts (r : Nat) : Prop :=
  (∀ a : Fin 5, ∀ x : Fin 16,
    coeffA (g r) (d a) * t x ≤ P (d a) *
    (2 * 15488000 + t x * (t x - 2) * coeffB (g r) (d a))) ∧
  (∀ a b c : Fin 5,
    eligible (d a) (d b) (d c) →
    coeffW (g r) (d a) (d b) + (q (d a) + q (d b)) * K (g r) (d c) + coeffJ (g r) * q (d c) ≤
    coeffL (d a) (d b) (d c) -
      (coeffB (g r) (d a) + coeffB (g r) (d b)) * T3 (d a) (d b) (d c) +
      (coeffU (g r) (d a) + coeffU (g r) (d b)) * F (d a) (d b) (d c)) ∧
  (∀ a b : Fin 5,
    coeffW (g r) (d a) (d b) = coeffW (g r) (d b) (d a)) ∧
  (0 ≤ coeffJ (g r) ∧ ∀ a : Fin 5, 0 ≤ coeffU (g r) (d a))

private instance (r : Nat) : Decidable (rowFacts r) := by
  unfold rowFacts
  infer_instance

private theorem rowFacts_0 : rowFacts 0 := by decide +kernel
private theorem rowFacts_1 : rowFacts 1 := by decide +kernel
private theorem rowFacts_2 : rowFacts 2 := by decide +kernel
private theorem rowFacts_3 : rowFacts 3 := by decide +kernel
private theorem rowFacts_4 : rowFacts 4 := by decide +kernel
private theorem rowFacts_5 : rowFacts 5 := by decide +kernel
private theorem rowFacts_6 : rowFacts 6 := by decide +kernel
private theorem rowFacts_7 : rowFacts 7 := by decide +kernel
private theorem rowFacts_8 : rowFacts 8 := by decide +kernel
private theorem rowFacts_9 : rowFacts 9 := by decide +kernel
private theorem rowFacts_10 : rowFacts 10 := by decide +kernel
private theorem rowFacts_11 : rowFacts 11 := by decide +kernel
private theorem rowFacts_12 : rowFacts 12 := by decide +kernel
private theorem rowFacts_13 : rowFacts 13 := by decide +kernel
private theorem rowFacts_14 : rowFacts 14 := by decide +kernel
private theorem rowFacts_15 : rowFacts 15 := by decide +kernel
private theorem rowFacts_16 : rowFacts 16 := by decide +kernel
private theorem rowFacts_17 : rowFacts 17 := by decide +kernel
private theorem rowFacts_18 : rowFacts 18 := by decide +kernel
private theorem rowFacts_19 : rowFacts 19 := by decide +kernel
private theorem rowFacts_20 : rowFacts 20 := by decide +kernel
private theorem rowFacts_21 : rowFacts 21 := by decide +kernel
private theorem rowFacts_22 : rowFacts 22 := by decide +kernel
private theorem rowFacts_23 : rowFacts 23 := by decide +kernel
private theorem rowFacts_24 : rowFacts 24 := by decide +kernel
private theorem rowFacts_25 : rowFacts 25 := by decide +kernel
private theorem rowFacts_26 : rowFacts 26 := by decide +kernel
private theorem rowFacts_27 : rowFacts 27 := by decide +kernel

private theorem checked_rowFacts : ∀ i, i < 28 → rowFacts i :=
  Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.pushCase (Cube.Optimal.noCases (p := rowFacts)) rowFacts_0) rowFacts_1) rowFacts_2) rowFacts_3) rowFacts_4) rowFacts_5) rowFacts_6) rowFacts_7) rowFacts_8) rowFacts_9) rowFacts_10) rowFacts_11) rowFacts_12) rowFacts_13) rowFacts_14) rowFacts_15) rowFacts_16) rowFacts_17) rowFacts_18) rowFacts_19) rowFacts_20) rowFacts_21) rowFacts_22) rowFacts_23) rowFacts_24) rowFacts_25) rowFacts_26) rowFacts_27

private theorem zeroTable : ∀ a b c : Fin 5,
    coeffL (d a) (d b) (d c) + coeffL (d c) (d a) (d b) + coeffL (d b) (d c) (d a) = 0 :=
  by decide +kernel

theorem chords {z : Int} (lo : -8 ≤ z) (hi : z ≤ 19) :
    chordOK z (coeffA z) (coeffB z) := by
  intro a ha x lb ub
  obtain ⟨r,hr,rfl⟩ := numG lo hi
  obtain ⟨i,rfl⟩ := numD ha
  obtain ⟨j,rfl⟩ := numT lb ub
  exact (checked_rowFacts r hr).1 i j

theorem weights {z : Int} (lo : -8 ≤ z) (hi : z ≤ 19) :
    weightOK z (coeffB z) (coeffU z) (coeffW z) (coeffJ z) coeffL := by
  intro a b c ha hb hc h
  obtain ⟨r,hr,rfl⟩ := numG lo hi
  obtain ⟨i,rfl⟩ := numD ha
  obtain ⟨j,rfl⟩ := numD hb
  obtain ⟨k,rfl⟩ := numD hc
  exact (checked_rowFacts r hr).2.1 i j k h

theorem symmetry {z : Int} (lo : -8 ≤ z) (hi : z ≤ 19) :
    ∀ a b, valid a → valid b → coeffW z a b = coeffW z b a := by
  intro a b ha hb
  obtain ⟨r,hr,rfl⟩ := numG lo hi
  obtain ⟨i,rfl⟩ := numD ha
  obtain ⟨j,rfl⟩ := numD hb
  exact (checked_rowFacts r hr).2.2.1 i j

theorem nonneg {z : Int} (lo : -8 ≤ z) (hi : z ≤ 19) :
    0 ≤ coeffJ z ∧ ∀ a, valid a → 0 ≤ coeffU z a := by
  obtain ⟨r,hr,rfl⟩ := numG lo hi
  obtain ⟨a,b⟩ := (checked_rowFacts r hr).2.2.2
  refine ⟨a,fun k hk => ?_⟩
  obtain ⟨i,rfl⟩ := numD hk
  exact b i

theorem zero :
    ∀ a b c, valid a → valid b → valid c → eligible a b c →
      coeffL a b c + coeffL c a b + coeffL b c a = 0 := by
  intro a b c ha hb hc _
  obtain ⟨i,rfl⟩ := numD ha
  obtain ⟨j,rfl⟩ := numD hb
  obtain ⟨k,rfl⟩ := numD hc
  exact zeroTable i j k

#print axioms chords
#print axioms weights
#print axioms symmetry
#print axioms zero
#print axioms nonneg
end Cube.S17.Adv
