import GeoLabelPacket
import GeoLabelMatrixLow
import GeoLabelCompletion
import GeoLabelCubicBits

/-!
# Completing the upper slow key at one position

Retain every matrix, geometric and dyadic component with scale at
least u. The remaining entries have a linear bit bound in u. At
u = m^0.8, including cubic letters through i ≤ 0.76 log₂ m preserves
this order. This conclusion requires the upper bounds on the matrix
moduli and the aggregate cubic logarithms, and no restrictions on
the start or step.
-/

set_option autoImplicit false

namespace GeoLabel.Schedule

open MatrixLabel Finset Real

noncomputable section

variable {α σ γ : Type*} {P : α → Prop} {m I : ℕ} {A u : ℝ}
variable (S : Schedule) (x d : α → ℕ)

def upperExtra (u : ℝ) (a : α) (z : ℕ) :=
  ((fun (j : ℕ) (_ : S.geo ≤ j) (_ : u ≤ (index j:ℝ)) =>
      reading (index j) (x a) (d a) z),
   (fun (j : ℕ) (_ : S.dy ≤ j) (_ : u ≤ ((2^j:ℕ):ℝ)) =>
      bit (2^j) (x a) (d a) z))

private theorem dyadic_bits (hu : 1 ≤ u) (z : ℕ) :
    Bits P (fun a (j : Fin ⌈u⌉₊) => bit (2^j.val) (x a) (d a) z) (2 * u) := by
  let v (a : α) (j : Fin ⌈u⌉₊) := bit (2^j.val) (x a) (d a) z
  have h (j : Fin ⌈u⌉₊) : Bits P (fun a => v a j) 1 := by
    refine ⟨2, ?_, by norm_num⟩
    exact Cost.modulo (fun a => (samples (2^j.val) (x a) (d a)).ticks z) (by decide)
  apply (Bits.product (v:=v) (u:=fun _ => 1) h).bound
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hu), hu]

theorem complete_extra (hs : Covers m) (hu : 1 ≤ u) (ht : u ≤ (m:ℝ)^2) (z : ℕ)
    (hv : ∀ a, P a → ∀ b, P b → S.upperExtra x d u a z = S.upperExtra x d u b z) :
    Bits P (fun a => S.extra x d a z) (144002 * u) := by
  have hg := supplement_bits (P:=P) (m:=m) S.large hu (fun a => x a) (fun a => d a) z
  have hd := dyadic_bits (P:=P) x d hu z
  apply ((hg.pair hd).bound (show 144000*u + 2*u ≤ 144002*u by linarith)).determines
  intro a ha b hb he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  obtain ⟨h₃, h₄⟩ := Prod.mk.inj (hv a ha b hb)
  apply Prod.ext
  · funext j hj
    by_cases h : u ≤ (index j:ℝ)
    · exact congrFun (congrFun (congrFun h₃ j) hj) h
    · exact congrFun h₁ ⟨j, below_mem hs hj (lt_of_not_ge h) ht⟩
  · funext j hj
    by_cases h : u ≤ ((2^j:ℕ):ℝ)
    · exact congrFun (congrFun (congrFun h₄ j) hj) h
    · have hj' := Nat.lt_ceil.mpr (lt_of_not_ge h)
      exact congrFun h₂ ⟨j, Nat.lt_two_pow_self.trans hj'⟩

variable (M : Table σ γ) [Fintype σ]

def upperKey (u : ℝ) (a : α) (z : ℕ) :=
  (M.upper u x d a z, S.upperExtra x d u a z)

abbrev Projected (S : Schedule) (M : Table σ γ) (u : ℝ) :=
  (∀ j, M.first ≤ j → u ≤ ((j^4:ℕ):ℝ) → Letter σ) ×
  (∀ j, S.geo ≤ j → u ≤ (index j:ℝ) → GeoData (index j)) ×
  (∀ j, S.dy ≤ j → u ≤ ((2^j:ℕ):ℝ) → ℤ)

def completionRate (s : ℕ) (A : ℝ) := Table.alphabetRate s A + 145542

theorem complete (C : Cubics I) (hm : 1 ≤ m) (hs : Covers m)
    (hA : M.Sized A) (hI : (I:ℝ) ≤ 0.76 * logb 2 m)
    (hc : C.volume ≤ 770 * (2:ℝ)^I) (z : ℕ)
    (hv : ∀ a, P a → ∀ b, P b →
      S.upperKey x d M ((m:ℝ)^(0.8:ℝ)) a z =
        S.upperKey x d M ((m:ℝ)^(0.8:ℝ)) b z) :
    Bits P (fun a => S.key x d C (M.letters x d) a z)
      (completionRate (Fintype.card σ) A * (m:ℝ)^(0.8:ℝ)) := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hu := one_le_rpow h (by norm_num : (0:ℝ) ≤ 0.8)
  have ht : (m:ℝ)^(0.8:ℝ) ≤ (m:ℝ)^2 := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le h (by norm_num)
  have hx := M.complete hA hu x d z (P:=P) (fun a ha b hb =>
    congrArg Prod.fst (hv a ha b hb))
  have he := S.complete_extra x d hs hu ht z (P:=P) (fun a ha b hb =>
    congrArg Prod.snd (hv a ha b hb))
  have hk := C.projected_bits (P:=P) x d hm hI hc z
  apply (hx.pair (he.pair hk)).bound
  unfold completionRate
  exact le_of_eq (by ring)

#print axioms complete_extra
#print axioms complete

end
end GeoLabel.Schedule
