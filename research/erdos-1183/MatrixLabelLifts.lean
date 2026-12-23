import MatrixLabelPolynomial

/-!
# Recovering coefficient bins

At a prescribed position the integral error and the quotient of the
predicted quadratic by F determine its exact integer value. Three lifted
values determine the quadratic by cancellation in the integers. A repeated
value of a linear wave instead constrains its slope modulo F. None of these
arguments requires an invertible gap in the residue ring.
-/

set_option autoImplicit false

namespace MatrixLabel
noncomputable section

variable {α β σ ι : Type*} {P : α → Prop} {g : α → β} {F Q T E n r : ℕ}

private theorem quotient_unique {a b q : ℤ}
    (h : a ≡ b [ZMOD q]) (he : a / q = b / q) : a = b := by
  calc
    a = a % q + q * (a / q) := (Int.emod_add_mul_ediv _ _).symm
    _ = b % q + q * (b / q) := by rw [h.eq,he]
    _ = b := Int.emod_add_mul_ediv _ _

/-- Lift a known residue with a symmetric bound on the representative. -/
theorem Cost.lifts {K : ℕ} {v : α → ℤ} (h : Cost P g n) (hQ : 0 < Q)
    (hv : ∀ a, P a → |v a| ≤ (K : ℤ) * Q)
    (hc : ∀ a, P a → ∀ b, P b → g a = g b → v a ≡ v b [ZMOD (Q : ℤ)]) :
    Cost P v ((2*K + 1) * n) := by
  have hq : 0 < (Q : ℤ) := by omega
  have hdiv : Cost P (fun a => v a / (Q : ℤ)) (2*K + 1) := by
    apply Cost.interval 0
    intro a ha
    obtain ⟨hl,hu⟩ := abs_le.mp (hv a ha)
    rw [sub_zero, abs_le]
    constructor
    · rw [Int.le_ediv_iff_mul_le hq, neg_mul]
      exact hl
    · rw [Int.le_iff_lt_add_one, Int.ediv_lt_iff_lt_mul hq, add_mul, one_mul]
      omega
  apply (hdiv.pair h).determines
  intro a ha b hb he
  obtain ⟨hd,hg⟩ := Prod.mk.inj he
  exact quotient_unique (hc a ha b hb hg) hd

/-- If r times the slope modulo Q is known then at most r slopes remain. -/
theorem Cost.slope {v : α → ℤ} (h : Cost P g n) (hQ : 0 < Q)
    (hr : 0 < r) (ht : r ≤ T) (hv : ∀ a, P a → 0 ≤ v a ∧ v a < Q)
    (hc : ∀ a, P a → ∀ b, P b → g a = g b →
      (r : ℤ) * v a ≡ (r : ℤ) * v b [ZMOD (Q : ℤ)]) :
    Cost P v (T * n) := by
  have hq : 0 < (Q : ℤ) := by omega
  have hp : 0 < (r : ℤ) := by omega
  have hdiv : Cost P (fun a => (r : ℤ) * v a / Q) T := by
    apply Cost.bounded
    intro a ha
    obtain ⟨hl,hu⟩ := hv a ha
    rw [Int.le_ediv_iff_mul_le hq, zero_mul, Int.ediv_lt_iff_lt_mul hq]
    exact ⟨mul_nonneg hp.le hl,(mul_lt_mul_of_pos_left hu hp).trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hq.le)⟩
  apply (hdiv.pair h).determines
  intro a ha b hb he
  obtain ⟨hd,hg⟩ := Prod.mk.inj he
  exact mul_left_cancel₀ hp.ne' (quotient_unique (hc a ha b hb hg) hd)

private theorem secant {a b : Bins} {x y : ℤ} (hxy : x ≠ y)
    (hx : quad a x = quad b x) (hy : quad a y = quad b y) :
    a.2.1 + (x+y)*a.2.2 = b.2.1 + (x+y)*b.2.2 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
  unfold quad at hx hy
  linear_combination hx - hy

/-- Vandermonde uniqueness over the integers for three arbitrary distinct
offsets, including negative offsets. -/
theorem quad_injective {a b : Bins} {x y z : ℤ} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hx : quad a x = quad b x)
    (hy : quad a y = quad b y) (hz : quad a z = quad b z) : a = b := by
  have hu := secant hxy hx hy
  have hv := secant hxz hx hz
  have h₂ : a.2.2 = b.2.2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hyz)
    linear_combination hu - hv
  rw [h₂] at hu
  have h₁ := add_right_cancel hu
  rw [quad,quad,h₂,h₁] at hx
  exact Prod.ext (add_right_cancel (add_right_cancel hx)) (Prod.ext h₁ h₂)

theorem quad_bound {v : Wave σ} (hv : BoundedWave F v) {j : ℤ} (hj : |j| ≤ (T : ℤ)) :
    |quad (bins v) j| ≤ ((1 + T + T^2 : ℕ) : ℤ) * F := by
  have h₀ : |(bins v).1| ≤ (F : ℤ) := by
    rw [abs_of_nonneg hv.constant.1]
    exact hv.constant.2.le
  have h₁ : |(bins v).2.1| ≤ (F : ℤ) := by
    rw [abs_of_nonneg hv.linear.1]
    exact hv.linear.2.le
  have h₂ : |(bins v).2.2| ≤ (F : ℤ) := by
    rw [abs_of_nonneg hv.quadratic.1]
    exact hv.quadratic.2.le
  unfold quad
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_mul,abs_mul,abs_pow]
  push_cast
  rw [add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add h₀ (mul_le_mul hj h₁ (abs_nonneg _) (Nat.cast_nonneg _)))
    (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hj 2) h₂ (abs_nonneg _) (by positivity))

def liftPrice (s T E : ℕ) : ℕ :=
  (2 * (1 + T + T^2) + 1) * (2 * radius s T E + 1)

def triplePrice (s k T E : ℕ) : ℕ := liftPrice s T E ^ 3 * wavePrice s k T E

def repeatPrice (s k T E : ℕ) : ℕ :=
  (T * (2 * radius s T E + 1)^2) * wavePrice s k T E

namespace Form
variable [Fintype σ] (A : Form ι σ) (w : α → Wave σ)

theorem observation_cost (hF : 0 < F) (hJ : ∀ i, |A.j i| ≤ (T : ℤ))
    (hE : ∀ i l, |A.e i l| ≤ (E : ℤ)) (hv : ∀ a, P a → BoundedWave F (w a))
    (i : ι) (z : ℤ) (hz : ∀ a, P a → A.out i (w a) F = z) :
    Cost P (fun a => quad (bins (w a)) (A.j i)) (liftPrice (Fintype.card σ) T E) := by
  have he : Cost P (fun a => A.residue i (w a)) (2 * radius (Fintype.card σ) T E + 1) :=
    Cost.interval 0 fun a ha => by
      rw [sub_zero]
      exact A.residue_bound i _ (hJ i) (hE i) (hv a ha)
  apply he.lifts hF (fun a ha => quad_bound (hv a ha) (hJ i))
  intro a ha b hb hr
  have ho := (hz a ha).trans (hz b hb).symm
  rw [out_eq,out_eq,hr] at ho
  exact Int.ModEq.add_left_cancel' ⌊A.c i⌋ (Int.ModEq.add_right_cancel' (A.residue i (w b)) ho)

variable [Fintype ι]

/-- Three prescribed positions leave only a polynomial number of exact words. -/
theorem triple_cost (hF : 0 < F) (hJ : ∀ i, |A.j i| ≤ (T : ℤ))
    (hE : ∀ i l, |A.e i l| ≤ (E : ℤ)) (hv : ∀ a, P a → BoundedWave F (w a))
    (i j k : ι) (hij : A.j i ≠ A.j j) (hik : A.j i ≠ A.j k) (hjk : A.j j ≠ A.j k)
    (x y z : ℤ) (hx : ∀ a, P a → A.out i (w a) F = x)
    (hy : ∀ a, P a → A.out j (w a) F = y) (hz : ∀ a, P a → A.out k (w a) F = z) :
    Cost P (fun a i => A.out i (w a) F)
      (triplePrice (Fintype.card σ) (Fintype.card ι) T E) := by
  have hi := A.observation_cost w hF hJ hE hv i x hx
  have hj := A.observation_cost w hF hJ hE hv j y hy
  have hk := A.observation_cost w hF hJ hE hv k z hz
  have hb : Cost P (fun a => bins (w a)) (liftPrice (Fintype.card σ) T E ^ 3) := by
    rw [show (3:ℕ) = 2+1 by rfl, pow_succ', sq]
    apply (hi.pair (hj.pair hk)).determines
    intro a _ b _ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact quad_injective hij hik hjk h₁ (Prod.mk.inj h₂).1 (Prod.mk.inj h₂).2
  exact hb.branch fun b => A.fixed_cost w hJ hE (fun a ha => hv a ha.1) b fun _ ha => ha.2

/-- A repeat fixes the gap times the linear coefficient after two bounded
integer errors are given. No value of the repeated letter is prescribed. -/
theorem repeat_cost (hF : 0 < F) (hJ : ∀ i, |A.j i| ≤ (T : ℤ))
    (hE : ∀ i l, |A.e i l| ≤ (E : ℤ)) (hv : ∀ a, P a → BoundedWave F (w a))
    (c : ℤ) (hc : ∀ a, P a → (bins (w a)).1 = c)
    (hz : ∀ a, P a → (bins (w a)).2.2 = 0)
    (i j : ι) (hr : 0 < r) (ht : r ≤ T) (hj : A.j j = A.j i + r)
    (he : ∀ a, P a → A.out i (w a) F = A.out j (w a) F) :
    Cost P (fun a i => A.out i (w a) F)
      (repeatPrice (Fintype.card σ) (Fintype.card ι) T E) := by
  let d (a : α) := (bins (w a)).2.1
  have hmod (a : α) (ha : P a) :
      (r : ℤ) * d a + (⌊A.c j⌋ + A.residue j (w a)) ≡
        ⌊A.c i⌋ + A.residue i (w a) [ZMOD (F : ℤ)] := by
    have h := (he a ha).symm
    rw [out_eq,out_eq,quad,quad,hz a ha,hj] at h
    apply Int.ModEq.add_left_cancel' ((bins (w a)).1 + A.j i * d a)
    unfold d
    unfold Int.ModEq
    convert h using 2 <;> ring
  have hres (l : ι) : Cost P (fun a => A.residue l (w a))
      (2 * radius (Fintype.card σ) T E + 1) :=
    Cost.interval 0 fun a ha => by
      rw [sub_zero]
      exact A.residue_bound l _ (hJ l) (hE l) (hv a ha)
  have hd : Cost P d (T * (2 * radius (Fintype.card σ) T E + 1)^2) := by
    rw [sq]
    apply ((hres i).pair (hres j)).slope hF hr ht (fun a ha => (hv a ha).linear)
    intro a ha b hb h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have ha' := hmod a ha
    rw [h₁,h₂] at ha'
    exact Int.ModEq.add_right_cancel' _ (ha'.trans (hmod b hb).symm)
  exact hd.branch fun b => A.fixed_cost w hJ hE (fun a ha => hv a ha.1) (c,b,0)
    fun a ha => Prod.ext (hc a ha.1) (Prod.ext ha.2 (hz a ha.1))

end Form
#print axioms Form.triple_cost
#print axioms Form.repeat_cost
#print axioms Cost.slope

end
end MatrixLabel
