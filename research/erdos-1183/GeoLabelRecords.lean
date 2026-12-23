import GeoLabelPacket

/-!
# The variable four-site count and its individual-row consequence

A matrix budget is needed only for the first three prescribed positions
after length and sites have been fixed. The ordinary rounding condition
and the cubic horizon bound are the other input estimates. The output is
a cover for variable-length records containing every position, including
omitted ones. For rows, the preceding history is held fixed and the
number of choices per record is bounded by a polynomial. This argument
does not count families of rows.
-/

set_option autoImplicit false

namespace GeoLabel

open MatrixLabel Finset Real

noncomputable section

variable {α β γ : Type*}

/-- Matrix observation bound after three prescriptions. The function
`cls` may include the class of an extension for a restricted segment. -/
def MatrixBudget (P : α → Prop) (L : α → ℕ) (M : α → ℕ → β) (cls : α → γ)
    (m F : ℕ) : Prop :=
  ∀ Q : α → Prop, (∀ a, Q a → P a) → ∀ s : Sites, s.len ≤ m^2 →
  (∀ a, Q a → L a = s.len) →
  (∀ a, Q a → ∀ b, Q b → ∀ z ∈ ({s.a,s.b,s.c} : Finset ℕ), M a z = M b z) →
  Cost Q (Schedule.matrixPart M cls s.len) (m^F)

namespace Schedule

variable {P : α → Prop} {I m F : ℕ} {A B : ℝ}
variable (S : Schedule) (x d L : α → ℕ) (C : Cubics I)
variable (M : α → ℕ → β) (cls : α → γ)

/-- Ordinary words or internal segments, with their own starts. -/
def OrdinaryFamily (m : ℕ) (P : α → Prop) :=
  ∀ a, P a → S.Ordinary x d m (L a) (fun b => b = a)

theorem OrdinaryFamily.fiber {S : Schedule} {x d L : α → ℕ} {Q : α → Prop}
    (h : S.OrdinaryFamily x d L m P) (hQ : ∀ a, Q a → P a) (r : ℕ)
    (hr : ∀ a, Q a → L a = r) : S.Ordinary x d m r Q := by
  have H (a) (ha : Q a) : S.Ordinary x d m r (fun b => b = a) := by
    rw [← hr a ha]
    exact h a (hQ a ha)
  exact ⟨fun a ha => (H a ha).1 a rfl, fun a ha => (H a ha).2 a rfl⟩

/-- Length, the complete word, class data and divisor vector. -/
def record (a : α) :=
  (L a, fun z : ℕ => if z < L a then some (S.key x d C M a z) else none,
    cls a, C.divisor d a)

theorem packet_determines {a b : α} {n : ℕ} (ha : L a = n) (hb : L b = n)
    (h : S.packet x d C M cls n a = S.packet x d C M cls n b) :
    S.record x d L C M cls a = S.record x d L C M cls b := by
  obtain ⟨hw, hr⟩ := Prod.mk.inj h
  unfold record
  rw [ha, hb]
  refine Prod.ext rfl (Prod.ext ?_ hr)
  funext z
  change (if z < n then some (S.key x d C M a z) else none) =
    (if z < n then some (S.key x d C M b z) else none)
  by_cases h : z < n
  · rw [if_pos h, if_pos h]
    exact congrArg some (congrFun hw ⟨z,h⟩)
  · rw [if_neg h, if_neg h]

/-- This version fixes the sites and the four values, but allows
arbitrary multiplicity of the witnesses. -/
theorem records_fixed (hm : 16 ≤ m) (hs : Covers m)
    (ho : S.OrdinaryFamily x d L m P)
    (hM : MatrixBudget P L M cls m F)
    (hF : (F:ℝ) ≤ A * (m:ℝ)^(0.25:ℝ))
    (hI : (I:ℝ) ≤ B * logb 2 m)
    (Q : α → Prop) (hQ : ∀ a, Q a → P a) (s : Sites) (hL : s.len ≤ m^2)
    (hl : ∀ a, Q a → L a = s.len)
    (hK : Sites.Agrees Q (S.key x d C M) s) :
    Bits Q (S.record x d L C M cls) (recordBits m (A+5571) (176*B)) := by
  have h₁ := hM Q hQ s hL hl (by
    intro a ha b hb z hz
    have hv : z ∈ ({s.a,s.b,s.c,s.d} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton] at hz ⊢
      exact hz.imp_right (Or.imp_right Or.inl)
    exact congrArg Prod.fst (hK a ha b hb z hv))
  have h₂ := S.fixed_bits x d C M cls hm hs s hL (ho.fiber hQ _ hl) h₁ hF hI hK
  exact h₂.determines fun a ha b hb =>
    S.packet_determines x d L C M cls (hl a ha) (hl b hb)

abbrev Full (S : Schedule) (I : ℕ) (β : Type*) :=
  β × ((∀ j, S.geo ≤ j → GeoData (index j)) × (∀ j, S.dy ≤ j → ℤ)) ×
    (Fin I → ℕ × ℕ)

/-- The four prescribed sites may vary, and the prescribed letters need
not be distinct. A set of up to four possible values suffices even if
the same value is observed at all four positions. -/
theorem four_records
    (hm : 16 ≤ m) (hs : Covers m) (hL : ∀ a, P a → L a ≤ m^2)
    (ho : S.OrdinaryFamily x d L m P) (hM : MatrixBudget P L M cls m F)
    (hF : (F:ℝ) ≤ A * (m:ℝ)^(0.25:ℝ))
    (hI : (I:ℝ) ≤ B * logb 2 m)
    (W : Finset (S.Full I β)) (hW : W.card ≤ 4)
    (ht : Sites.Through P L (S.key x d C M) W) :
    Bits P (S.record x d L C M cls) (recordBits m (A+5590) (176*B)) := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have h₁ := Sites.fixed hm hL hW ht (S.records_fixed x d L C M cls hm hs ho hM hF hI)
  apply h₁.bound
  unfold recordBits
  linarith only [mul_le_mul_of_nonneg_right (one_le_rpow hm' (by norm_num : (0:ℝ) ≤ 0.25))
    (logb_nonneg (by norm_num : (1:ℝ)<2) hm')]

open scoped Classical in
/-- The incidence bound for individual rows through four variables. -/
theorem four_rows {ρ : Type*} (r : ℕ) (row : α → ρ)
    (hm : 16 ≤ m) (hs : Covers m) (hL : ∀ a, P a → L a ≤ m^2)
    (ho : S.OrdinaryFamily x d L m P) (hM : MatrixBudget P L M cls m F)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hF : (F:ℝ) ≤ A * (m:ℝ)^(0.25:ℝ))
    (hI : (I:ℝ) ≤ B * logb 2 m)
    (W : Finset (S.Full I β)) (hW : W.card = 4)
    (ht : ∀ a, P a → W ⊆ (range (L a)).image (S.key x d C M a))
    (hr : ∀ b, Cost (fun a => P a ∧ S.record x d L C M cls a = b) row (m^r)) :
    Bits P row ((200*(A+5590+r) + 40000*(176*B)) * (m:ℝ)^(0.30:ℝ)) := by
  have h₁ := S.four_records x d L C M cls hm hs hL ho hM hF hI W hW.le
    (fun a ha => Sites.of_distinct hW (ht a ha))
  have hm₁ : 1 ≤ m := by omega
  have hm₂ : 1 ≤ (m:ℝ) := by exact_mod_cast hm₁
  have hl := logb_nonneg (by norm_num : (1:ℝ)<2) hm₂
  apply (h₁.branch (fun b => Bits.of_power hm₁ (hr b))).bound
  apply le_trans _ (row_bits (A:=A+5590+r) (B:=176*B) hm₁ (by positivity) (by positivity))
  unfold recordBits
  have hp := one_le_rpow hm₂ (by norm_num : (0:ℝ) ≤ 0.25)
  linarith only [mul_le_mul_of_nonneg_left hp
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hl)]

#print axioms records_fixed
#print axioms four_records
#print axioms four_rows

end Schedule

end
end GeoLabel
