import LabelHeavyThreshold
import GeoLabelMatrixBudget

/-!
# Slow word cost at a prescribed heavy letter

The middle test pins a slow value at a heavy position. Four of its
occurrences suffice to run the variable-site argument. Three positions
control the matrix word and two control the geometric part. The bound
counts whole ordered slow words and is uniform over the matrix scales,
frequencies, marks and interval. Only the matrix dimension enters the
coefficient. The exact heavy subset can therefore be retained at no
extra cost.
-/

set_option autoImplicit false
open Filter Finset Real ForcedWord GeoLabel
open scoped Classical
noncomputable section

namespace LabelHeavy

variable {σ γ β α : Type} [Fintype σ] {k m : ℕ} {ε : ℝ} {P : α → Prop}

private theorem sites {A : ℝ} {x d : α → ℕ} {slow : ℕ → β} {v : β}
    (h : Room A ε m)
    (hv : ∀ a, P a → ∃ u ∈ heavy slow m (x a) (d a) k, slow (x a + u*d a) = v) :
    Sites.Through P (fun _ => k) (fun a i => slow (x a + i*d a)) {v} := by
  intro a ha
  obtain ⟨u,hu,he⟩ := hv a ha
  obtain ⟨e,he'⟩ := h.four_copies hu
  let s : Sites := ⟨k, e 0, e 1, e 2, e 3, e.strictMono (by decide),
    e.strictMono (by decide), e.strictMono (by decide), (he' 3).1⟩
  have h₀ (i : Fin 4) : slow (x a + e i * d a) ∈ ({v} : Finset β) :=
    mem_singleton.mpr ((he' i).2.trans he)
  refine ⟨s,rfl,fun i => ?_⟩
  unfold Sites.slot
  split_ifs
  · exact h₀ 0
  · exact h₀ 1
  · exact h₀ 2
  · exact h₀ 3

variable (S : Schedule) (M : Table σ γ) (x d : α → ℕ) (slow : ℕ → β)

/-- Equality of the slow key is exactly equality of both visible parts. -/
def Key : Prop :=
  ∀ a b i, slow (x a + i*d a) = slow (x b + i*d b) ↔
    M.letters x d a i = M.letters x d b i ∧ S.extra x d a i = S.extra x d b i

private def price (m : ℕ) := M.exponent (2*m) + 619 * cap m ^ 2

private theorem rate (h : Room (Table.rate (Fintype.card σ)) ε m) :
    19 * logb 2 m + (price M m:ℝ) * logb 2 m ≤ ε * m := by
  have hm : 1 ≤ m := le_trans (by decide : 1 ≤ 16) h.size
  have h₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hl := logb_nonneg (by norm_num : (1:ℝ)<2) h₁
  have he : 19 + (price M m:ℝ) ≤ (Table.rate (Fintype.card σ)+5590)*(m:ℝ)^(0.25:ℝ) := by
    unfold price
    push_cast
    linarith only [M.exponent_bound hm (le_refl (2*m)), cap_sq hm,
      one_le_rpow h₁ (by norm_num : (0:ℝ) ≤ 0.25)]
  apply le_trans _ h.cost
  unfold recordBits
  linarith only [mul_le_mul_of_nonneg_right he hl]

private theorem fixed (h : Room (Table.rate (Fintype.card σ)) ε m)
    (hkey : Key S M x d slow)
    (ho : S.OrdinaryFamily x d (fun _ => k) m P)
    (hM : MatrixBudget P (fun _ => k) (M.letters x d)
      (M.classes x d (fun _ => k) (2*m)) m (M.exponent (2*m)))
    (Q : α → Prop) (hQ : ∀ a, Q a → P a)
    (s : Sites) (hs : s.len ≤ m^2) (hL : ∀ a, Q a → k = s.len)
    (hag : Sites.Agrees Q (fun a i => slow (x a + i*d a)) s) :
    Bits Q (fun a (i : Fin k) => slow (x a + i.val*d a))
      ((price M m:ℝ) * logb 2 m) := by
  have ha := s.ab
  have hb := s.bc
  have hc := s.cd
  have hd := s.last
  let i : Fin s.len := ⟨s.a,by omega⟩
  let j : Fin s.len := ⟨s.b,by omega⟩
  have hmat := hM Q hQ s hs hL (by
    intro a ha b hb z hz
    have hz' : z ∈ ({s.a,s.b,s.c,s.d} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton] at hz ⊢
      exact hz.imp_right (Or.imp_right Or.inl)
    exact ((hkey a b z).mp (hag a ha b hb z hz')).1)
  have hgeo := S.extra_cost x d h.size hs h.covers (ho.fiber hQ _ hL)
    i j (ne_of_lt (show i < j from ha))
    (fun a ha b hb => ((hkey a b s.a).mp (hag a ha b hb s.a (by simp))).2)
    (fun a ha b hb => ((hkey a b s.b).mp (hag a ha b hb s.b (by simp))).2)
  have hcst := hmat.pair hgeo
  unfold extraPrice at hcst
  rw [← pow_add] at hcst
  have hm : 1 ≤ m := le_trans (by decide : 1 ≤ 16) h.size
  apply (Bits.of_power hm hcst).determines
  intro a ha b _ he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  funext z
  let t : Fin s.len := ⟨z.val,by rw [← hL a ha]; exact z.isLt⟩
  exact (hkey a b z.val).mpr ⟨congrFun (congrArg Prod.fst h₁) t, congrFun h₂ t⟩

/-- Prescribing the slow value at any one heavy site costs the same
as prescribing it at four ordered sites, up to a logarithmic term. -/
theorem slow_cost (h : Room (Table.rate (Fintype.card σ)) ε m)
    (hkey : Key S M x d slow) (hk : k ≤ m)
    (hd : ∀ a, P a → AtScale m (d a))
    (ho : S.OrdinaryFamily x d (fun _ => k) m P)
    (hm : M.Ordinary x d (fun _ => k) m P)
    (v : β)
    (hv : ∀ a, P a → ∃ u ∈ heavy slow m (x a) (d a) k, slow (x a + u*d a) = v) :
    Bits P (fun a (i : Fin k) => slow (x a + i.val*d a)) (ε * m) := by
  have hp : 2 ≤ m := le_trans (by decide : 2 ≤ 16) h.size
  have hM := M.budget x d (fun _ => k) hp hm
    (fun a ha => span (hd a ha) hk)
  have hl : k ≤ m^2 := hk.trans (le_self_pow₀ (by omega) (by decide))
  have h₀ := Sites.fixed h.size (fun _ _ => hl) (by simp : ({v} : Finset β).card ≤ 4)
    (sites h hv) (fixed S M x d slow h hkey ho hM)
  exact h₀.bound (rate M h)

#print axioms slow_cost

end LabelHeavy
