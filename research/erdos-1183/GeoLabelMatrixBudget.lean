import GeoLabelMatrixData
import MatrixLabelAggregate
import GeoLabelRecords
import MatrixLabelGrowth

/-!
# Three matrix prescriptions on all finite sets of visible indices

We use the three prescribed sites as signed offsets from the first
of them. Each index j⁴ ≤ U carries a class as well as letters. The
indices U < j⁴ ≤ m² may include one change of rounded argument. Its
uniqueness follows from the common dyadic rounding and the span
bound. No information at an omitted site is discarded from the key.
-/

set_option autoImplicit false

namespace GeoLabel.Table

open MatrixLabel Finset

noncomputable section

variable {α σ γ : Type*} {m U k : ℕ} {P : α → Prop} [Fintype σ]
variable (M : Table σ γ) (x d : α → ℕ)

def anchored (U m : ℕ) (first i : Fin k) :=
  fullRecord
    (fun r : ↥(M.early U) => M.scale r.val)
    (fun r : ↥(M.later U m) => M.scale r.val)
    (fun a r => M.sample (x a) (d a) i.val r.val)
    (fun a r => M.sample (x a) (d a) i.val r.val)
    (fun r => M.mark k r.val) first i

def price (k U m : ℕ) :=
  (threePrice (Fintype.card σ) k)^Fintype.card ↥(M.early U) *
    ((Fintype.card ↥(M.later U m) + 1) * (futurePrice (Fintype.card σ) k + 1))

theorem anchored_cost (m : ℕ) (first i j t : Fin k) (hij : i < j) (hjt : j < t)
    (hspan : ∀ a, P a → ((k:ℝ)-1)*d a < (2:ℝ)^U)
    (hp : ∀ a, P a → ∀ b, P b → ∀ z ∈ ({i.val,j.val,t.val} : Finset ℕ),
      M.letters x d a z = M.letters x d b z) :
    Cost P (M.anchored x d U m first i) (M.price k U m) := by
  have he (z : Fin k) (hz : z.val ∈ ({i.val,j.val,t.val} : Finset ℕ))
      (a) (ha : P a) (b) (hb : P b) (l : ↥(M.early U)) :
      (M.sample (x a) (d a) i.val l.val).letter (M.scale l.val) (MatrixLabel.offset i z) =
        (M.sample (x b) (d b) i.val l.val).letter (M.scale l.val) (MatrixLabel.offset i z) := by
    rw [M.shift, M.shift]
    exact congrFun (congrFun (hp a ha b hb z.val hz) l.val) (M.early_iff.mp l.property).1
  have hi : Function.Injective (fun l : ↥(M.later U m) => l.val^4) :=
    fun _ _ h => Subtype.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) h)
  refine fullRecord_explicit (P:=P)
    (fun r : ↥(M.early U) => M.scale r.val)
    (fun r : ↥(M.later U m) => M.scale r.val)
    (fun a r => M.sample (x a) (d a) i.val r.val)
    (fun a r => M.sample (x a) (d a) i.val r.val)
    (fun r => M.mark k r.val) first i j t hij hjt ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ _ => M.valid _ _ _ _
  · exact fun _ _ _ => M.valid _ _ _ _
  · intro a ha
    exact actual_future (x a) (d a) (by positivity) (hspan a ha) i
      (fun l : ↥(M.later U m) => l.val^4)
      (fun l => (M.later_iff.mp l.property).2.1) hi
      (fun r => M.sample (x a) (d a) i.val r.val) (fun _ => rfl)
  · exact he i (by simp)
  · exact he j (by simp)
  · exact he t (by simp)
  · intro a ha b hb l
    exact congrFun (congrFun (hp a ha b hb i.val (by simp)) l.val)
      (M.later_iff.mp l.property).1

/-- A class calculated at position zero is unchanged by the choice
of origin for the same rounded samples. -/
theorem shift_class (a : α) (L : α → ℕ) (hL : L a = k) (first i : Fin k)
    (hfirst : first.val = 0) (l : ↥(M.early U)) :
    ((M.anchored x d U m first i a).1 l).2 = M.classes x d L U a l := by
  have hx : (M.sample (x a) (d a) i.val l.val).x (M.scale l.val) (MatrixLabel.offset i first) =
      (M.sample (x a) (d a) 0 l.val).x (M.scale l.val) 0 := by
    have h := M.shift (x a) (d a) l.val i first
    rw [hfirst] at h
    exact congrArg Prod.fst h
  change M.mark k l.val
    ((M.sample (x a) (d a) i.val l.val).x (M.scale l.val) (MatrixLabel.offset i first))
    ((M.sample (x a) (d a) i.val l.val).h (M.scale l.val)) = _
  unfold classes
  rw [hx, hL]
  rfl

#print axioms anchored_cost
#print axioms shift_class

end
end GeoLabel.Table

/-!
# The matrix budget for the full key

The finite matrix count supplies each early class and every letter
through m². At larger indices ordinary rounding fixes the letters
by any one of the prescriptions. This gives the required universal
three-position bound with a constant depending only on the dimension.
-/

namespace GeoLabel.Table

open MatrixLabel Finset Real

noncomputable section

variable {α σ γ : Type*} {m U k : ℕ} {P : α → Prop} [Fintype σ]
variable (M : Table σ γ) (x d L : α → ℕ)

theorem extract (first i : Fin k) (hf : first.val = 0)
    (hm : 1 ≤ m) (ho : M.Ordinary x d L m P) (hl : ∀ a, P a → L a = k)
    (hp : ∀ a, P a → ∀ b, P b → M.letters x d a i.val = M.letters x d b i.val)
    (a : α) (ha : P a) (b : α) (hb : P b)
    (he : M.anchored x d U m first i a = M.anchored x d U m first i b) :
    Schedule.matrixPart (M.letters x d) (M.classes x d L U) k a =
      Schedule.matrixPart (M.letters x d) (M.classes x d L U) k b := by
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  apply Prod.ext
  · funext z j hj
    by_cases hu : j^4 ≤ U
    · let r : ↥(M.early U) := ⟨j, M.early_iff.mpr ⟨hj,hu⟩⟩
      exact (M.shift (x a) (d a) j i z).symm.trans
        ((congrFun (congrArg Prod.fst (congrFun he₁ r)) z).trans (M.shift (x b) (d b) j i z))
    by_cases hv : j^4 ≤ m^2
    · let r : ↥(M.later U m) := ⟨j, M.later_iff.mpr ⟨hj,lt_of_not_ge hu,hv⟩⟩
      exact (M.shift (x a) (d a) j i z).symm.trans
        ((congrFun (congrFun he₂ r) z).trans (M.shift (x b) (d b) j i z))
    have ht : (m:ℝ)^(1.001:ℝ) < ((j^4:ℕ):ℝ) :=
      lt_of_not_ge (fun h => hv (visible_sq hm h))
    have hc (a) (ha : P a) : M.value (x a) (d a) z.val j = M.value (x a) (d a) i.val j :=
      M.value_of_rounding (ho a ha j hj ht z.val (by rw [hl a ha]; exact z.isLt)
        i.val (by rw [hl a ha]; exact i.isLt))
    exact (hc a ha).trans ((congrFun (congrFun (hp a ha b hb) j) hj).trans (hc b hb).symm)
  · funext r
    exact (M.shift_class (m:=m) x d a L (hl a ha) first i hf r).symm.trans
      ((congrArg Prod.snd (congrFun he₁ r)).trans
        (M.shift_class (m:=m) x d b L (hl b hb) first i hf r))

def constant (s : ℕ) := Classical.choose (aggregate_price s)

def exponent (U : ℕ) := constant (Fintype.card σ) * (Fintype.card ↥(M.early U) + 1)

def rate (s : ℕ) := 3 * (constant s : ℝ)

theorem rate_nonneg (s : ℕ) : 0 ≤ rate s := by
  unfold rate
  positivity

theorem exponent_bound (hm : 1 ≤ m) (hU : U ≤ 2*m) :
    (M.exponent U:ℝ) ≤ rate (Fintype.card σ) * (m:ℝ)^(0.25:ℝ) := by
  have h := one_le_rpow (by exact_mod_cast hm : 1 ≤ (m:ℝ)) (by norm_num : (0:ℝ) ≤ 0.25)
  have h' : (Fintype.card ↥(M.early U):ℝ) + 1 ≤ 3 * (m:ℝ)^(0.25:ℝ) :=
    by linarith only [h, M.early_card hU]
  unfold exponent rate
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h'
    (Nat.cast_nonneg (α:=ℝ) (constant (Fintype.card σ)))]

theorem budget (hm : 2 ≤ m) (ho : M.Ordinary x d L m P)
    (hspan : ∀ a, P a → ((L a:ℝ)-1)*d a < (2:ℝ)^U) :
    MatrixBudget P L (M.letters x d) (M.classes x d L U) m (M.exponent U) := by
  intro Q hQ s hlen hl hp
  have := s.ab
  have := s.bc
  have := s.cd
  have := s.last
  let first : Fin s.len := ⟨0,by omega⟩
  let i : Fin s.len := ⟨s.a,by omega⟩
  let j : Fin s.len := ⟨s.b,by omega⟩
  let t : Fin s.len := ⟨s.c,by omega⟩
  have hv (a) (ha : Q a) : ((s.len:ℝ)-1)*d a < (2:ℝ)^U := by
    rw [← hl a ha]
    exact hspan a (hQ a ha)
  have h₁ := M.anchored_cost x d m first i j t s.ab s.bc hv hp
  have h₂ : M.price s.len U m ≤ m^(M.exponent U) :=
    Classical.choose_spec (aggregate_price (Fintype.card σ)) hm hlen le_rfl (M.later_card U m)
  apply (h₁.bound h₂).determines
  exact M.extract x d L first i rfl (by omega) (fun a ha => ho a (hQ a ha)) hl
    (fun a ha b hb => hp a ha b hb s.a (by simp))

#print axioms extract
#print axioms exponent_bound
#print axioms budget

end
end GeoLabel.Table
