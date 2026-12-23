import MarkerRealModes
import MarkerRealCodes
import MatrixLabelRates

/-!
# Conditional covers for all four early matrix requests

Each sample is recentered at the prescribed anchor, with the class still
evaluated at the original first site. The marked case uses the one-site
bound at small Q and the marked slope saving at larger Q. Both branches retain
only 91/100 of s log₂ Q plus the common polynomial overhead.
-/

set_option autoImplicit false
open Finset Real GeoLabel MatrixLabel
open scoped Classical
noncomputable section
namespace MarkerReal

variable {s k T m : ℕ} {α β σ : Type} {P : α → Prop} {f : α → β}

structure ScaleOK (S : MatrixLabel.Scale) : Prop where
  prime : Nat.Prime S.Q
  root : S.Q < (S.P+1)^4
  hundredth : S.F^100 ≤ S.Q

namespace Charge

private theorem sharp_power (S : MatrixLabel.Scale) (s : ℕ) (hm : 2 ≤ m) {n : ℕ}
    (h : Cost P f n) (hp : n ^ 200 ≤ (m ^ exponent s)^200 * (S.Q^s)^182) :
    Bits P f (rate s m + 91/100 * Q s S) := by
  refine ⟨n,h,?_⟩
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (n := 200) (by decide)).mp
  have hq : ((n:ℝ))^200 ≤ (((m^exponent s:ℕ):ℝ))^200 * (((S.Q^s:ℕ):ℝ))^182 := by
    exact_mod_cast hp
  rw [meq s hm,qeq] at hq
  rw [rpow_add (by norm_num : (0:ℝ)<2), mul_pow,
    ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) (91/100 * Q s S),
    show 91/100 * Q s S * ((200:ℕ):ℝ) = Q s S * ((182:ℕ):ℝ) by push_cast; ring,
    rpow_mul_natCast (by norm_num)]
  exact hq

theorem large_sharp (S : MatrixLabel.Scale) (hS : ScaleOK S)
    (hs : 2 ≤ s) (hT : 0 < T) (hm : 2 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2)
    (h : Cost P f (price S s k T (markedPrice S s T))) :
    Bits P f (rate s m + 91/100 * Q s S) := by
  have hb : fee s k T * markedOverhead s T ≤ bundle s k T := by
    unfold bundle markedOverhead
    omega
  apply sharp_power S s hm h
  rw [price_eq,mul_pow]
  apply (Nat.mul_le_mul_left _ (marked_record_power S hs hT hS.root hS.hundredth)).trans
  rw [← mul_assoc,← mul_pow,← pow_mul S.Q,mul_comm 182 s,pow_mul S.Q s 182]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hb.trans (basic s hm hk ht)) 200)

theorem small_sharp (S : MatrixLabel.Scale) (s : ℕ) (hm : 2 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2)
    (hF : S.F^100 ≤ S.Q) (hQ : S.Q ≤ m^100)
    (h : Cost P f (price S s k T (S.Q^s))) :
    Bits P f (rate s m + 91/100 * Q s S) := by
  have hu : (S.F^2)^200 ≤ S.Q^4 := by
    rw [← pow_mul,show 2*200 = 100*4 by rfl,pow_mul]
    exact Nat.pow_le_pow_left hF 4
  have hv : (S.Q^s * (S.F^2)^s)^200 ≤ ((m^100)^s)^200 * (S.Q^s)^182 := by
    rw [mul_pow,pow_right_comm (S.F^2) s 200]
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu s)).trans
    rw [pow_right_comm S.Q 4 s, ← pow_add,
      show 200+4=22+182 by rfl, pow_add (S.Q^s) 22 182]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.pow_le_pow_left hQ s) 22).trans
      (Nat.pow_le_pow_right (by positivity) (by decide : 22 ≤ 200)))
  have hb : fee s k T ≤ bundle s k T := by unfold bundle; omega
  apply sharp_power S s hm h
  rw [price_eq,mul_pow]
  apply (Nat.mul_le_mul_left _ hv).trans
  rw [← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ hb).trans
    (bundle_le s hm hk ht)) 200)

theorem large (S : MatrixLabel.Scale) (hS : ScaleOK S)
    (hs : 2 ≤ s) (hT : 0 < T) (hm : 2 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2)
    (h : Cost P f (price S s k T (markedPrice S s T))) :
    Bits P f (rate s m + Q s S) := by
  exact (large_sharp S hS hs hT hm hk ht h).bound (by linarith only [Q_nonneg s S])

end Charge

def Mode.sharp (q : Mode) (s : ℕ) (S : MatrixLabel.Scale) : ℝ :=
  match q with
  | .marked => 91/100 * Charge.Q s S
  | .free => Mode.free.charge s S
  | .pair => Mode.pair.charge s S
  | .same => Mode.same.charge s S

theorem Mode.sharp_le (q : Mode) (s : ℕ) (S : MatrixLabel.Scale) :
    q.sharp s S ≤ q.charge s S := by
  cases q with
  | free => exact le_rfl
  | pair => exact le_rfl
  | same => exact le_rfl
  | marked =>
    change 91/100 * Charge.Q s S ≤ Charge.Q s S
    linarith only [Charge.Q_nonneg s S]

variable [Fintype σ]

theorem early_sharp (S : MatrixLabel.Scale) (hS : ScaleOK S)
    (hs : 2 ≤ Fintype.card σ) (hm : 2 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2)
    (q : Mode) (A : α → Sample σ) (first z i j : Fin k) (hf : first.val = 0) (hij : i < j)
    (hv : ∀ a, P a → (A a).Valid)
    (hz : Constant P (fun a => (A a).letter S (MatrixLabel.offset z z)))
    (hc : q.Requires P (fun a r => (A a).letter S (MatrixLabel.offset z r))
      (fun a => readFlag S T k ((A a).x S (MatrixLabel.offset z first)) ((A a).h S)) z i j) :
    Bits P (fun a => (A a).record S (MatrixLabel.offset z) first (readFlag S T k))
      (Charge.rate (Fintype.card σ) m + q.sharp (Fintype.card σ) S) := by
  by_cases hp : ∃ a, P a
  swap
  · exact bits_empty hp _ _
  obtain ⟨b,hb⟩ := hp
  let W (M : Sample σ) := ∃ a, P a ∧ A a = M
  let r := j.val - i.val
  have hgap : MatrixLabel.offset z j = MatrixLabel.offset z i + r := by unfold MatrixLabel.offset r; omega
  have hv' : ∀ M, W M → M.Valid := by rintro _ ⟨a,h,rfl⟩; exact hv a h
  have hr : 0 < r := by unfold r; omega
  have hr' : r ≤ T := by unfold r; omega
  have hJ (l : Fin k) : |MatrixLabel.offset z l| ≤ (T:ℤ) := (offset_bound z l).trans (by exact_mod_cast hk)
  have h0 (a) (ha : P a) : (A a).letter S 0 = (A b).letter S 0 := by
    simpa only [offset_self] using hz a ha b hb
  have hx : ∀ M, W M → M.x S 0 = (A b).x S 0 := by
    rintro _ ⟨a,h,rfl⟩
    exact congrArg Prod.fst (h0 a h)
  have hy : ∀ M, W M → M.z S 0 = (A b).z S 0 := by
    rintro _ ⟨a,h,rfl⟩
    exact congrArg (fun t : Letter σ => t.2.1) (h0 a h)
  have plain := Sample.one_record S (MatrixLabel.offset z) first (readFlag S T k) hJ hv' _ _ hx hy
  rw [Fintype.card_fin] at plain
  have hW (a) (ha : P a) : W (A a) := ⟨a,ha,rfl⟩
  cases q with
  | free => exact Charge.one S _ hm hk ht (plain.precomp A hW)
  | pair =>
    have hd : ∀ M, W M → ∀ l, M.x S (MatrixLabel.offset z j) l - M.x S (MatrixLabel.offset z i) l =
        (A b).x S (MatrixLabel.offset z j) l - (A b).x S (MatrixLabel.offset z i) l := by
      rintro _ ⟨a,h,rfl⟩ l
      have h₁ : (A a).x S (MatrixLabel.offset z i) = (A b).x S (MatrixLabel.offset z i) :=
        congrArg Prod.fst (hc.1 a h b hb)
      have h₂ : (A a).x S (MatrixLabel.offset z j) = (A b).x S (MatrixLabel.offset z j) :=
        congrArg Prod.fst (hc.2 a h b hb)
      rw [h₁,h₂]
    have h := Sample.two_record S (MatrixLabel.offset z) first (readFlag S T k) hJ hv' _ _ hx hy
      i j hr hr' hgap (fun l => (A b).x S (MatrixLabel.offset z j) l - (A b).x S (MatrixLabel.offset z i) l) hd
    rw [Fintype.card_fin] at h
    exact Charge.pair S _ hm hk ht (h.precomp A hW)
  | same =>
    have he : ∀ M, W M → M.x S (MatrixLabel.offset z i) = M.x S (MatrixLabel.offset z j) ∧
        M.z S (MatrixLabel.offset z i) = M.z S (MatrixLabel.offset z j) := by
      rintro _ ⟨a,h,rfl⟩
      exact ⟨congrArg Prod.fst (hc a h),congrArg (fun t : Letter σ => t.2.1) (hc a h)⟩
    have h := Sample.repeat_record S (MatrixLabel.offset z) first (readFlag S T k) hJ hv' _ _ hx hy
      i j hr hr' hgap he
    rw [Fintype.card_fin] at h
    rw [Mode.sharp,Mode.charge,add_zero]
    exact Charge.cheap _ hm hk ht (h.precomp A hW)
  | marked =>
    by_cases hQ : S.Q ≤ m^100
    · exact Charge.small_sharp S _ hm hk ht hS.hundredth hQ (plain.precomp A hW)
    have h₁ : ∀ M, W M → S.mark T k (M.x S (MatrixLabel.offset z first)) (M.h S) ≠ none := by
      rintro _ ⟨a,h,rfl⟩ hM
      exact (hc a h).1 (congrArg forgetFin hM)
    have h₂ : ∀ M, W M → S.mark T k (M.x S (MatrixLabel.offset z first)) (M.h S) ≠ some (some z) := by
      rintro _ ⟨a,h,rfl⟩ hM
      exact (hc a h).2 (congrArg forgetFin hM)
    have hbig := (large_scale S hm ht hS.hundredth (lt_of_not_ge hQ)).1
    have h := Sample.marked_record S hS.prime hbig hk z first hf hv' _ _ hx hy h₁ h₂
    refine (Charge.large_sharp S hS hs (by omega) hm hk ht (h.precomp A hW)).determines ?_
    intro a _ c _ he
    exact congrArg (fun t : (Fin k → Letter σ) × MatrixLabel.Class k =>
      (t.1,forgetFin t.2)) he

theorem early_at (S : MatrixLabel.Scale) (hS : ScaleOK S)
    (hs : 2 ≤ Fintype.card σ) (hm : 2 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2)
    (q : Mode) (A : α → Sample σ) (first z i j : Fin k) (hf : first.val = 0) (hij : i < j)
    (hv : ∀ a, P a → (A a).Valid)
    (hz : Constant P (fun a => (A a).letter S (MatrixLabel.offset z z)))
    (hc : q.Requires P (fun a r => (A a).letter S (MatrixLabel.offset z r))
      (fun a => readFlag S T k ((A a).x S (MatrixLabel.offset z first)) ((A a).h S)) z i j) :
    Bits P (fun a => (A a).record S (MatrixLabel.offset z) first (readFlag S T k))
      (Charge.rate (Fintype.card σ) m + q.charge (Fintype.card σ) S) := by
  exact (early_sharp S hS hs hm hk ht q A first z i j hf hij hv hz hc).bound
    (add_le_add le_rfl (q.sharp_le _ _))

#print axioms Charge.large_sharp
#print axioms Charge.small_sharp
#print axioms early_sharp
#print axioms early_at

variable {γ : Type} (M : GeoLabel.Table σ γ)

def sharpBill (U : ℕ) (R : Request) : ℝ :=
  ∑ j ∈ M.early U, (R.rule j).sharp (Fintype.card σ) (M.scale j)

theorem sharpBill_le (U : ℕ) (R : Request) : sharpBill M U R ≤ bill M U R :=
  sum_le_sum fun _ _ => Mode.sharp_le _ _ _

#print axioms sharpBill_le

end MarkerReal
end
