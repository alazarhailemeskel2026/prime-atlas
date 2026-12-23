import MarkerRealMatrix
import MarkerRealGeometry
import MarkerRealRates
import RealizedLabelsSlow
import LocalDeletionSection

/-!
# The ordinary slow word and its matrix class

Projecting a single prescribed slow letter supplies both anchors.
The geometric and matrix covers together determine the entire slow
word and its canonical class. This works also on a word longer than
the reported internal segment. Above the span cutoff all potential
matrix variation is confined to one index.
-/

set_option autoImplicit false
open Finset Real GeoLabel MatrixLabel
open scoped Classical
noncomputable section
namespace MarkerReal

variable {α σ γ : Type} [Fintype σ] {P : α → Prop} {m T k U : ℕ} {c u : ℝ}
  {M : GeoLabel.Table σ γ} {S : GeoLabel.Schedule} {r : ForcedWord.Config}
  (x d : α → ℕ)

def Request.level (R : Request) (m : ℕ) :=
  match R with
  | .high u => u
  | _ => visible m

def cost (M : GeoLabel.Table σ γ) (U m : ℕ) (R : Request) :=
  matrixRate (Fintype.card σ) m (M.early U).card (bill M U R) +
    geometricRate m (R.level m)

def combined (S : GeoLabel.Schedule) (M : GeoLabel.Table σ γ)
    (T U k : ℕ) (x d : α → ℕ) (a : α) :=
  ((fun z : Fin k => RealizedLabels.slow S M (x a + z.val*d a)),encode M T U k (x a) (d a))

theorem combined_bits (h : Calibrated M c) (hr : RealizedLabels.Retained r S M)
    (hm : 16 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2) (hcov : Covers m)
    (ho : ∀ a, P a → r.ordinary m (x a) (d a) k)
    (hspan : ∀ a, P a → ((k:ℝ)-1)*d a < (2:ℝ)^U)
    (R : Request) (z i j : Fin k) (hij : i < j) (hl : 1 ≤ R.level m)
    (hz : Constant P (fun a => RealizedLabels.slow S M (x a + z.val*d a)))
    (ha : Accounted M x d P T U R z i j)
    (he : Repeats (fun a => x a) (fun a => d a) P m S.geo (R.level m) i j) :
    Bits P (combined S M T U k x d) (cost M U m R) := by
  have hh (a) (ha : P a) (b) (hb : P b) :=
    (RealizedLabels.slow_at S M x d a z.val).symm.trans
      ((hz a ha b hb).trans (RealizedLabels.slow_at S M x d b z.val))
  have hs (l : ℕ) (hl : M.first ≤ l) : ScaleOK (M.scale l) :=
    ⟨(h.regular l hl).prime,(h.regular l hl).P_high,(h.regular l hl).F_low⟩
  have h₁ := matrix_bits M x d h.rank hs (by omega : 2 ≤ m) hk ht
    (hr.table_ordinary x d (fun _ => k) ho) hspan R z i j hij
    (fun a ha b hb => congrArg Prod.fst (hh a ha b hb)) ha
  have h₂ := extra_bits S x d hm (hk.trans ht) hcov hl (hr.ordinary x d ho)
    z i j hij.ne (fun a ha b hb => congrArg Prod.snd (hh a ha b hb)) he
  unfold cost
  apply (h₁.pair h₂).determines
  intro a _ b _ h'
  obtain ⟨hm',hg⟩ := Prod.mk.inj h'
  have hm₁ := congrArg Prod.fst hm'
  have hm₂ := congrArg Prod.snd hm'
  refine Prod.ext ?_ hm₂
  funext t
  change RealizedLabels.slow S M (x a + t.val*d a) =
    RealizedLabels.slow S M (x b + t.val*d b)
  rw [RealizedLabels.slow_at S M x d a,RealizedLabels.slow_at S M x d b]
  exact Prod.ext (congrFun hm₁ t) (congrFun hg t)

theorem full_level (hm : 1 ≤ m) : 1 ≤ visible m :=
  one_le_rpow (by exact_mod_cast hm) (by norm_num)

theorem cost_eq (M : GeoLabel.Table σ γ) (m U : ℕ) (R : Request) :
    metadata m + cost M U m R = bill M U R +
      overhead (Fintype.card σ) m (M.early U).card + meshConstant * (R.level m)^(0.971:ℝ) := by
  unfold cost matrixRate overhead geometricRate tailRate
  ring

theorem anchored_raw (h : Calibrated M c) (hr : RealizedLabels.Retained r S M)
    (hm : 16 ≤ m) (hk : k ≤ m^2) (h2 : 2 ≤ k) (hcov : Covers m)
    (ho : ∀ a, P a → r.ordinary m (x a) (d a) k)
    (hspan : ∀ a, P a → ((k:ℝ)-1)*d a < (2:ℝ)^U)
    (z : Fin k) (hz : Constant P (fun a => RealizedLabels.slow S M (x a + z.val*d a))) :
    Bits P (fun a (t : Fin k) => RealizedLabels.slow S M (x a + t.val*d a))
      (cost M U m .one) := by
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have h₁ := combined_bits x d h hr hm hk le_rfl hcov ho hspan .one z i j
    (show i.val < j.val by exact Nat.zero_lt_succ 0) (full_level (by omega)) hz (fun _ _ => trivial)
    (fun _ _ _ _ hl hh => (not_lt_of_ge hh hl).elim)
  exact h₁.determines (fun _ _ _ _ he => congrArg Prod.fst he)

#print axioms combined_bits
#print axioms anchored_raw

end MarkerReal
end

/-!
# A common subleading error for all four ordinary requests

The geometric exponent is 0.971 × 1.001 < 0.972, and the principal
sum and all polynomial factors fit inside the same exponent. The
common error is little-oh of m^0.975. On a repeated fine projection,
using the actual threshold m^0.8 in the low-cell term gives the
stronger uniform segment bound.
-/

set_option autoImplicit false
open Finset Real GeoLabel MatrixLabel Filter Asymptotics LocalDeletion.Marker.Data
open scoped Classical Topology
noncomputable section
namespace MarkerReal

def normalConstant (s : ℕ) :=
  102/100 * topError s + feeConstant s + meshConstant

def error (s m : ℕ) := normalConstant s * (m:ℝ)^(0.972:ℝ)

theorem normal_pos (s : ℕ) : 0 < normalConstant s := by
  have h1 := topError_pos s
  have h2 := fee_pos s
  have h3 := mesh_pos
  unfold normalConstant
  positivity

theorem error_nonneg (s m : ℕ) : 0 ≤ error s m :=
  mul_nonneg (normal_pos s).le (rpow_nonneg (Nat.cast_nonneg _) _)

theorem error_little (s : ℕ) : error s =o[atTop] (fun m : ℕ => remTerm m) := by
  apply IsLittleO.of_bound
  intro ε hε
  have hv := LocalDeletion.Marker.Scale.dominate
    (by norm_num : (0.972:ℝ) < 975/1000) (normalConstant s) hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hv] with m hm
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (error_nonneg s m),
    abs_of_nonneg (show 0 ≤ remTerm m from rpow_nonneg (Nat.cast_nonneg _) _)]
  exact hm

theorem error_small (s : ℕ) : ∀ᶠ m : ℕ in atTop, error s m ≤ (m:ℝ) := by
  have hv := LocalDeletion.Marker.Scale.dominate
    (by norm_num : (0.972:ℝ) < 1) (normalConstant s) zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hv] with m hm
  rwa [rpow_one,one_mul] at hm

variable {σ γ : Type} [Fintype σ] {M : GeoLabel.Table σ γ}
  {m U : ℕ} {c a t u : ℝ} {R : Request}

theorem cost_covered (hm : 1 ≤ m) (hU : Window m U) (ha : 3/4 ≤ a)
    (h₁ : bill M U R ≤ t + 102/100 * topError (Fintype.card σ) * (m:ℝ)^(3/4:ℝ))
    (h₂ : (R.level m)^(0.971:ℝ) ≤ (m:ℝ)^a) :
    metadata m + cost M U m R ≤ t + normalConstant (Fintype.card σ)*(m:ℝ)^a := by
  have hn := M.early_card hU.high
  rw [Fintype.card_coe] at hn
  have h3 := overhead_bound (Fintype.card σ) hm hn
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have he := topError_pos (Fintype.card σ)
  have hv := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h1 ha)
    (by positivity : 0 ≤ 102/100 * topError (Fintype.card σ))
  have hw := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h1
    (show (0.30:ℝ) ≤ a by linarith only [ha])) (fee_pos (Fintype.card σ)).le
  rw [cost_eq,normalConstant]
  linarith only [h₁,h3,hv,hw,mul_le_mul_of_nonneg_left h₂ mesh_pos.le]

theorem visible_charge (hm : 1 ≤ m) :
    (visible m)^(0.971:ℝ) ≤ (m:ℝ)^(0.972:ℝ) := by
  rw [visible,← rpow_mul (Nat.cast_nonneg _)]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by norm_num)

theorem one_cost (h : Calibrated M c) (hm : 1 ≤ m) (hU : Window m U) :
    metadata m + cost M U m .one ≤ 102/100*c*m + error (Fintype.card σ) m := by
  refine cost_covered (M:=M) (R:=.one) hm hU (by norm_num : (3/4:ℝ) ≤ 0.972) ?_ (visible_charge hm)
  linarith only [h.bill_one hm hU]

theorem two_cost (h : Calibrated M c) (hm : 1 ≤ m) (hU : Window m U) :
    metadata m + cost M U m .two ≤ 2/100*c*m + error (Fintype.card σ) m := by
  refine cost_covered (M:=M) (R:=.two) hm hU (by norm_num : (3/4:ℝ) ≤ 0.972) ?_ (visible_charge hm)
  have he := mul_nonneg (topError_pos (Fintype.card σ)).le
    (by positivity : 0 ≤ (m:ℝ)^(3/4:ℝ))
  linarith only [he,h.bill_two hm hU]

theorem fixed_cost (M : GeoLabel.Table σ γ) (hm : 1 ≤ m) (hU : Window m U) (f : Code) :
    metadata m + cost M U m (.fixed f) ≤ bill M U (.fixed f) + error (Fintype.card σ) m := by
  refine cost_covered (M:=M) (R:=(.fixed f)) hm hU (by norm_num : (3/4:ℝ) ≤ 0.972) ?_ (visible_charge hm)
  have he := topError_pos (Fintype.card σ)
  exact le_add_of_nonneg_right (by positivity)

theorem high_cost (h : Calibrated M c) (hm : 1 ≤ m) (hU : Window m U)
    (hu : 1 ≤ u) (hu' : u ≤ m) (ha : 3/4 ≤ a)
    (hpow : u^(0.971:ℝ) ≤ (m:ℝ)^a) :
    metadata m + cost M U m (.high u) ≤
      102/100*c*u + normalConstant (Fintype.card σ)*(m:ℝ)^a := by
  refine cost_covered (M:=M) (R:=(.high u)) hm hU ha ?_ hpow
  have ht := mul_le_mul_of_nonneg_left (rpow_le_rpow (zero_le_one.trans hu) hu'
    (by norm_num : (0:ℝ) ≤ 3/4)) (topError_pos (Fintype.card σ)).le
  linarith only [h.bill_high U hu,ht]

theorem repeated_cost (h : Calibrated M c) (hm : 1 ≤ m) (hU : Window m U)
    (hu : 1 ≤ u) (hu' : u ≤ m) :
    metadata m + cost M U m (.high u) ≤
      102/100*c*u + error (Fintype.card σ) m := by
  apply high_cost h hm hU hu hu' (by norm_num : (3/4:ℝ) ≤ 0.972)
  exact (rpow_le_rpow (zero_le_one.trans hu) hu' (by norm_num : (0:ℝ) ≤ 0.971)).trans
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by norm_num))

theorem segment_range (hm : 1 ≤ m) : 1 ≤ segment m ∧ segment m ≤ (m:ℝ) := by
  have hh : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  exact ⟨one_le_rpow hh (by norm_num), (rpow_le_rpow_of_exponent_le hh
    (by norm_num : (8/10:ℝ) ≤ 1)).trans_eq (rpow_one _)⟩

theorem segment_cost (h : Calibrated M c) (hm : 1 ≤ m) (hU : Window m U) :
    metadata m + cost M U m (.high (segment m)) ≤
      (2 + normalConstant (Fintype.card σ))*segment m := by
  obtain ⟨ha,hb⟩ := segment_range hm
  have hw : (segment m)^(0.971:ℝ) ≤ segment m :=
    (rpow_le_rpow_of_exponent_le ha (by norm_num : (0.971:ℝ) ≤ 1)).trans_eq (rpow_one _)
  apply (high_cost h hm hU ha hb (by norm_num : (3/4:ℝ) ≤ 8/10) hw).trans
  rw [add_mul (2:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [h.small])
    (zero_le_one.trans ha)) le_rfl

structure Ready (s shift m : ℕ) : Prop where
  large : 16 ≤ m
  cover : Covers m
  edge : Window m (ForcedWord.edge shift m)
  error : MarkerReal.error s m ≤ (m:ℝ)

theorem eventually_ready (s shift : ℕ) : ∀ᶠ m : ℕ in atTop, Ready s shift m := by
  filter_upwards [eventually_ge_atTop (202^4 : ℕ),eventually_ge_atTop (shift^4),
    eventually_covers,error_small s] with m ha hb hc hd
  exact ⟨by omega,hc,Window.edge ha hb,hd⟩

theorem one_anchor {α : Type} {P : α → Prop} (x d : α → ℕ)
    {r : ForcedWord.Config} {S : GeoLabel.Schedule} {k : ℕ}
    (h : Calibrated M c) (hr : RealizedLabels.Retained r S M)
    (hm : Ready (Fintype.card σ) r.shift m)
    (hk : k ≤ m^2) (h2 : 2 ≤ k)
    (ho : ∀ a, P a → r.ordinary m (x a) (d a) k)
    (hspan : ∀ a, P a → ((k:ℝ)-1)*d a < (2:ℝ)^r.U m)
    (z : Fin k) (hz : Constant P (fun a => RealizedLabels.slow S M (x a + z.val*d a))) :
    Bits P (fun a (t : Fin k) => RealizedLabels.slow S M (x a + t.val*d a)) (9*m) := by
  have h1 : 1 ≤ m := (by decide : 1 ≤ 16).trans hm.large
  apply (anchored_raw x d h hr hm.large hk h2 hm.cover ho hspan z hz).bound
  have hu : Window m (r.U m) := hm.edge
  linarith only [one_cost h h1 hu, metadata_nonneg h1, hm.error,
    mul_le_mul_of_nonneg_right h.small (Nat.cast_nonneg (α:=ℝ) m),
    Nat.cast_nonneg (α:=ℝ) m]

#print axioms one_anchor
#print axioms error_little
#print axioms one_cost
#print axioms two_cost
#print axioms fixed_cost
#print axioms segment_cost
#print axioms repeated_cost

end MarkerReal
end