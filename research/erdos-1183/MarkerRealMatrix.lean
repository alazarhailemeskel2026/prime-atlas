import MatrixLabelRecordBits
import MarkerRealCodes
import MarkerRealOverhead
import GeoLabelMatrixBudget

/-!
# Reassembling the entire matrix record

Every early scale uses its assigned local rule. All scales above
U are counted together by the unique-crossing argument. Above m² the
anchor itself determines the ordinary tail. The final code is extended
by none, so the observation type is independent of the scale.
-/

set_option autoImplicit false
open Finset Real GeoLabel MatrixLabel
open scoped Classical
noncomputable section
namespace MarkerReal

variable {α σ γ : Type} [Fintype σ] {P : α → Prop} {m T k U : ℕ}
  (M : GeoLabel.Table σ γ) (x d : α → ℕ)

def matrixRate (s m n : ℕ) (q : ℝ) :=
  ((n:ℝ)*Charge.rate s m + q) + futureRate s m

def Accounted (P : α → Prop) (T U : ℕ) (R : Request) (z i j : Fin k) : Prop :=
  ∀ l ∈ M.early U, (R.rule l).Requires P
    (fun a r => M.value (x a) (d a) r.val l)
    (fun a => encode M T U k (x a) (d a) l) z i j

def matrix (T U k : ℕ) (a : α) :=
  ((fun r : Fin k => M.letters x d a r.val),encode M T U k (x a) (d a))

theorem early_sharp_bits (hs : 2 ≤ Fintype.card σ)
    (hS : ∀ l ≥ M.first, ScaleOK (M.scale l))
    (hm : 2 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2) (R : Request)
    (first z i j : Fin k) (hf : first.val = 0) (hij : i < j)
    (hz : Constant P (fun a => M.letters x d a z.val))
    (hc : Accounted M x d P T U R z i j) :
    Bits P (fun a => ((normalized M T).anchored x d U m first z a).1)
      (((M.early U).card:ℝ)*Charge.rate (Fintype.card σ) m + sharpBill M U R) := by
  let A := M.early U
  let fee (j : ℕ) := Charge.rate (Fintype.card σ) m +
    (R.rule j).sharp (Fintype.card σ) (M.scale j)
  have he : ∑ r : ↥A, fee r.val =
      ((M.early U).card:ℝ)*Charge.rate (Fintype.card σ) m + sharpBill M U R := by
    rw [sum_coe_sort A fee, sharpBill]
    unfold fee
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [← he]
  apply Bits.product (u:=fun r : ↥A => fee r.val)
  intro r
  have hl := (M.early_iff.mp r.property).1
  let B (a : α) := M.sample (x a) (d a) z.val r.val
  change Bits P (fun a => (B a).record (M.scale r.val) (MatrixLabel.offset z) first
    (readFlag (M.scale r.val) T k)) (Charge.rate (Fintype.card σ) m +
      (R.rule r.val).sharp (Fintype.card σ) (M.scale r.val))
  apply early_sharp (M.scale r.val) (hS _ hl) hs hm hk ht (R.rule r.val) B
    first z i j hf hij (fun _ _ => M.valid _ _ _ _)
  · intro a ha b hb
    dsimp only [B]
    rw [M.shift,M.shift]
    exact congrFun (congrFun (hz a ha b hb) r.val) hl
  · apply Mode.transfer _ (hc r.val r.property)
    · intro a _ l
      exact (M.shift (x a) (d a) r.val z l).symm
    · intro a _
      exact (encode_eq_classes M x d T U k a r).trans
        ((normalized M T).shift_class (m:=m) x d a (fun _ => k) rfl first z hf r).symm

theorem early_bits (hs : 2 ≤ Fintype.card σ)
    (hS : ∀ l ≥ M.first, ScaleOK (M.scale l))
    (hm : 2 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2) (R : Request)
    (first z i j : Fin k) (hf : first.val = 0) (hij : i < j)
    (hz : Constant P (fun a => M.letters x d a z.val))
    (hc : Accounted M x d P T U R z i j) :
    Bits P (fun a => ((normalized M T).anchored x d U m first z a).1)
      (((M.early U).card:ℝ)*Charge.rate (Fintype.card σ) m + bill M U R) := by
  exact (early_sharp_bits M x d hs hS hm hk ht R first z i j hf hij hz hc).bound
    (add_le_add le_rfl (sharpBill_le M U R))

theorem later_bits (hm : 2 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2)
    (first z : Fin k) (hspan : ∀ a, P a → ((k:ℝ)-1)*d a < (2:ℝ)^U)
    (hz : Constant P (fun a => M.letters x d a z.val)) :
    Bits P (fun a => ((normalized M T).anchored x d U m first z a).2)
      (futureRate (Fintype.card σ) m) := by
  by_cases hp : ∃ a, P a
  swap
  · exact bits_empty hp _ _
  obtain ⟨b,hb⟩ := hp
  let J := M.later U m
  let L (r : ↥J) := r.val^4
  let B (a : α) (r : ↥J) := M.sample (x a) (d a) z.val r.val
  have hi : Function.Injective L :=
    fun _ _ h => Subtype.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) h)
  have hh (a) (ha : P a) : Future (MatrixLabel.offset z) (B a) :=
    actual_future (x a) (d a) (by positivity) (hspan a ha) z L
      (fun l => (M.later_iff.mp l.property).2.1) hi _ (fun _ => rfl)
  have hw (a) (ha : P a) (r : ↥J) :
      (B a r).letter (M.scale r.val) 0 = (B b r).letter (M.scale r.val) 0 :=
    congrFun (congrFun (hz a ha b hb) r.val) (M.later_iff.mp r.property).1
  have hc := future_cover (fun r : ↥J => M.scale r.val) (MatrixLabel.offset z) B
    (fun _ _ _ => M.valid _ _ _ _) hh (fun r => (B b r).letter (M.scale r.val) 0) hw
  rw [Fintype.card_fin] at hc
  exact Bits.of_power (show 1 ≤ m by omega)
    (hc.bound (future_poly _ hm hk ht (M.later_card U m)))

theorem matrix_sharp_bits (hs : 2 ≤ Fintype.card σ)
    (hS : ∀ l ≥ M.first, ScaleOK (M.scale l))
    (hm : 2 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2)
    (ho : M.Ordinary x d (fun _ => k) m P)
    (hspan : ∀ a, P a → ((k:ℝ)-1)*d a < (2:ℝ)^U)
    (R : Request) (z i j : Fin k) (hij : i < j)
    (hz : Constant P (fun a => M.letters x d a z.val))
    (hc : Accounted M x d P T U R z i j) :
    Bits P (matrix M x d T U k)
      (matrixRate (Fintype.card σ) m (M.early U).card (sharpBill M U R)) := by
  let first : Fin k := ⟨0,by omega⟩
  have h₁ := early_sharp_bits M x d hs hS hm hk ht R first z i j rfl hij hz hc
  have h₂ := later_bits M x d hm hk ht first z hspan hz
  unfold matrixRate
  apply (h₁.pair h₂).determines
  intro a ha b hb he
  have hh := (normalized M T).extract x d (fun _ => k) (U:=U) first z rfl
    (show 1 ≤ m by omega) ho (fun _ _ => rfl) hz a ha b hb he
  have hu := congrArg Prod.fst hh
  have hv := congrArg Prod.snd hh
  exact Prod.ext hu (encode_of_classes M x d (T:=T) (U:=U) (k:=k) (a:=a) (b:=b) hv)

theorem matrix_bits (hs : 2 ≤ Fintype.card σ)
    (hS : ∀ l ≥ M.first, ScaleOK (M.scale l))
    (hm : 2 ≤ m) (hk : k ≤ T) (ht : T ≤ m^2)
    (ho : M.Ordinary x d (fun _ => k) m P)
    (hspan : ∀ a, P a → ((k:ℝ)-1)*d a < (2:ℝ)^U)
    (R : Request) (z i j : Fin k) (hij : i < j)
    (hz : Constant P (fun a => M.letters x d a z.val))
    (hc : Accounted M x d P T U R z i j) :
    Bits P (matrix M x d T U k)
      (matrixRate (Fintype.card σ) m (M.early U).card (bill M U R)) := by
  exact (matrix_sharp_bits M x d hs hS hm hk ht ho hspan R z i j hij hz hc).bound
    (add_le_add (add_le_add le_rfl (sharpBill_le M U R)) le_rfl)

#print axioms early_sharp_bits
#print axioms matrix_sharp_bits
#print axioms early_bits
#print axioms later_bits
#print axioms matrix_bits

end MarkerReal
end