import MarkerRealModes
import GeoLabelMatrixData
import ForcedWordScales

/-!
# The actual early class, its finite alphabet and principal cost

At scale m the class uses offset limit T = B m, the same for every
main length. Retained fourth powers through U carry the canonical
mark. Every later class coordinate takes the default value none.
The bit cost B is defined even for codes not realized at that scale.
-/

set_option autoImplicit false
open Finset GeoLabel MatrixLabel
open scoped Classical
noncomputable section
namespace MarkerReal

variable {σ γ : Type} (M : GeoLabel.Table σ γ)

def normalized (T : ℕ) : GeoLabel.Table σ Flag where
  first := M.first
  positive := M.positive
  scale := M.scale
  xi := M.xi
  zeta := M.zeta
  xi_le := M.xi_le
  zeta_le := M.zeta_le
  mark k j := readFlag (M.scale j) T k

def rawFlag (T k x d j : ℕ) :=
  let a := M.sample x d 0 j
  (M.scale j).mark T k (a.x (M.scale j) 0) (a.h (M.scale j))

def encode (T U k x d : ℕ) : Code :=
  fun j => if j ∈ M.early U then forgetFin (rawFlag M T k x d j) else none

variable (c : ForcedWord.Config)

def code (m k x d : ℕ) : Code := encode M (c.h m) (c.U m) k x d

theorem encode_at {T U k x d j : ℕ} (hj : j ∈ M.early U) :
    encode M T U k x d j = forgetFin (rawFlag M T k x d j) := if_pos hj

theorem encode_ext {T U k x d x' d' : ℕ}
    (h : ∀ j ∈ M.early U, rawFlag M T k x d j = rawFlag M T k x' d' j) :
    encode M T U k x d = encode M T U k x' d' := by
  funext j
  unfold encode
  split
  · exact congrArg forgetFin (h j (by assumption))
  · rfl

theorem encode_cost {α : Type} (T U k : ℕ) (P : α → Prop) (x d : α → ℕ) :
    Cost P (fun a => encode M T U k (x a) (d a)) ((k+2)^(M.early U).card) := by
  have h := class_cost (ι:=↥(M.early U)) P
    (fun a j => rawFlag M T k (x a) (d a) j.val)
  rw [Fintype.card_coe] at h
  apply h.determines
  intro a _ b _ he
  exact encode_ext M (fun j hj => congrFun he ⟨j,hj⟩)

theorem encode_eq_classes {α : Type} (x d : α → ℕ) (T U k : ℕ) (a : α)
    (j : ↥(M.early U)) :
    encode M T U k (x a) (d a) j.val =
      (normalized M T).classes x d (fun _ => k) U a j :=
  encode_at M j.property

theorem encode_of_classes {α : Type} (x d : α → ℕ) {T U k : ℕ} {a b : α}
    (h : (normalized M T).classes x d (fun _ => k) U a =
      (normalized M T).classes x d (fun _ => k) U b) :
    encode M T U k (x a) (d a) = encode M T U k (x b) (d b) := by
  funext j
  by_cases hj : j ∈ M.early U
  · exact (encode_eq_classes M x d T U k a ⟨j,hj⟩).trans
      ((congrFun h ⟨j,hj⟩).trans (encode_eq_classes M x d T U k b ⟨j,hj⟩).symm)
  · simp only [encode,if_neg hj]

variable [Fintype σ]

def bill (U : ℕ) (R : Request) : ℝ :=
  ∑ j ∈ M.early U, (R.rule j).charge (Fintype.card σ) (M.scale j)

def B (m : ℕ) (f : Code) : ℝ := bill M (c.U m) (.fixed f)

theorem B_eq (m : ℕ) (f : Code) :
    B M c m f = ∑ j ∈ M.early (c.U m),
      (Charge.Q (Fintype.card σ) (M.scale j) +
        if f j = none then Charge.F (Fintype.card σ) (M.scale j) else 0) := by
  unfold B bill
  apply sum_congr rfl
  intro j _
  by_cases hj : f j = none <;> simp [Request.rule,Mode.charge,hj]

#print axioms encode_cost
#print axioms encode_of_classes
#print axioms B_eq

end MarkerReal
end