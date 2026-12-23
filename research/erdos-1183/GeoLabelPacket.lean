import GeoLabelMany
import GeoLabelCubic
import GeoLabelSites

/-!
# The fixed four-site record count

The geometric and dyadic subsequences use two and one observations
respectively. The cubic interpolation count uses all four including
omitted positions and all divisor classes. The matrix word, marks and
omissions enter this module via the three-site cost from Section 11.
This form also covers restricted segments, allowing an extra class
of the longer word to be included in the matrix input.
-/

set_option autoImplicit false

namespace GeoLabel

open MatrixLabel Finset Real

noncomputable section

/-- First retained geometric and dyadic exponents. -/
structure Schedule where
  geo : ℕ
  dy : ℕ
  large : ∀ j ≥ geo, Large (index j)

namespace Schedule

variable {α β γ : Type*} {P : α → Prop} {m L I F : ℕ}
variable (S : Schedule) (x d : α → ℕ)

def extra (a : α) (z : ℕ) :=
  ((fun (j : ℕ) (_ : S.geo ≤ j) => reading (index j) (x a) (d a) z),
   (fun (j : ℕ) (_ : S.dy ≤ j) => bit (2^j) (x a) (d a) z))

/-- The part of ordinaryness concerning these two subsequences. -/
def Ordinary (m L : ℕ) (P : α → Prop) : Prop :=
  FixedAbove (fun a => x a) (fun a => d a) P L m S.geo index ∧
  FixedAbove (fun a => x a) (fun a => d a) P L m S.dy (fun j => 2^j)

theorem extra_cost (hm : 16 ≤ m) (hL : L ≤ m^2) (hs : Covers m)
    (hu : S.Ordinary x d m L P) (i j : Fin L) (hij : i ≠ j)
    (hi : ∀ a, P a → ∀ b, P b → S.extra x d a i.val = S.extra x d b i.val)
    (hj : ∀ a, P a → ∀ b, P b → S.extra x d a j.val = S.extra x d b j.val) :
    Cost P (fun a (r : Fin L) => S.extra x d a r.val) (extraPrice m) := by
  have hg := geometry_pair (fun a => x a) (fun a => d a) hm hL hs S.large hu.1 i j hij
    (fun a ha b hb t ht => congrFun (congrFun (congrArg Prod.fst (hi a ha b hb)) t) ht)
    (fun a ha b hb t ht => congrFun (congrFun (congrArg Prod.fst (hj a ha b hb)) t) ht)
  have hd := dyadic_anchor (fun a => x a) (fun a => d a) hm hL hs hu.2 i
    (fun a ha b hb t ht => congrFun (congrFun (congrArg Prod.snd (hi a ha b hb)) t) ht)
  apply ((hg.pair hd).bound (extra_bound hm)).determines
  intro a _ b _ he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  funext z
  exact Prod.ext (funext fun t => funext fun ht => congrFun (congrFun (congrFun h₁ t) ht) z)
    (funext fun t => funext fun ht => congrFun (congrFun (congrFun h₂ t) ht) z)

variable (C : Cubics I) (M : α → ℕ → β) (cls : α → γ)

def key (a : α) (z : ℕ) :=
  (M a z, S.extra x d a z, C.letter x d a z)

def packet (L : ℕ) (a : α) :=
  ((fun i : Fin L => S.key x d C M a i.val), cls a, C.divisor d a)

def matrixPart (L : ℕ) (a : α) :=
  ((fun i : Fin L => M a i.val), cls a)

def fixedPrice (m F I : ℕ) := m^(F + 619 * cap m^2 + 176 * I)

theorem fixed_cost (hm : 16 ≤ m) (hs : Covers m) (s : Sites) (hL : s.len ≤ m^2)
    (hu : S.Ordinary x d m s.len P)
    (hM : Cost P (matrixPart M cls s.len) (m^F))
    (hK : Sites.Agrees P (S.key x d C M) s) :
    Cost P (S.packet x d C M cls s.len) (fixedPrice m F I) := by
  have h₁ := s.ab
  have h₂ := s.bc
  have h₃ := s.cd
  have h₄ := s.last
  let i : Fin s.len := ⟨s.a, by omega⟩
  let j : Fin s.len := ⟨s.b, by omega⟩
  let k : Fin s.len := ⟨s.c, by omega⟩
  let l : Fin s.len := ⟨s.d, h₄⟩
  have e := S.extra_cost x d hm hL hs hu i j (ne_of_lt (show i < j from h₁))
    (fun a ha b hb => congrArg Prod.fst (congrArg Prod.snd (hK a ha b hb s.a (by simp))))
    (fun a ha b hb => congrArg Prod.fst (congrArg Prod.snd (hK a ha b hb s.b (by simp))))
  have c := C.all_stages x d hm hL i j k l h₁ h₂ h₃ (P:=P)
    (fun a ha b hb z hz => congrArg Prod.snd (congrArg Prod.snd (hK a ha b hb z hz)))
  have hc := (hM.pair e).pair c
  unfold extraPrice at hc
  rw [← pow_add, ← pow_add] at hc
  apply hc.determines
  intro a _ b _ he
  obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
  obtain ⟨heM, heE⟩ := Prod.mk.inj he₁
  obtain ⟨heW, heD⟩ := Prod.mk.inj heM
  apply Prod.ext
  · funext z
    exact Prod.ext (congrFun heW z) (Prod.ext (congrFun heE z)
      (funext fun r => congrFun (congrArg Prod.snd (congrFun he₂ r)) z))
  · exact Prod.ext heD (funext fun r => congrArg Prod.fst (congrFun he₂ r))

theorem fixed_bits {A B : ℝ} (hm : 16 ≤ m) (hs : Covers m)
    (s : Sites) (hL : s.len ≤ m^2)
    (hu : S.Ordinary x d m s.len P)
    (hM : Cost P (matrixPart M cls s.len) (m^F))
    (hF : (F:ℝ) ≤ A * (m:ℝ)^(0.25:ℝ))
    (hI : (I:ℝ) ≤ B * logb 2 m)
    (hK : Sites.Agrees P (S.key x d C M) s) :
    Bits P (S.packet x d C M cls s.len) (recordBits m (A+5571) (176*B)) := by
  have h := S.fixed_cost x d C M cls hm hs s hL hu hM hK
  have hm' : 1 ≤ m := by omega
  have hl := logb_nonneg (by norm_num : (1:ℝ) < 2) (by exact_mod_cast hm' : 1 ≤ (m:ℝ))
  unfold fixedPrice at h
  apply (Bits.of_power hm' h).bound
  have hv : (F:ℝ) + 619*(cap m:ℝ)^2 + 176*I ≤
      (A+5571)*(m:ℝ)^(0.25:ℝ) + 176*B*logb 2 m :=
    by linarith only [hF, hI, cap_sq hm']
  unfold recordBits
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hv hl]

#print axioms extra_cost
#print axioms fixed_cost
#print axioms fixed_bits

end Schedule

end
end GeoLabel
