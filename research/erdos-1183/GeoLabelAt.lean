import GeoLabelReading
import GeoLabelAdaptive

/-!
# Incidence at one geometric index

A fixed difference of two X coordinates (in cell indices), plus any
fixed X anchor, gives an explicit polynomial per coordinate independent
of the uniform resolution. This applies to two prescribed readings or
to a repeated pair and an anchor that may lie elsewhere. The centered
mesh word and shared parity require no prescriptions. The cover counts
distinct observations without counting their realizing starts or steps.
-/

set_option autoImplicit false

namespace GeoLabel

open MatrixLabel

noncomputable section

def atPrice (k ℓ : ℕ) : ℕ :=
  (uniformPrice k * adaptivePrice k ℓ) ^ dim ℓ * (carryPrice k * 4)

variable {α : Type*} {P : α → Prop} {k ℓ : ℕ} (x d : α → ℝ)

/-- The observable word at a specific index. -/
def geoWord (ℓ k : ℕ) (a : α) (j : Fin k) : GeoData ℓ := reading ℓ (x a) (d a) j.val

theorem one_index (hℓ : Large ℓ) (i j r : Fin k) (hij : i ≠ j)
    (hd : ∀ a, P a → ∀ b, P b → ∀ t,
      xObs ℓ (x a) (d a) i.val t - xObs ℓ (x a) (d a) j.val t =
      xObs ℓ (x b) (d b) i.val t - xObs ℓ (x b) (d b) j.val t)
    (hr : ∀ a, P a → ∀ b, P b →
      xObs ℓ (x a) (d a) r.val = xObs ℓ (x b) (d b) r.val) :
    Cost P (geoWord x d ℓ k) (atPrice k ℓ) := by
  let G (a : α) := samples ℓ (x a) (d a)
  let C (a : α) (t : Fin (dim ℓ)) :=
    ((fun s : Fin k => xObs ℓ (x a) (d a) s.val t),
      (fun s : Fin k => yObs ℓ (x a) (d a) s.val t))
  have hC : Cost P C ((uniformPrice k * adaptivePrice k ℓ)^dim ℓ) := by
    refine (Cost.power (v:=C) (m:=uniformPrice k * adaptivePrice k ℓ) ?_).bound
      (by rw [Fintype.card_fin])
    intro t
    have hX := uniform_word (P:=P) G
      (resolution_pos (by exact_mod_cast hℓ.base : 1 ≤ ℓ))
      (hℓ.uniformFreq_le t) i j r hij
      (fun a ha b hb => hd a ha b hb t)
      (fun a ha b hb => congrFun (hr a ha b hb) t)
    exact hX.pair (adaptive_word (P:=P) (k:=k) ℓ G (hℓ.adaptiveFreq_le t))
  apply (hC.pair (parities (P:=P) (k:=k) G)).determines
  intro a ha b hb he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  funext s
  apply Prod.ext
  · exact funext fun t => congrFun (congrArg Prod.fst (congrFun h₁ t)) s
  · exact Prod.ext (funext fun t => congrFun (congrArg Prod.snd (congrFun h₁ t)) s)
      (congrFun h₂ s)

theorem one_pair (hℓ : Large ℓ) (i j : Fin k) (hij : i ≠ j)
    (hi : ∀ a, P a → ∀ b, P b → geoWord x d ℓ k a i = geoWord x d ℓ k b i)
    (hj : ∀ a, P a → ∀ b, P b → geoWord x d ℓ k a j = geoWord x d ℓ k b j) :
    Cost P (geoWord x d ℓ k) (atPrice k ℓ) := by
  have hx (a) (ha : P a) (b) (hb : P b) :
      xObs ℓ (x a) (d a) i.val = xObs ℓ (x b) (d b) i.val :=
    congrArg Prod.fst (hi a ha b hb)
  apply one_index x d hℓ i j i hij _ hx
  intro a ha b hb t
  have hy : xObs ℓ (x a) (d a) j.val = xObs ℓ (x b) (d b) j.val :=
    congrArg Prod.fst (hj a ha b hb)
  rw [hx a ha b hb, hy]

/-- The pair may be outside the restricted segment. -/
theorem one_repeat (hℓ : Large ℓ) (i j r : Fin k) (hij : i ≠ j)
    (he : ∀ a, P a → geoWord x d ℓ k a i = geoWord x d ℓ k a j)
    (hr : ∀ a, P a → ∀ b, P b → geoWord x d ℓ k a r = geoWord x d ℓ k b r) :
    Cost P (geoWord x d ℓ k) (atPrice k ℓ) := by
  have hx (a) (ha : P a) :
      xObs ℓ (x a) (d a) i.val = xObs ℓ (x a) (d a) j.val :=
    congrArg Prod.fst (he a ha)
  apply one_index x d hℓ i j r hij
  · intro a ha b hb t
    rw [hx a ha, hx b hb, sub_self, sub_self]
  · exact fun a ha b hb => congrArg Prod.fst (hr a ha b hb)

#print axioms one_index
#print axioms one_pair
#print axioms one_repeat

end
end GeoLabel
