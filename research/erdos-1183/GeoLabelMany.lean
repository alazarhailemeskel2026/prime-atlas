import GeoLabelPrices
import GeoLabelCover

/-!
# Geometric and dyadic observations through two prescribed letters

For all geometric indices through m² we can apply the two-site estimate,
including to an index crossed by the progression. This avoids specifying
a split or any opposite data. Above m² the anchor fixes all entries by
ordinaryness, which only requires constancy beyond m^1.001. Internal
segments qualify in exactly the same way. The product covers count
distinct infinite tails and also apply when the two prescriptions fall
on omitted sites.
-/

set_option autoImplicit false

namespace GeoLabel

open MatrixLabel Finset

noncomputable section

variable {α : Type*} {P : α → Prop} {k m j₀ : ℕ}

/-- Truncating an infinite tail of words for purposes of counting.
The word at each index beyond the cutoff is constant and known at i. -/
private theorem tail_cover {B : ℕ → Type*} (L : ℕ → ℕ)
    (F : α → ∀ j, Fin k → B j) (i : Fin k) {N : ℕ}
    (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hs : ∀ j, L j ≤ m^2 → j < cap m)
    (hc : ∀ j ≥ j₀, L j ≤ m^2 → Cost P (fun a => F a j) N)
    (hi : ∀ a, P a → ∀ b, P b → ∀ j ≥ j₀, F a j i = F b j i)
    (hu : ∀ a, P a → ∀ j ≥ j₀, (m:ℝ)^(1.001:ℝ) < L j →
      ∀ s t : Fin k, F a j s = F a j t) :
    Cost P (fun a (j : ℕ) (_ : j₀ ≤ j) => F a j) (N ^ cap m) := by
  let data (a : α) (j : Fin (cap m)) : Option (Fin k → B j.val) :=
    if j₀ ≤ j.val ∧ L j.val ≤ m^2 then some (F a j.val) else none
  have h (j : Fin (cap m)) : Cost P (fun a => data a j) N := by
    by_cases hj : j₀ ≤ j.val ∧ L j.val ≤ m^2
    · apply (hc j.val hj.1 hj.2).determines
      intro a ha b hb he
      simp only [data, if_pos hj, he]
    · apply Cost.bound _ hN
      apply Cost.single
      intro a ha b hb
      simp only [data, if_neg hj]
  have H := dependent_cover (v:=data) (u:=fun _ => N) h
  rw [prod_const, card_univ, Fintype.card_fin] at H
  apply H.determines
  intro a ha b hb he
  funext j hj
  by_cases hv : L j ≤ m^2
  · let r : Fin (cap m) := ⟨j, hs j hv⟩
    have hr := congrFun he r
    simpa only [data, r, if_pos (And.intro hj hv), Option.some.injEq] using hr
  · have h' : (m:ℝ)^(1.001:ℝ) < L j :=
      lt_of_not_ge (fun h => hv (visible_sq hm h))
    funext s
    exact (hu a ha j hj h' s i).trans ((hi a ha b hb j hj).trans (hu b hb j hj h' i s))

variable (x d : α → ℝ)

/-- All rounding ticks agree beyond the ordinary-word cutoff for this
subsequence of indices. For an internal segment this follows from its
definition and the smaller internal cutoff. -/
def FixedAbove (P : α → Prop) (k m j₀ : ℕ) (L : ℕ → ℕ) : Prop :=
  ∀ a, P a → ∀ j ≥ j₀, (m:ℝ)^(1.001:ℝ) < L j → ∀ s t : Fin k,
    (samples (L j) (x a) (d a)).ticks s.val = (samples (L j) (x a) (d a)).ticks t.val

def geometry (k j₀ : ℕ) (a : α) (j : ℕ) (_ : j₀ ≤ j) :=
  geoWord x d (index j) k a

def dyadic (k j₀ : ℕ) (a : α) (j : ℕ) (_ : j₀ ≤ j) (s : Fin k) :=
  bit (2^j) (x a) (d a) s.val

/-- Full geometric tails, with two arbitrary distinct prescriptions. -/
theorem geometry_pair (hm : 16 ≤ m) (hk : k ≤ m^2) (hs : Covers m)
    (hl : ∀ j ≥ j₀, Large (index j))
    (hu : FixedAbove x d P k m j₀ index)
    (i r : Fin k) (hir : i ≠ r)
    (hi : ∀ a, P a → ∀ b, P b → ∀ j ≥ j₀,
      geoWord x d (index j) k a i = geoWord x d (index j) k b i)
    (hr : ∀ a, P a → ∀ b, P b → ∀ j ≥ j₀,
      geoWord x d (index j) k a r = geoWord x d (index j) k b r) :
    Cost P (geometry x d k j₀) ((m^(515 * cap m))^cap m) := by
  apply tail_cover index (fun a j => geoWord x d (index j) k a) i
    (by omega : 1 ≤ m) (one_le_pow₀ (by omega)) hs _ hi
  · exact fun a ha j hj h s t => reading_eq_of_ticks (hu a ha j hj h s t)
  · intro j hj h
    exact (one_pair x d (hl j hj) i r hir
      (fun a ha b hb => hi a ha b hb j hj)
      (fun a ha b hb => hr a ha b hb j hj)).bound (index_bound hm hk h)

/-- All dyadic rounding bits through one arbitrary anchor. -/
theorem dyadic_anchor (hm : 16 ≤ m) (hk : k ≤ m^2) (hs : Covers m)
    (hu : FixedAbove x d P k m j₀ (fun j => 2^j))
    (i : Fin k)
    (hi : ∀ a, P a → ∀ b, P b → ∀ j ≥ j₀,
      bit (2^j) (x a) (d a) i.val = bit (2^j) (x b) (d b) i.val) :
    Cost P (dyadic x d k j₀) ((m^104)^cap m) := by
  apply tail_cover (fun j => 2^j)
    (fun a j (s : Fin k) => bit (2^j) (x a) (d a) s.val) i
    (by omega : 1 ≤ m) (one_le_pow₀ (by omega))
    (fun _ hj => hs.dyadic hj) _ hi
  · intro a ha j hj h s t
    unfold bit Grid.parity
    rw [hu a ha j hj h s t]
  · intro j hj h
    exact (parities (P:=P) (k:=k) (fun a => samples (2^j) (x a) (d a))).bound
      (parity_bound hm hk)

def extraPrice (m : ℕ) := m^(619 * cap m^2)

/-- A single polynomial-exponent budget for both subsequences. -/
theorem extra_bound (hm : 16 ≤ m) :
    ((m^(515 * cap m))^cap m) * ((m^104)^cap m) ≤ extraPrice m := by
  unfold extraPrice
  rw [← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have h := le_self_pow₀ (show 1 ≤ cap m from cap_pos m) (by decide : 2 ≠ 0)
  rw [mul_assoc, ← sq]
  omega

#print axioms geometry_pair
#print axioms dyadic_anchor
#print axioms extra_bound

end
end GeoLabel
