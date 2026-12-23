import WindowMomentClasses
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Prescribing upper classes and counting collision marks

A bound for any fixed set of t positions and classes gives a bound
for a list of up to k m² upper classes. We choose t pairs of a position
and a label. A nonempty family realizing those pairs determines t
distinct positions. For an ordered list of starts the prior classes
form a permissible list, even after the current start is replaced.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelGrid
open Finset
open scoped Classical

variable {K : Type} {m d k t u : ℕ} {R : Fin d → Prop} {upper : Fin d → Fin k → K}

/-- All eligible starts having common labels at t specified positions. -/
def Fixed (R : Fin d → Prop) (upper : Fin d → Fin k → K) (t : ℕ) : Prop :=
  ∀ (A : Finset (Fin d)) (s : Finset (Fin k)), s.card = t →
    (∀ x ∈ A, R x) → (∀ x ∈ A, ∀ y ∈ A, ∀ i ∈ s, upper x i = upper y i) →
    A.card * 2^(90*k) ≤ d

def repeated (R : Fin d → Prop) (upper : Fin d → Fin k → K) (L : Finset K)
    (u : ℕ) : Finset (Fin d) :=
  univ.filter (fun x => R x ∧ u ≤ (univ.filter (fun i => upper x i ∈ L)).card)

def prescribed (R : Fin d → Prop) (upper : Fin d → Fin k → K) (E : Finset (Fin k × K)) :=
  univ.filter (fun x => R x ∧ ∀ p ∈ E, upper x p.1 = p.2)

theorem mem_repeated {L : Finset K} {x : Fin d} :
    x ∈ repeated R upper L u ↔ R x ∧ u ≤ (univ.filter (fun i => upper x i ∈ L)).card := by
  rw [repeated,mem_filter,and_iff_right (mem_univ _)]

theorem mem_prescribed {E : Finset (Fin k × K)} {x : Fin d} :
    x ∈ prescribed R upper E ↔ R x ∧ ∀ p ∈ E, upper x p.1 = p.2 := by
  rw [prescribed,mem_filter,and_iff_right (mem_univ _)]

theorem Fixed.prescription (h : Fixed R upper t) {E : Finset (Fin k × K)} (he : E.card = t) :
    (prescribed R upper E).card * 2^(90*k) ≤ d := by
  rcases (prescribed R upper E).eq_empty_or_nonempty with hz|⟨x,hx⟩
  · simp [hz]
  have hinj : Set.InjOn Prod.fst (E : Set (Fin k × K)) := by
    intro p hp q hq heq
    have hp' := (mem_prescribed.mp hx).2 p hp
    have hq' := (mem_prescribed.mp hx).2 q hq
    exact Prod.ext heq (hp'.symm.trans ((congrArg (upper x) heq).trans hq'))
  refine h _ (E.image Prod.fst) ((card_image_of_injOn hinj).trans he)
    (fun _ hx => (mem_prescribed.mp hx).1) ?_
  intro y hy z hz i hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  exact ((mem_prescribed.mp hy).2 p hp).trans ((mem_prescribed.mp hz).2 p hp).symm

theorem cover_repeated (ht : t ≤ u) (L : Finset K) :
    repeated R upper L u ⊆
      ((univ ×ˢ L : Finset (Fin k × K)).powersetCard t).biUnion (prescribed R upper) := by
  intro x hx
  obtain ⟨hr,hm⟩ := mem_repeated.mp hx
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (ht.trans hm)
  let g := fun i => (i,upper x i)
  have hg : Function.Injective g := fun _ _ he => congrArg Prod.fst he
  refine mem_biUnion.mpr ⟨s.image g,mem_powersetCard.mpr ⟨?_,by rw [card_image_of_injective _ hg,hc]⟩,
    mem_prescribed.mpr ⟨hr,?_⟩⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_univ _,(mem_filter.mp (hs hi)).2⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    rfl

theorem Fixed.list_count (h : Fixed R upper t) (ht : t ≤ u) (L : Finset K)
    (hL : L.card ≤ k*m^2) (ha : (k * (k*m^2))^t ≤ 2^(10*k)) :
    (repeated R upper L u).card * 2^(80*k) ≤ d := by
  let B := (univ ×ˢ L : Finset (Fin k × K)).powersetCard t
  have hb : B.card ≤ 2^(10*k) := by
    rw [show B.card = _ from card_powersetCard _ _,card_product,card_univ,Fintype.card_fin]
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hL) _).trans ha)
  have hc : (repeated R upper L u).card ≤ ∑ E ∈ B, (prescribed R upper E).card :=
    (card_le_card (cover_repeated ht L)).trans card_biUnion_le
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (10*k))
  calc
    _ = (repeated R upper L u).card * 2^(90*k) := by
      rw [mul_assoc,← pow_add,show 80*k + 10*k = 90*k by omega]
    _ ≤ (∑ E ∈ B, (prescribed R upper E).card) * 2^(90*k) := Nat.mul_le_mul_right _ hc
    _ = ∑ E ∈ B, (prescribed R upper E).card * 2^(90*k) := sum_mul _ _ _
    _ ≤ ∑ _E ∈ B, d := sum_le_sum (fun _ hE => h.prescription (mem_powersetCard.mp hE).2)
    _ ≤ _ := by rw [sum_const,smul_eq_mul,mul_comm]; exact Nat.mul_le_mul_left _ hb

def FrequentBound (R : Fin d → Prop) (upper : Fin d → Fin k → K) (m u : ℕ) : Prop :=
  ∀ L : Finset K, L.card ≤ k*m^2 →
    ((repeated R upper L u).card : ℝ) ≤ (d:ℝ) * (2:ℝ)^(-(80*(k:ℝ)))

theorem Fixed.frequent (h : Fixed R upper t) (ht : t ≤ u)
    (ha : (k * (k*m^2))^t ≤ 2^(10*k)) : FrequentBound R upper m u := by
  intro L hL
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← div_eq_mul_inv,le_div_iff₀ (by positivity),
    show 80*(k:ℝ) = ((80*k:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact_mod_cast h.list_count ht L hL ha

def prior (upper : Fin d → Fin k → K) (p : Fin (m^2) → Fin d) (i : Fin (m^2)) :=
  (Iio i ×ˢ (univ : Finset (Fin k))).image (fun a => upper (p a.1) a.2)

theorem prior_count (upper : Fin d → Fin k → K) (p : Fin (m^2) → Fin d) (i : Fin (m^2)) :
    (prior upper p i).card ≤ k*m^2 := by
  refine card_image_le.trans ?_
  rw [card_product,card_univ,Fintype.card_fin,mul_comm]
  exact Nat.mul_le_mul_left _ ((Iio i).card_le_univ.trans_eq (Fintype.card_fin _))

theorem prior_marks (upper : Fin d → Fin k → K) (p : Fin (m^2) → Fin d)
    (i : Fin (m^2)) (x : Fin d) :
    WindowMoment.marks (fun r => upper (Function.update p i x r)) i =
      univ.filter (fun j => upper x j ∈ prior upper p i) := by
  ext j
  rw [WindowMoment.mem_marks,mem_filter,and_iff_right (mem_univ _),prior,mem_image]
  constructor
  · rintro ⟨r,hr,s,hs⟩
    rw [Function.update_self,Function.update_of_ne hr.ne] at hs
    exact ⟨(r,s),mem_product.mpr ⟨mem_Iio.mpr hr,mem_univ _⟩,hs⟩
  · rintro ⟨⟨r,s⟩,h,hs⟩
    have hr : r < i := mem_Iio.mp (mem_product.mp h).1
    refine ⟨r,hr,s,?_⟩
    rw [Function.update_self,Function.update_of_ne hr.ne]
    exact hs

theorem FrequentBound.marks (h : FrequentBound R upper m u)
    (p : Fin (m^2) → Fin d) (i : Fin (m^2)) :
    ((univ.filter (fun x => R x ∧ u ≤
      (WindowMoment.marks (fun r => upper (Function.update p i x r)) i).card)).card:ℝ) ≤
      (d:ℝ) * (2:ℝ)^(-(80*(k:ℝ))) := by
  simp_rw [prior_marks]
  exact h _ (prior_count upper p i)

#print axioms Fixed.prescription
#print axioms Fixed.list_count
#print axioms Fixed.frequent
#print axioms prior_marks
#print axioms FrequentBound.marks

end SentinelGrid
