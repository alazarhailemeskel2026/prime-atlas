import ForcedWordBalance
import SentinelSwap

/-!
# Records and strengthened sentinel tests

A tested list is a set of pairs (index, enlarged letter). It retains
order and multiplicities, but does not record any untested enlarged
letters. At a given scale, length and kind of test identical lists give
just one record. Every upper or lower failure is a union over translates
of one test on symbols. The union is invariant under global shifts.
-/

set_option autoImplicit false
open Finset SentinelSwap
open scoped Classical
noncomputable section

namespace ForcedWord

/-- The upper test, the lower test restricted to heavy sites,
and the lower test on every position of a long internal word. -/
inductive Kind
  | upper
  | middle
  | fixed

structure Record (V : Type) where
  m : ℕ
  k : ℕ
  kind : Kind
  tags : Finset (ℕ × V)

namespace Record

variable {V G : Type} (a : Record V)

def supp : Finset V := a.tags.image Prod.snd
def occ (P : V → Prop) : ℝ := ((a.tags.filter fun z => P z.2).card:ℝ)
def Bounded : Prop := ∀ v : V, (a.tags.filter fun z => z.2 = v).card ≤ 8

theorem occ_congr {P Q : V → Prop} (h : ∀ v ∈ a.supp, P v ↔ Q v) :
    a.occ P = a.occ Q := by
  unfold occ
  have he : a.tags.filter (fun z => P z.2) = a.tags.filter (fun z => Q z.2) :=
    filter_congr fun z hz => h _ (mem_image_of_mem _ hz)
  rw [he]

theorem distinct_le (P : V → Prop) :
    ((a.supp.filter P).card:ℝ) ≤ a.occ P := by
  unfold supp occ
  rw [filter_image]
  exact Nat.cast_le.mpr card_image_le

theorem supp_le : a.supp.card ≤ a.tags.card := card_image_le

theorem tags_le (h : a.Bounded) : a.tags.card ≤ 8 * a.supp.card := by
  apply card_le_mul_card_image_of_maps_to
    (show ∀ z ∈ a.tags, z.2 ∈ a.supp from fun z hz => mem_image_of_mem _ hz)
  exact fun v _ => h v

theorem occ_le (h : a.Bounded) (P : V → Prop) :
    a.occ P ≤ 8 * ((a.supp.filter P).card:ℝ) := by
  have hmap : ∀ z ∈ a.tags.filter (fun z => P z.2), z.2 ∈ a.supp.filter P :=
    fun z hz => mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
  have hu : (a.tags.filter fun z => P z.2).card ≤ 8 * (a.supp.filter P).card := by
    apply card_le_mul_card_image_of_maps_to hmap
    intro v _
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (h v)
  unfold occ
  exact_mod_cast hu

/-- Read precisely the indices tested in a word. -/
def read (v : ℕ → V) (m x d k : ℕ) (kind : Kind) (J : Finset ℕ) : Record V :=
  ⟨m,k,kind,J.image fun j => (j, v (x+j*d))⟩

variable {v : ℕ → V} {m x d k : ℕ} {kind : Kind} {J : Finset ℕ}

private theorem indexed_inj (v : ℕ → V) (x d : ℕ) :
    Function.Injective (fun j => (j, v (x+j*d))) :=
  fun _ _ he => congrArg Prod.fst he

theorem read_size : (read v m x d k kind J).tags.card = J.card :=
  card_image_of_injective _ (indexed_inj _ _ _)

theorem read_supp {u : V} :
    u ∈ (read v m x d k kind J).supp ↔ ∃ j ∈ J, v (x + j*d) = u := by
  simp only [read, supp, image_image, Function.comp_apply, mem_image]

theorem read_bounded (hj : J ⊆ range k)
    (h : ∀ u, ((range k).filter fun j => v (x+j*d) = u).card ≤ 8) :
    (read v m x d k kind J).Bounded := by
  intro u
  simp only [read, filter_image, card_image_of_injective _ (indexed_inj v x d)]
  exact (card_le_card (filter_subset_filter _ hj)).trans (h u)

theorem read_occ (P : V → Prop) :
    (read v m x d k kind J).occ P = ∑ j ∈ J, mark (P (v (x+j*d))) := by
  unfold occ read mark
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp only [filter_image, card_image_of_injective _ (indexed_inj v x d)]

variable [AddGroup G]

/-- A single forbidden test translated by the symbol g. -/
def Fails (p : ℝ) (σ : G) (w : Word V G) (g : G) : Prop :=
  if a.kind = .upper then
    δ * a.k < a.occ fun v => w v = g ∨ w v = g + σ
  else
    a.occ (fun v => w v = g) < p^2 * a.k / 256

def system (p : ℝ) (σ : G) : System V G (Record V) where
  supp a := a.supp
  bad a w := ∃ g, a.Fails p σ w g
  locality := by
    intro a w u h
    apply exists_congr
    intro g
    have h₁ := a.occ_congr (P := fun v => w v = g ∨ w v = g + σ)
      (Q := fun v => u v = g ∨ u v = g + σ) (fun v hv => by simp only [h v hv])
    have h₂ := a.occ_congr (P := fun v => w v = g)
      (Q := fun v => u v = g) (fun v hv => by simp only [h v hv])
    simp only [Fails, h₁, h₂]

theorem shift_fails (p : ℝ) (σ : G) (w : Word V G) (t g : G) :
    a.Fails p σ (fun v => t + w v) (t + g) ↔ a.Fails p σ w g := by
  simp only [Fails, add_assoc, add_right_inj]

theorem symmetric (p : ℝ) (σ : G) (w : Word V G) (t : G) :
    (system p σ).bad a (fun i => t + w i) ↔ (system p σ).bad a w := by
  constructor
  · rintro ⟨g,h⟩
    refine ⟨-t + g, (a.shift_fails p σ w t (-t + g)).mp ?_⟩
    simpa using h
  · rintro ⟨g,h⟩
    exact ⟨t + g, (a.shift_fails p σ w t g).mpr h⟩

#print axioms occ_le
#print axioms read_bounded
#print axioms read_occ
#print axioms symmetric

end Record

variable {V G : Type} [AddGroup G]

def encode (σ : G) (b : Bool) : G := if b then σ else 0

def decode (σ z : G) : Option Bool :=
  if z = 0 then some false else if z = σ then some true else none

def effects (σ : G) (v : ℕ → V) (w : Word V G) : Effect := fun n => decode σ (w (v n))

theorem decode_some {σ : G} (hσ : σ ≠ 0) (z : G) (b : Bool) :
    decode σ z = some b ↔ z = encode σ b := by
  by_cases h₀ : z = 0
  · subst z
    cases b <;> simp [decode, encode, hσ.symm]
  · by_cases h : z = σ
    · subst z
      cases b <;> simp [decode, encode, hσ]
    · cases b <;> simp [decode, encode, h₀, h]

theorem decode_forced (σ z : G) : decode σ z ≠ none ↔ z = 0 ∨ z = 0 + σ := by
  by_cases h₀ : z = 0
  · simp [decode, h₀]
  · by_cases h : z = σ
    · subst z
      simp [decode, h₀]
    · simp [decode, h₀, h]

theorem read_forced {m x d k : ℕ} {v : ℕ → V} (σ : G) (w : Word V G) :
    (Record.read v m x d k .upper (range k)).occ
      (fun u => w u = 0 ∨ w u = 0 + σ) = forced (effects σ v w) x d k := by
  rw [Record.read_occ]
  simp only [forced, total, effects, decode_forced]

theorem read_sign {m x d k : ℕ} {v : ℕ → V} {kind : Kind} {J : Finset ℕ}
    {σ : G} (hσ : σ ≠ 0) (w : Word V G) (b : Bool) :
    (Record.read v m x d k kind J).occ (fun u => w u = encode σ b) =
      forcedAt (effects σ v w) b x d J := by
  rw [Record.read_occ]
  simp only [forcedAt, effects, decode_some hσ]

#print axioms read_forced
#print axioms read_sign

end ForcedWord
