import ForcedWordBalance

/-!
# Stage input for the selected halves

The balance parameter is 1/2 and gains are measured in bits.
The inputs are the realized upper gain in each orientation, the
unlocked fraction, and agreement with the final stage signs at locked
positions. Apply these bounds on the whole word or just the light
positions of an internal segment. The monitor construction and
probability of obtaining these conditions are separate questions.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace ForcedWord

variable {L : Type} {c : Config} {slow : ℕ → L} {s : Sign} {x d k m : ℕ}

/-- Each position contributes its gain once, at its locking stage.
None denotes an unlocked position at the balance cutoff. -/
def gain (b : Bool) : Option Bool → ℝ
  | none => 0
  | some z => Real.logb 2 (if z = b then 3/2 else 1/2)

theorem matching_gain : (1:ℝ)/2 ≤ Real.logb 2 (3/2) := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ (3/2)^(2:ℕ))
  rw [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), Real.logb_pow] at h
  norm_num at h
  linarith

/-- Charge a position to the desired sign, the unlocked count, or
the gain in the opposite orientation. -/
theorem site_charge (b z : Bool) (w : Option Bool)
    (h : ∀ y, w = some y → z = y) :
    (1:ℝ) ≤ 3 * mark (z = b) + mark (w = none) + 2*gain (!b) w := by
  cases w with
  | none => simp only [gain, mark]; split_ifs <;> norm_num
  | some y =>
    have he := h y rfl
    subst z
    cases b <;> cases y <;> simp [gain, mark] <;> linarith [matching_gain]

/-- A bound on the actual tested positions, with any omission costs
already absorbed into the gain cap. -/
def Locked (s : Sign) (x d : ℕ) (J : Finset ℕ) : Prop :=
  ∃ w : ℕ → Option Bool,
    (∀ j ∈ J, ∀ b, w j = some b → s (x+j*d) = b) ∧
    (∑ j ∈ J, mark (w j = none)) ≤ δ * J.card ∧
    ∀ b, (∑ j ∈ J, gain b (w j)) ≤ J.card / (10:ℝ)

theorem Locked.tenth {J : Finset ℕ} (h : Locked s x d J) (b : Bool) :
    (J.card:ℝ)/10 ≤ ∑ j ∈ J, mark (s (x+j*d) = b) := by
  obtain ⟨w, hw, hf, hg⟩ := h
  have ht := sum_le_sum (s := J) (fun j hj =>
    site_charge b (s (x+j*d)) (w j) (hw j hj))
  rw [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum] at ht
  unfold δ at hf
  linarith [hg (!b), Nat.cast_nonneg (α := ℝ) J.card]

theorem Locked.balance {J : Finset ℕ} {i h : ℕ}
    (hw : Locked s (x+i*d) d J) (hi : i+h ≤ k) (hJ : J ⊆ range h) (hn : k ≤ 4*J.card) :
    Balanced s (1/40) x d k := by
  intro b
  have he : (k:ℝ) ≤ 4*J.card := by exact_mod_cast hn
  refine le_trans ?_ (count_sub s b hi)
  calc
    _ ≤ (J.card:ℝ)/10 := by linarith
    _ ≤ _ := (hw.tenth b).trans
      (sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => mark_nonneg _))

def light (slow : ℕ → L) (m x d k : ℕ) := range k \ heavy slow m x d k

theorem light_size (h : ¬Many slow m x d k) : k ≤ 2*(light slow m x d k).card := by
  have hs := card_sdiff_add_card_eq_card (show heavy slow m x d k ⊆ range k from
    filter_subset _ _)
  rw [card_range] at hs
  unfold Many at h
  unfold light
  omega

/-- On a repeated word the gain estimate need only be supplied on
the light sites of a long internal segment when it has few heavy sites. -/
def Controlled (c : Config) (slow : ℕ → L) (s : Sign) (m x d k : ℕ) : Prop :=
  Locked s x d (range k) ∨
  ∃ i h, i+h ≤ k ∧ k ≤ 2*h ∧ c.internal m (x+i*d) d h ∧
    (¬Many slow m (x+i*d) d h → Locked s (x+i*d) d (light slow m (x+i*d) d h))

theorem Controlled.eligible (h : Controlled c slow s m x d k)
    (ho : c.ordinary m x d k) : Eligible c slow s m x d k := by
  rcases h with hall | ⟨i, h, hi, hh, hint, he⟩
  · left
    refine ⟨ho, ?_⟩
    have h₀ : Locked s (x + 0*d) d (range k) := by simpa using hall
    exact h₀.balance (h := k) (by omega) Subset.rfl (by rw [card_range]; omega)
  · by_cases hm : Many slow m (x+i*d) d h
    · exact Or.inr ⟨i, h, hi, hh, hint, hm⟩
    · have hl := light_size hm
      exact Or.inl ⟨ho, (he hm).balance hi sdiff_subset (by omega)⟩

/-- All sites of a word belong to a deterministic array. -/
def On (S : Finset ℕ) (x d k : ℕ) : Prop := ∀ j < k, x+j*d ∈ S

theorem On.sub {S : Finset ℕ} {i h : ℕ} (hs : On S x d k) (hi : i+h ≤ k) :
    On S (x+i*d) d h := by
  intro j hj
  simpa only [Nat.add_mul, Nat.add_assoc] using hs (i+j) (by omega)

/-- Precisely the ordinary main words for which the balance monitor
is needed to control long products. -/
def GoodArray (c : Config) (slow : ℕ → L) (s : Sign) (m : ℕ) (S : Finset ℕ) : Prop :=
  ∀ {x d k}, AtScale m d → On S x d k → c.ordinary m x d k →
    c.Main m k → c.α*m/4 ≤ k → Controlled c slow s m x d k

theorem GoodArray.halves {N : ℕ} {S : Finset ℕ}
    (h : GoodArray c slow s m S) (hm : c.start ≤ m) (hd : AtScale m d)
    (hfit : Inside N x d k) (hs : On S x d k) : Halves c slow s m x d k := by
  intro j hj
  have ht := c.t_main hm
  have hi := (c.selected_valid hd (c.main_le_h ht) hfit hj).2
  have ho := c.internal_ordinary hm hi
  have ha : On S (c.selected m x d (c.t m) j) d (c.t m) := by
    apply hs.sub
    have hoff := c.offset_le (m := m) (x := x + j*(2*c.t m)*d) (d := d) (u := c.t m)
    have he := (Nat.mul_le_mul_right (2*c.t m) (show j+1 ≤ k/(2*c.t m) from hj)).trans
      (Nat.div_mul_le_self k (2*c.t m))
    rw [Nat.succ_mul] at he
    omega
  have hq : c.α * m / 4 ≤ c.t m := by
    linarith [c.t_lower hm, Nat.cast_nonneg (α := ℝ) (c.t m)]
  exact (h hd ha ho ht hq).eligible ho

#print axioms Locked.tenth
#print axioms Controlled.eligible
#print axioms GoodArray.halves

end ForcedWord
