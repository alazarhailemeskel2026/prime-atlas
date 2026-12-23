import ForcedWordRecords

/-!
# The family of all tested records

The only geometric input in the size estimates is the eightfold
multiplicity bound on enlarged labels. For separation we assume that
equal high roundings give equal upper classes. This is a condition
on the fixed labels alone. The same retained indices are used for
ordinary and internal words and the upper-class restriction.
-/

set_option autoImplicit false
open Finset SentinelSwap
open scoped Classical
noncomputable section

namespace ForcedWord

variable {L V D G : Type} {c : Config} {N : ℕ} {slow : ℕ → L} {v : ℕ → V}
  {a : Record V} {cl : ℕ → V → D}

/-- A record is required precisely when some qualifying progression
produces it. Repeated witnesses do not create duplicate events. -/
inductive Tested (c : Config) (N : ℕ) (slow : ℕ → L) (v : ℕ → V) : Record V → Prop
  | upper {m x d k} (hm : c.start ≤ m) (hd : AtScale m d) (hfit : Inside N x d k)
      (hk : c.Main m k) (ho : c.ordinary m x d k) :
      Tested c N slow v (Record.read v m x d k .upper (range k))
  | middle {m x d k} (hm : c.start ≤ m) (hd : AtScale m d) (hfit : Inside N x d k)
      (hk : c.Middle m k) (hi : c.internal m x d k) (hmany : Many slow m x d k) :
      Tested c N slow v (Record.read v m x d k .middle (heavy slow m x d k))
  | fixed {m x d} (hm : c.start ≤ m) (hd : AtScale m d) (hfit : Inside N x d (c.h m))
      (hi : c.internal m x d (c.h m)) :
      Tested c N slow v (Record.read v m x d (c.h m) .fixed (range (c.h m)))

def family (c : Config) (N : ℕ) (slow : ℕ → L) (v : ℕ → V) : Set (Record V) :=
  {a | Tested c N slow v a}

def Multiplicity (c : Config) (N : ℕ) (v : ℕ → V) : Prop :=
  ∀ {m x d k}, c.start ≤ m → AtScale m d → Inside N x d k → k ≤ c.h m →
    ∀ u, ((range k).filter fun j => v (x+j*d) = u).card ≤ 8

/-- Sizes passed to the independent mixture estimates and to the
deterministic verification of the sentinel weight hypotheses. -/
structure Valid (c : Config) (a : Record V) : Prop where
  scale : c.start ≤ a.m
  short : c.lower * a.m / 2 ≤ a.k
  upper_length : a.kind = .upper → c.Main a.m a.k
  fixed_length : a.kind = .fixed → a.k = c.h a.m
  enough : a.k ≤ 2 * a.tags.card
  size : a.tags.card ≤ a.k
  bounded : a.Bounded

theorem Valid.support (h : Valid c a) : a.supp.card ≤ a.k := a.supp_le.trans h.size

theorem Valid.supply (h : Valid c a) : a.k ≤ 16 * a.supp.card := by
  have hh := a.tags_le h.bounded
  have he := h.enough
  omega

theorem Tested.valid (h : Tested c N slow v a) (hv : Multiplicity c N v) :
    Valid c a := by
  cases h with
  | @upper m x d k hm hd hfit hk ho =>
    refine ⟨hm, ?_, fun _ => hk, by simp [Record.read], ?_, ?_,
      Record.read_bounded Subset.rfl (hv hm hd hfit (c.main_le_h hk))⟩
    · change c.lower*m/2 ≤ k
      linarith [hk.1, Nat.cast_nonneg (α := ℝ) k]
    · rw [Record.read_size, card_range]
      change k ≤ 2*k
      omega
    · rw [Record.read_size, card_range]
      exact le_rfl
  | @middle m x d k hm hd hfit hk hi hmany =>
    have hk' : k ≤ c.h m := by
      have ht : (k:ℝ) ≤ m := by
        linarith [hk.2, mul_le_mul_of_nonneg_right c.α_le (Nat.cast_nonneg m)]
      exact (Nat.cast_le.mp ht).trans (Nat.le_mul_of_pos_left m (by have := c.B_large; omega))
    refine ⟨hm, hk.1, by simp [Record.read], by simp [Record.read], ?_, ?_,
      Record.read_bounded (filter_subset _ _) (hv hm hd hfit hk')⟩
    · rw [Record.read_size]
      exact hmany
    · rw [Record.read_size]
      exact (card_filter_le _ _).trans (card_range k).le
  | @fixed m x d hm hd hfit hi =>
    refine ⟨hm, ?_, by simp [Record.read], fun _ => rfl, ?_, ?_,
      Record.read_bounded Subset.rfl (hv hm hd hfit le_rfl)⟩
    · have hm' : (m:ℝ) ≤ c.h m :=
        Nat.cast_le.mpr (Nat.le_mul_of_pos_left m (by have := c.B_large; omega))
      have hl : c.lower ≤ 1 := by linarith [c.lower_le, c.α_le]
      change c.lower*m/2 ≤ c.h m
      linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg m), Nat.cast_nonneg (α := ℝ) m]
    · rw [Record.read_size, card_range]
      change c.h m ≤ 2*c.h m
      omega
    · rw [Record.read_size, card_range]
      exact le_rfl

/-- The restriction of the enlarged label to all levels at least
m^0.9 only uses the rounded data at those levels. -/
def Classes (c : Config) (N : ℕ) (v : ℕ → V) (cl : ℕ → V → D) : Prop :=
  ∀ {m n j}, c.start ≤ m → n < N → j < N →
    (∀ l : ℕ, c.retained (l+1) → (m:ℝ) ^ (9/10:ℝ) ≤ (l:ℝ)+1 → cell l n = cell l j) →
      cl m (v n) = cl m (v j)

theorem small_power {j m : ℕ} (hm : 1 < m) (hj : (j:ℝ) ≤ (m:ℝ) ^ (8/10:ℝ)) :
    (j:ℝ) ^ (1001/1000:ℝ) < (m:ℝ) ^ (9/10:ℝ) := by
  have hn : (1:ℝ) < m := by exact_mod_cast hm
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hj
    (by norm_num : (0:ℝ) ≤ 1001/1000)).trans_lt ?_
  rw [← Real.rpow_mul (Nat.cast_nonneg m)]
  exact Real.rpow_lt_rpow_of_exponent_lt hn (by norm_num)

theorem Classes.same (hc : Classes c N v cl)
    {m j x d k : ℕ} {kind : Kind} {J : Finset ℕ} (hm : c.start ≤ m)
    (hj : (j:ℝ) ≤ (m:ℝ) ^ (8/10:ℝ)) (hfit : Inside N x d k)
    (ho : c.ordinary j x d k) (hJ : J ⊆ range k)
    {u z : V} (hu : u ∈ (Record.read v j x d k kind J).supp)
    (hz : z ∈ (Record.read v j x d k kind J).supp) : cl m u = cl m z := by
  obtain ⟨i, hi, rfl⟩ := Record.read_supp.mp hu
  obtain ⟨i', hi', rfl⟩ := Record.read_supp.mp hz
  have hi₁ := mem_range.mp (hJ hi)
  have hi₂ := mem_range.mp (hJ hi')
  apply hc hm (hfit i hi₁) (hfit i' hi₂)
  intro l hr hl
  have he := (small_power (c.start_large.trans_le hm) hj).trans_le hl
  exact (ho i hi₁ l hr he).trans (ho i' hi₂ l hr he).symm

/-- Records meeting two classes must come from scales above m^0.8. -/
theorem Tested.crossing (ha : Tested c N slow v a) (hc : Classes c N v cl)
    {m : ℕ} (hm : c.start ≤ m) {u z : V} (hu : u ∈ a.supp) (hz : z ∈ a.supp)
    (hne : cl m u ≠ cl m z) : (m:ℝ) ^ (8/10:ℝ) < (a.m:ℝ) := by
  by_contra! hj
  apply hne
  cases ha with
  | upper _ _ hfit _ ho => exact hc.same hm hj hfit ho Subset.rfl hu hz
  | middle h _ hfit _ hi _ =>
    exact hc.same hm hj hfit (c.internal_ordinary h hi) (filter_subset _ _) hu hz
  | fixed h _ hfit hi =>
    exact hc.same hm hj hfit (c.internal_ordinary h hi) Subset.rfl hu hz

variable [AddGroup G] {p : ℝ} {σ : G} {w : Word V G}

/-- Avoidance of the translated tests gives all three original tests
at once for the decoded word. -/
theorem tests_of_avoids (hσ : σ ≠ 0)
    (h : ∀ a ∈ family c N slow v, ¬(Record.system p σ).bad a w) :
    Tests c N slow p (effects σ v w) := by
  constructor
  · intro m x d k hm hd hfit hk ho
    apply le_of_not_gt
    intro he
    apply h _ (Tested.upper hm hd hfit hk ho)
    refine ⟨0, ?_⟩
    have hk' : (Record.read v m x d k .upper (range k)).kind = .upper := rfl
    rw [Record.Fails, if_pos hk', read_forced]
    exact he
  · intro m x d k hm hd hfit hk hi hmany b
    apply le_of_not_gt
    intro he
    apply h _ (Tested.middle hm hd hfit hk hi hmany)
    refine ⟨encode σ b, ?_⟩
    rw [Record.Fails, if_neg (by simp [Record.read]), read_sign hσ]
    exact he
  · intro m x d hm hd hfit hi b
    apply le_of_not_gt
    intro he
    apply h _ (Tested.fixed hm hd hfit hi)
    refine ⟨encode σ b, ?_⟩
    rw [Record.Fails, if_neg (by simp [Record.read]), read_sign hσ]
    exact he

#print axioms Tested.valid
#print axioms Tested.crossing
#print axioms tests_of_avoids

end ForcedWord
