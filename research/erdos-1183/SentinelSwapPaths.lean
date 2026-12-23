import SentinelSwap
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A weighted bound for connections in the replica hypergraph

The only probabilistic input is a joint presence bound on disjoint supports.
The argument keeps the two parities of a shortest path in separate finite
sets. A step interchanges the sets and adds an edge to the appropriate one.
The step budget can be one, since the recursion stops at the first pin.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelSwap
open Real Finset
open scoped Classical

variable {V G E C : Type}

theorem prob_cover {α ι : Type} (B : Finset α) (P : α → Prop) (s : Finset ι)
    (Q : ι → α → Prop) (h : ∀ x, P x → ∃ i ∈ s, Q i x) :
    prob B P ≤ ∑ i ∈ s, prob B (Q i) := by
  refine le_trans (prob_mono (Q := fun x => ∃ i ∈ s, Q i x) (fun x _ => h x)) ?_
  clear h
  induction s using Finset.induction_on with
  | empty => simp [prob]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    refine le_trans (prob_mono ?_)
      (le_trans (prob_union B (Q i) _) (add_le_add_left ih _))
    intro x _ hx
    obtain ⟨j, hj, hq⟩ := hx
    rcases mem_insert.mp hj with rfl | hm
    · exact Or.inl hq
    · exact Or.inr ⟨j, hm, hq⟩

namespace System
variable (L : System V G E) (F : Finset E) (J : Finset V)

/-- A walk from the current vertex to a pin, of exactly the given length. -/
def Walk (r : Pair V G) : ℕ → V → Prop :=
  Nat.rec (motive := fun _ => V → Prop) (fun i => i ∈ J)
    (fun _ tail i => ∃ a ∈ F, i ∈ L.supp a ∧ L.Present a r ∧
      ∃ j ∈ L.supp a, tail j)

/-- Any edge in one parity is disjoint from every other edge of that parity. -/
def Separated (X : Finset E) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, a ≠ b → Disjoint (L.supp a) (L.supp b)

def Active (X : Finset E) (r : Pair V G) : Prop := ∀ a ∈ X, L.Present a r

/-- A shortest continuation with two sets of previously visited edges.
The last two inequalities rule out shortcuts through the earlier edges.
X is the parity to receive the next edge. -/
def Route (X Y : Finset E) (i : V) (r : Pair V G) : Prop :=
  L.Active X r ∧ L.Active Y r ∧
  ∃ n, L.Walk F J r n i ∧ (∀ k < n, ¬L.Walk F J r k i) ∧
    (∀ a ∈ X, ∀ j ∈ L.supp a, ∀ k ≤ n, ¬L.Walk F J r k j) ∧
    (∀ a ∈ Y, ∀ j ∈ L.supp a, ∀ k < n, ¬L.Walk F J r k j)

theorem collision_route (v : V) (r : Pair V G) (h : L.Collision F J v r) :
    L.Route F J ∅ ∅ v r := by
  obtain ⟨j, hj, hc⟩ := h
  have hw : ∃ n, L.Walk F J r n v := by
    refine hc (fun i => (∃ k, L.Walk F J r k i) → ∃ k, L.Walk F J r k v)
      (fun h => h) ?_ ⟨0, hj⟩
    rintro a ha hd i hi ih k hk ⟨n, hn⟩
    exact ih ⟨n + 1, a, ha, hi, hd, k, hk, hn⟩
  exact ⟨by simp [Active], by simp [Active], Nat.find hw, Nat.find_spec hw,
    fun _ hk => Nat.find_min hw hk, by simp, by simp⟩

def choices (X : Finset E) (i : V) : Finset E :=
  F.filter fun a => i ∈ L.supp a ∧ ∀ b ∈ X, Disjoint (L.supp a) (L.supp b)

theorem route_step {X Y : Finset E} {i : V} (hi : i ∉ J) (r : Pair V G)
    (h : L.Route F J X Y i r) :
    ∃ a ∈ L.choices F X i, ∃ j ∈ L.supp a, L.Route F J Y (insert a X) j r := by
  obtain ⟨hx, hy, n, hw, hmin, hX, hY⟩ := h
  cases n with
  | zero => exact (hi hw).elim
  | succ n =>
    obtain ⟨a, ha, hai, hd, j, haj, hj⟩ := hw
    have step {u z : V} {k : ℕ} (hu : u ∈ L.supp a) (hz : z ∈ L.supp a)
        (hk : L.Walk F J r k z) : L.Walk F J r (k+1) u :=
      ⟨a, ha, hu, hd, z, hz, hk⟩
    refine ⟨a, mem_filter.mpr ⟨ha, hai, ?_⟩, j, haj, hy, ?_, n, hj, ?_, ?_, ?_⟩
    · intro b hb
      exact disjoint_left.mpr fun z hz hbz =>
        hX b hb z hbz _ le_rfl (step hz haj hj)
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact hd
      · exact hx b hb
    · exact fun k hk hw => hmin _ (Nat.succ_lt_succ hk) (step hai haj hw)
    · exact fun b hb z hz k hk => hY b hb z hz k (Nat.lt_succ_of_le hk)
    · intro b hb z hz k hk hw
      rcases mem_insert.mp hb with rfl | hb
      · exact hmin _ (Nat.succ_lt_succ hk) (step hai hz hw)
      · exact hX b hb z hz k (by omega) hw

theorem separated_insert {X : Finset E} {a : E} (hx : L.Separated X)
    (hd : ∀ b ∈ X, Disjoint (L.supp a) (L.supp b)) : L.Separated (insert a X) := by
  intro b hb c hc hne
  rcases mem_insert.mp hb with rfl | hb' <;> rcases mem_insert.mp hc with rfl | hc'
  · exact (hne rfl).elim
  · exact hd c hc'
  · exact (hd b hb').symm
  · exact hx b hb' c hc' hne

variable (w : E → ℝ) (W : ℝ) (cl : V → C)

/-- All edges meeting two classes cost at least W. -/
def Crossing : Prop :=
  ∀ a ∈ F, ∀ i ∈ L.supp a, ∀ j ∈ L.supp a, cl i ≠ cl j → W ≤ w a

/-- The cost per step after reserving part of the weight for separation. -/
def StepBound : Prop :=
  ∀ i, ∑ a ∈ F.filter (fun a => i ∈ L.supp a),
    (L.supp a).card * exp (-3 * w a / 16) ≤ 1

/-- Only disjoint subfamilies need joint probability estimates. -/
def ActiveBound (B : Finset (Pair V G)) : Prop :=
  ∀ X ⊆ F, L.Separated X → prob B (L.Active X) ≤ exp (-7 * (∑ a ∈ X, w a) / 8)

private theorem route_end {B : Finset (Pair V G)} (hb : L.ActiveBound F w B)
    (X Y : Finset E) (hx : X ⊆ F) (hy : Y ⊆ F) (sx : L.Separated X)
    (sy : L.Separated Y) (i : V)
    (h : W ≤ ∑ a ∈ X, w a ∨ W ≤ ∑ a ∈ Y, w a) :
    prob B (L.Route F J X Y i) ≤
      exp (-W / 2 - 3 * ((∑ a ∈ X, w a) + ∑ a ∈ Y, w a) / 16) := by
  rcases le_total (∑ a ∈ X, w a) (∑ a ∈ Y, w a) with hle | hle
  · refine le_trans (prob_mono (fun _ _ hr => hr.2.1))
      ((hb Y hy sy).trans (exp_le_exp.mpr ?_))
    rcases h with h | h <;> linarith
  · refine le_trans (prob_mono (fun _ _ hr => hr.1))
      ((hb X hx sx).trans (exp_le_exp.mpr ?_))
    rcases h with h | h <;> linarith

private theorem route_bound {B : Finset (Pair V G)} (hb : L.ActiveBound F w B)
    (hw : ∀ a ∈ F, 0 ≤ w a) (hs : L.StepBound F w) (hc : L.Crossing F w W cl)
    (c : C) (hJ : ∀ j ∈ J, c ≠ cl j) (n : ℕ) (X Y : Finset E) (i : V)
    (hn : 2 * F.card ≤ X.card + Y.card + n)
    (hx : X ⊆ F) (hy : Y ⊆ F) (sx : L.Separated X) (sy : L.Separated Y)
    (h : c = cl i ∨ W ≤ ∑ a ∈ X, w a ∨ W ≤ ∑ a ∈ Y, w a) :
    prob B (L.Route F J X Y i) ≤
      exp (-W / 2 - 3 * ((∑ a ∈ X, w a) + ∑ a ∈ Y, w a) / 16) := by
  induction n using Nat.strong_induction_on generalizing X Y i with
  | h n ih =>
    by_cases hi : i ∈ J
    · exact L.route_end F J w W hb X Y hx hy sx sy i (h.resolve_left (hJ i hi))
    let d := -W / 2 - 3 * ((∑ a ∈ X, w a) + ∑ a ∈ Y, w a) / 16
    let A := L.choices F X i
    refine le_trans (prob_cover B _ A
      (fun a r => ∃ j ∈ L.supp a, L.Route F J Y (insert a X) j r)
      (L.route_step F J hi)) ?_
    calc
      _ ≤ ∑ a ∈ A, ((L.supp a).card * exp (-3 * w a / 16)) * exp d := by
        apply sum_le_sum
        intro a ha
        obtain ⟨haF, hai, hd⟩ := mem_filter.mp ha
        have hax : a ∉ X := fun hax => disjoint_left.mp (hd a hax) hai hai
        have hsub : insert a X ⊆ F := insert_subset haF hx
        have hadd := card_insert_of_notMem hax
        have hX := card_le_card hsub
        have hY := card_le_card hy
        have hsum : 0 ≤ ∑ b ∈ X, w b := sum_nonneg fun b h => hw b (hx h)
        refine le_trans (prob_cover B _ (L.supp a) (L.Route F J Y (insert a X))
          fun _ h => h) ?_
        rw [mul_assoc]
        calc
          _ ≤ ∑ _j ∈ L.supp a, exp (-3 * w a / 16) * exp d := by
            apply sum_le_sum
            intro j hj
            have hi' : c = cl j ∨ W ≤ ∑ b ∈ Y, w b ∨ W ≤ ∑ b ∈ insert a X, w b := by
              rw [sum_insert hax]
              rcases h with he | he | he
              · by_cases hcl : cl i = cl j
                · exact Or.inl (he.trans hcl)
                · exact Or.inr (Or.inr ((hc a haF i hai j hj hcl).trans
                    (le_add_of_nonneg_right hsum)))
              · exact Or.inr (Or.inr (he.trans (le_add_of_nonneg_left (hw a haF))))
              · exact Or.inr (Or.inl he)
            refine (ih (n-1) (by omega) Y (insert a X) j (by omega) hy hsub sy
              (L.separated_insert sx hd) hi').trans ?_
            rw [sum_insert hax, ← exp_add]
            dsimp [d]
            exact exp_le_exp.mpr (by linarith)
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ exp d := by
        rw [← sum_mul]
        have hsub : A ⊆ F.filter (fun a => i ∈ L.supp a) :=
          fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.1⟩
        exact mul_le_of_le_one_left (exp_pos d).le
          ((sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => by positivity)).trans (hs i))

/-- If no pin is in the starting class, every connection pays at least W.
No lower bound on the total number of edges or vertices is needed. -/
theorem collision_bound {B : Finset (Pair V G)} (hb : L.ActiveBound F w B)
    (hw : ∀ a ∈ F, 0 ≤ w a) (hs : L.StepBound F w) (hc : L.Crossing F w W cl)
    (v : V) (hJ : ∀ j ∈ J, cl v ≠ cl j) :
    prob B (L.Collision F J v) ≤ exp (-W / 2) := by
  refine le_trans (prob_mono (fun r _ h => L.collision_route F J v r h)) ?_
  simpa using L.route_bound F J w W cl hb hw hs hc (cl v) hJ (2 * F.card) ∅ ∅ v
    (by simp) (empty_subset _) (empty_subset _) (by simp [Separated])
    (by simp [Separated]) (Or.inl rfl)

#print axioms collision_bound
end System
end SentinelSwap
end
