import ErdosTransfer

/-!
# One rank word for all dimensions

The conditional theorem `linear_of_finite` takes a bound C(n+1) on the sum
of the two single-color maxima for some length-(n+1) word in each dimension.
It gives a single word with the same bound on every nonempty prefix, and the
two-sided estimate for `Erdos1183.f`. The maximal-chain lower bound is
unconditional. This file does not establish the probabilistic hypothesis
that supplies the finite words.

The proof uses a spare coordinate between successive blocks. This gives
exact superadditivity, even when a color is absent from a block. As C is
integral, each prefix that violates the bound contributes at least one
unit of excess. Counting those units preserves C in the infinite word.
For this step, finite estimates at an unbounded set of lengths suffice.
-/

set_option autoImplicit false

namespace LinearWord
open Finset
open Erdos1183 (Closed Band f)

noncomputable section

abbrev Word := ℕ → Bool
abbrev Coloring (n : ℕ) := Finset (Fin n) → Bool
abbrev Family (n : ℕ) := Finset (Finset (Fin n))

variable {n : ℕ}

/-- Empty families are permitted. Neither lattice endpoint is prescribed. -/
def Mono (c : Coloring n) (b : Bool) (F : Family n) : Prop :=
  Closed F ∧ ∀ S ∈ F, c S = b

/-- Maximum for a single color, including zero for a missing color. -/
def M (c : Coloring n) (b : Bool) : ℕ := by
  classical
  exact (univ.filter (Mono c b)).sup Finset.card

theorem card_le_M {c : Coloring n} {b : Bool} {F : Family n} (h : Mono c b F) :
    F.card ≤ M c b := by
  classical
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem M_attained (c : Coloring n) (b : Bool) :
    ∃ F : Family n, Mono c b F ∧ F.card = M c b := by
  classical
  have h : (univ.filter (Mono c b)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [Mono, Closed]⟩⟩
  obtain ⟨F, hF, he⟩ := Finset.exists_mem_eq_sup _ h Finset.card
  exact ⟨F, (mem_filter.mp hF).2, he.symm⟩

/-- The rank coloring in dimension n reads exactly the first n+1 positions. -/
def rank (w : Word) (n : ℕ) : Coloring n := fun S => w S.card

/-- The paired maximum, indexed by word length. The empty word has score zero. -/
def H (w : Word) : ℕ → ℕ
  | 0 => 0
  | n+1 => M (rank w n) true + M (rank w n) false

theorem H_agree {u v : Word} {k : ℕ} (h : ∀ i < k, u i = v i) : H u k = H v k := by
  cases k with
  | zero => rfl
  | succ k =>
    have hr : rank u k = rank v k := by
      funext S
      exact h S.card (Nat.lt_succ_of_le (by simpa using card_le_univ S))
    simp only [H, hr]

/-- Discard k entries. -/
def tail (w : Word) (k : ℕ) : Word := fun i => w (k+i)

@[simp] theorem tail_zero (w : Word) : tail w 0 = w := by
  funext i
  simp [tail]

/-! ## Concatenating sublattices -/

/-- Realize a maximum above base A, using the fresh coordinates Z. -/
private theorem attain_band {α : Type} [DecidableEq α] {k l : ℕ}
    (w : Word) (b : Bool) (A Z : Finset α) (ha : A.card = k) (hz : Z.card = l)
    (hd : Disjoint A Z) :
    ∃ F, Band (fun S => w S.card) b A (A ∪ Z) F ∧
      F.card = M (rank (tail w k) l) b := by
  obtain ⟨F, hF, hc⟩ := M_attained (rank (tail w k) l) b
  let e : Fin l → α := fun j => ((equivFinOfCardEq hz).symm j).val
  have he : Function.Injective e := by
    intro i j heq
    exact (equivFinOfCardEq hz).symm.injective (Subtype.ext heq)
  have hem : ∀ j, e j ∈ Z := fun j => ((equivFinOfCardEq hz).symm j).property
  have hw : ∀ i ≤ l, Erdos1183.Hom (fun S => w (A ∪ S).card) i Z (tail w k i) := by
    intro i _ S hs hi
    change w (A ∪ S).card = w (k+i)
    rw [card_union_of_disjoint (hd.mono_right hs), ha, hi]
  obtain ⟨hB, hcard⟩ := Erdos1183.embed (c := fun S => w S.card)
    he hem Subset.rfl hd hw hF.1 hF.2
  exact ⟨_, hB, hcard.trans hc⟩

/-- Every member of the first family lies in a fixed m-element set U.
Every member of the second contains a fixed (m+1)-element superset of U.
Thus all cross pairs are comparable and the two families are disjoint. -/
theorem M_superadditive (w : Word) (b : Bool) (m n : ℕ) :
    M (rank w m) b + M (rank (tail w (m+1)) n) b ≤ M (rank w (m+1+n)) b := by
  obtain ⟨A, B, ha, hb, hd, _⟩ := Erdos1183.splitGround
    (show (univ : Finset (Fin (m+1+n))).card = (m+1)+n by simp)
  obtain ⟨U, hu, hm⟩ := exists_subset_card_eq (show m ≤ A.card by omega)
  obtain ⟨F, hf, hcf⟩ := attain_band w b ∅ U card_empty hm (by simp)
  rw [empty_union] at hf
  rw [tail_zero] at hcf
  obtain ⟨G, hg, hcg⟩ := attain_band w b A B ha hb hd
  have hf' : Band (rank w (m+1+n)) b ∅ A F := by
    refine ⟨hf.1, ?_⟩
    intro S hs
    obtain ⟨hl, hr, hc⟩ := hf.2 S hs
    exact ⟨hl, hr.trans hu, hc⟩
  have hdis : Disjoint F G := by
    apply disjoint_left.mpr
    intro S hs ht
    have h₁ := card_le_card (hf.2 S hs).2.1
    have h₂ := card_le_card (hg.2 S ht).1
    omega
  have hfg := hf'.append hg (empty_subset A) subset_union_left
  rw [← hcf, ← hcg, ← card_union_of_disjoint hdis]
  exact card_le_M ⟨hfg.1, fun S hs => (hfg.2 S hs).2.2⟩

/-- Splitting after `a` positions gives two paired maxima whose sum is
at most the paired maximum of the full word. -/
theorem H_superadditive (w : Word) (a b : ℕ) :
    H w a + H (tail w a) b ≤ H w (a+b) := by
  cases a with
  | zero => simp [H]
  | succ m =>
    cases b with
    | zero => simp [H]
    | succ n =>
      rw [Nat.add_succ m.succ n]
      simp only [H]
      rw [Nat.add_add_add_comm]
      exact Nat.add_le_add (M_superadditive w true m n) (M_superadditive w false m n)

/-! ## Arbitrarily long words with all prefix bounds -/

/-- Every prefix through length s has the required bound. -/
def Good (C : ℕ) (w : Word) (s : ℕ) : Prop :=
  ∀ k ≤ s, H w k ≤ C*k

theorem Good.shorten {C s t : ℕ} {w : Word} (h : Good C w s) (ht : t ≤ s) :
    Good C w t := fun k hk => h k (hk.trans ht)

/-- If every word has a violating prefix of length at most s, repeated
removal of such prefixes gives at least q violations whenever q*s ≤ N.
The remaining block has length below s and contributes a deficit of at
most C*s. -/
private theorem excess {C s : ℕ} (bad : ∀ w : Word, ∃ k ≤ s, C*k < H w k)
    (N : ℕ) (w : Word) (q : ℕ) (hN : q*s ≤ N) :
    C*N + q ≤ H w N + C*s := by
  induction N using Nat.strong_induction_on generalizing w q with
  | h N ih =>
    by_cases hs : s ≤ N
    · obtain ⟨k, hk, hv⟩ := bad w
      have hk0 : k ≠ 0 := by
        intro he
        simp [he, H] at hv
      have hrest : (q-1)*s ≤ N-k := by
        cases q with
        | zero => simp
        | succ q =>
          rw [Nat.succ_mul] at hN
          rw [Nat.add_sub_cancel]
          omega
      have ht := ih (N-k) (by omega) (tail w k) (q-1) hrest
      have hsum := H_superadditive w k (N-k)
      rw [Nat.add_sub_of_le (hk.trans hs)] at hsum
      have hc : C*k + C*(N-k) = C*N := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (hk.trans hs)]
      omega
    · have hq : q = 0 := by
        cases q with
        | zero => rfl
        | succ q => rw [Nat.succ_mul] at hN; omega
      have := Nat.mul_le_mul_left C (show N ≤ s by omega)
      omega

/-- An estimate on whole words of unbounded length gives words with
every prefix estimate through any prescribed finite depth. -/
theorem good_of_unbounded {C : ℕ}
    (h : ∀ L : ℕ, ∃ N ≥ L, ∃ w : Word, H w N ≤ C*N) (s : ℕ) :
    ∃ w : Word, Good C w s := by
  by_contra hn
  have bad : ∀ w : Word, ∃ k ≤ s, C*k < H w k := by
    intro w
    by_contra he
    apply hn
    refine ⟨w, ?_⟩
    intro k hk
    exact le_of_not_gt (fun hv => he ⟨k, hk, hv⟩)
  let q := C*s+1
  obtain ⟨N, hN, w, hw⟩ := h (q*s)
  have he := excess bad N w q hN
  dsimp only [q] at he
  omega

/-! ## A branch through the tree of good prefixes -/

/-- A fixed prefix is viable if it admits arbitrarily long good extensions. -/
private def Viable (C : ℕ) (w : Word) (d : ℕ) : Prop :=
  ∀ s : ℕ, ∃ u : Word, (∀ i < d, w i = u i) ∧ Good C u s

/-- At least one of the two next colors preserves viability. -/
private theorem viable_step {C d : ℕ} {w : Word} (h : Viable C w d) :
    ∃ b : Bool, Viable C (Function.update w d b) (d+1) := by
  by_contra hn
  have hb (b : Bool) : ¬Viable C (Function.update w d b) (d+1) :=
    fun he => hn ⟨b, he⟩
  obtain ⟨s, hs⟩ := not_forall.mp (hb false)
  obtain ⟨t, ht⟩ := not_forall.mp (hb true)
  obtain ⟨v, hv, hg⟩ := h (max s t)
  have agree : ∀ i < d+1, Function.update w d (v d) i = v i := by
    intro i hi
    by_cases hid : i = d
    · subst i
      simp
    · rw [Function.update_of_ne hid]
      exact hv _ (by omega)
  cases he : v d with
  | false =>
    rw [he] at agree
    exact hs ⟨v, agree, hg.shorten (le_max_left _ _)⟩
  | true =>
    rw [he] at agree
    exact ht ⟨v, agree, hg.shorten (le_max_right _ _)⟩

/-- Build nested viable prefixes and read the color at each coordinate
from the first prefix in which that coordinate has been fixed. -/
theorem infinite_of_good {C : ℕ} (h : ∀ s : ℕ, ∃ w : Word, Good C w s) :
    ∃ w : Word, ∀ k : ℕ, H w k ≤ C*k := by
  have root : Viable C (fun _ => false) 0 := by
    intro s
    obtain ⟨w, hw⟩ := h s
    exact ⟨w, fun i hi => by omega, hw⟩
  let Node := fun d => {v : Word // Viable C v d}
  have next (d : ℕ) (v : Node d) :
      ∃ b : Bool, Viable C (Function.update v.val d b) (d+1) :=
    viable_step v.property
  choose color hc using next
  let path : ∀ d : ℕ, Node d :=
    Nat.rec (motive := Node) ⟨_, root⟩
      (fun d v => ⟨Function.update v.val d (color d v), hc d v⟩)
  have step (d i : ℕ) (hi : i < d) : (path (d+1)).val i = (path d).val i := by
    change Function.update (path d).val d (color d (path d)) i = _
    exact Function.update_of_ne hi.ne _ _
  let w : Word := fun i => (path (i+1)).val i
  have agree (d : ℕ) : ∀ i < d, w i = (path d).val i := by
    induction d with
    | zero => intro i hi; omega
    | succ d ih =>
      intro i hi
      by_cases hid : i = d
      · subst i
        rfl
      · have hi' : i < d := by omega
        exact (ih i hi').trans (step d i hi').symm
  refine ⟨w, ?_⟩
  intro k
  obtain ⟨u, hu, hg⟩ := (path k).property k
  have he : H w k = H u k :=
    H_agree (fun i hi => (agree k i hi).trans (hu i hi))
  exact he.le.trans (hg k le_rfl)

/-- The word witnessing the finite estimate may depend on the length.
This form also covers estimates valid only for sufficiently large lengths. -/
theorem one_word_of_unbounded {C : ℕ}
    (h : ∀ L : ℕ, ∃ N ≥ L, ∃ w : Word, H w N ≤ C*N) :
    ∃ w : Word, ∀ N : ℕ, H w N ≤ C*N :=
  infinite_of_good (good_of_unbounded h)

/-- In particular one may start with a bound for each positive length.
The empty word satisfies its bound automatically. -/
theorem one_word {C : ℕ} (h : ∀ N : ℕ, ∃ w : Word, H w N ≤ C*N) :
    ∃ w : Word, ∀ N : ℕ, H w N ≤ C*N :=
  one_word_of_unbounded (fun L => ⟨L, le_rfl, h L⟩)

/-! ## The original extremal function -/

/-- A full chain constructed by adjoining one new top set at each step. -/
private theorem full_chain {α : Type} [DecidableEq α] (V : Finset α) :
    ∃ F : Finset (Finset α), F.card = V.card+1 ∧ (∀ S ∈ F, S ⊆ V) ∧
      ∀ S ∈ F, ∀ T ∈ F, S ⊆ T ∨ T ⊆ S := by
  induction V using Finset.induction_on with
  | empty => exact ⟨{∅}, by simp, by simp, by simp⟩
  | insert a V ha ih =>
    obtain ⟨F, hc, hs, ht⟩ := ih
    have hnew : insert a V ∉ F := fun h => ha (hs _ h (mem_insert_self _ _))
    have hsub : ∀ S ∈ F, S ⊆ insert a V := fun S hS =>
      (hs S hS).trans (subset_insert _ _)
    refine ⟨insert (insert a V) F, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hnew, card_insert_of_notMem ha, hc]
    · intro S hS
      rcases mem_insert.mp hS with rfl|h
      · exact Subset.rfl
      · exact hsub S h
    · intro S hS T hT
      rcases mem_insert.mp hS with rfl|hS' <;> rcases mem_insert.mp hT with rfl|hT'
      · exact Or.inl Subset.rfl
      · exact Or.inr (hsub T hT')
      · exact Or.inl (hsub S hS')
      · exact ht S hS' T hT'

/-- Both color classes of a chain are closed under union and intersection. -/
theorem chain_paired (c : Coloring n) : n+1 ≤ M c true + M c false := by
  obtain ⟨F, hc, _, ht⟩ := full_chain (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at hc
  let part := fun b : Bool => F.filter (fun S => c S = b)
  have hm (b : Bool) : (part b).card ≤ M c b := by
    apply card_le_M
    refine ⟨?_, fun _ hs => (mem_filter.mp hs).2⟩
    intro S hs T hT
    rcases ht S (mem_filter.mp hs).1 T (mem_filter.mp hT).1 with h|h
    · rw [union_eq_right.mpr h, inter_eq_left.mpr h]
      exact ⟨hT, hs⟩
    · rw [union_eq_left.mpr h, inter_eq_right.mpr h]
      exact ⟨hs, hT⟩
  have hparts : F = part true ∪ part false := by
    ext S
    cases h : c S <;> simp [part, h]
  calc
    n+1 = F.card := hc.symm
    _ = (part true ∪ part false).card := congrArg Finset.card hparts
    _ ≤ (part true).card + (part false).card := card_union_le _ _
    _ ≤ M c true + M c false := Nat.add_le_add (hm true) (hm false)

/-- In natural-number division, (n+2)/2 is the ceiling of (n+1)/2. -/
theorem chain_lower (n : ℕ) : (n+2)/2 ≤ f n := by
  apply Erdos1183.guaranteed_iff.mp
  intro c
  have large : ∃ b : Bool, (n+2)/2 ≤ M c b := by
    have h := chain_paired c
    by_cases ht : (n+2)/2 ≤ M c true
    · exact ⟨true, ht⟩
    · exact ⟨false, by omega⟩
  obtain ⟨b, hb⟩ := large
  obtain ⟨F, hf, hc⟩ := M_attained c b
  exact ⟨b, F, card_pos.mp (by omega), hf.1, hf.2, hb.trans hc.ge⟩

/-- Apply the guarantee defining f to one coloring. -/
theorem f_le_paired (c : Coloring n) : f n ≤ M c true + M c false := by
  obtain ⟨b, F, _, hf, hm, hs⟩ :=
    Erdos1183.guaranteed_iff.mpr (le_refl (f n)) c
  have h : F.card ≤ M c b := card_le_M ⟨hf, hm⟩
  cases b <;> omega

/-! ## Finite input and conclusion -/

/-- A rank coloring specified by a genuinely finite table of colors. -/
def rankFin (u : Fin (n+1) → Bool) : Coloring n :=
  fun S => u ⟨S.card, Nat.lt_succ_of_le (by simpa using card_le_univ S)⟩

/-- The only finite input, with one constant for all dimensions. -/
def FiniteLinear (C : ℕ) : Prop :=
  ∀ n : ℕ, ∃ u : Fin (n+1) → Bool,
    M (rankFin u) true + M (rankFin u) false ≤ C*(n+1)

theorem finite_input {C : ℕ} (h : FiniteLinear C) :
    ∀ N : ℕ, ∃ w : Word, H w N ≤ C*N := by
  intro N
  cases N with
  | zero => exact ⟨fun _ => false, by simp [H]⟩
  | succ n =>
    obtain ⟨u, hu⟩ := h n
    let w : Word := fun i => if hi : i < n+1 then u ⟨i, hi⟩ else false
    have he : rank w n = rankFin u := by
      funext S
      have hi : S.card < n+1 := Nat.lt_succ_of_le (by simpa using card_le_univ S)
      simp [rank, w, hi, rankFin]
    refine ⟨w, ?_⟩
    rw [H, he]
    exact hu

/-- A single infinite word gives the paired estimate in all dimensions.
The chain bound and the upper estimate concern the original f, which
quantifies over arbitrary colorings of the Boolean lattice. -/
theorem linear_of_finite {C : ℕ} (h : FiniteLinear C) :
    ∃ w : Word, ∀ n : ℕ,
      M (rank w n) true + M (rank w n) false ≤ C*(n+1) ∧
      (n+2)/2 ≤ f n ∧ f n ≤ C*(n+1) := by
  obtain ⟨w, hw⟩ := one_word (finite_input h)
  exact ⟨w, fun n =>
    ⟨hw (n+1), chain_lower n, (f_le_paired (rank w n)).trans (hw (n+1))⟩⟩

/-- A formulation of linear growth with explicit integer comparisons
in positive dimensions. -/
theorem order_of_finite {C : ℕ} (h : FiniteLinear C) (n : ℕ) (hn : 1 ≤ n) :
    n ≤ 2*f n ∧ f n ≤ (2*C)*n := by
  obtain ⟨_, hw⟩ := linear_of_finite h
  obtain ⟨_, hlo, hhi⟩ := hw n
  refine ⟨by omega, hhi.trans ?_⟩
  rw [Nat.mul_comm 2 C, Nat.mul_assoc]
  exact Nat.mul_le_mul_left C (by omega)

#print axioms M_superadditive
#print axioms H_superadditive
#print axioms one_word_of_unbounded
#print axioms one_word
#print axioms chain_lower
#print axioms linear_of_finite
#print axioms order_of_finite

end
end LinearWord

