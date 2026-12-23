import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.List.Basic

/-!
# Deterministic budgets for a stage of deferred signing

This is the online rule in Section 2 of the stage law. A row has cap
`C = 2^b`. Its remaining multiplicative budget is `C` divided by the product
of the larger of the two oriented gains at each ancestral level. Dividing
by a single maximum for the entire earlier sibling list is essential.

A plan is an ordered forest. In `snoc a d`, `a` consists of all the earlier
siblings and `d` is a single new child, itself a plan. Starting every row at
the root is harmless for a support contained in a smaller block, since the
extra earlier siblings contribute only factors of one. Sites outside the
support cannot trigger the row. The priority list can have arbitrary labels.

The results are pointwise in the raw signs, over any linearly ordered field.
`Stage.simultaneous_bound` proves (1). Theorems `Stage.prefix_witness` and
`Stage.deferral_certificate` prove the equivalence and the certificate (6).
`Stage.Visit.local_witness` and `Row.witness_count` give a list independent
of the raw signs, bounded by support size times two to the block depth.
`Stage.keep_predictable` and `Stage.keep_reverse` are the deterministic
inputs to reverse-order integration. The raw exclusion is invariant under
reversal and forces a strict predecessor for a deferral at a local row.

No independence, probability bound or asymptotic hypothesis is used.
Instantiating the depth bound for a specific hierarchy is separate.
-/

set_option autoImplicit false

namespace StageBudgets

variable {V I K : Type} [Field K] [LinearOrder K]

/-- A raw bit encodes a sign. A deferred output is `none`. -/
abbrev Output (V : Type) := V × Option Bool

/-- Interpret a bit as a sign and a deferral as zero. -/
def value (K : Type) [Field K] : Option Bool → K
  | none => 0
  | some true => 1
  | some false => -1

/-- Earlier siblings are grouped by level, nearest level first. -/
abbrev History (V : Type) := List (List (Output V))

/-- Flatten a history in the actual chronological order. -/
def past (h : History V) : List (Output V) := h.reverse.flatten

@[simp] theorem past_cons (u : List (Output V)) (h : History V) :
    past (u :: h) = past h ++ u := by simp [past]

inductive Plan (V : Type) where
  | empty
  | leaf (v : V)
  | snoc (earlier child : Plan V)

def Plan.sites : Plan V → List V
  | .empty => []
  | .leaf v => [v]
  | .snoc a d => a.sites ++ d.sites

/-- Upper bound on the number of sibling groups along a path. -/
def Plan.depth : Plan V → ℕ
  | .empty | .leaf _ => 0
  | .snoc a d => max a.depth (d.depth + 1)

/-- Enumerate possible orientations independently of the raw signs. -/
def orientations : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (orientations n).map (false :: ·) ++ (orientations n).map (true :: ·)

theorem count_orientations (n : ℕ) : (orientations n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [orientations, ih, pow_succ, Nat.mul_two]

theorem mem_orientations (s : List Bool) (n : ℕ) :
    s ∈ orientations n ↔ s.length = n := by
  induction n generalizing s with
  | zero => simp [orientations]
  | succ n ih =>
    cases s with
    | nil => simp [orientations]
    | cons b s => cases b <;> simp [orientations, ih]

structure Row (V K : Type) [Field K] [LinearOrder K] where
  cap : K
  initial : 1 ≤ cap
  support : V → Bool
  coeff : V → K
  bounds : ∀ v, -1 < coeff v ∧ coeff v < 1

namespace Row

variable (r : Row V K)

/-- For the two orientations, use opposite signs of the same coefficient. -/
def factor (s : Bool) (o : Output V) : K :=
  if r.support o.1 then
    match o.2 with
    | none => 1
    | some b => 1 + (if b = s then r.coeff o.1 else -r.coeff o.1)
  else 1

theorem factor_formula (s : Bool) (o : Output V) :
    r.factor s o = 1 + value K (some s) *
      (if r.support o.1 then r.coeff o.1 else 0) * value K o.2 := by
  rcases o with ⟨v, z⟩
  cases h : r.support v <;> cases s <;> cases z with
  | none => simp [factor, h, value]
  | some b => cases b <;> simp [factor, h, value]

theorem factor_bounds [IsStrictOrderedRing K] (s : Bool) (o : Output V) :
    0 < r.factor s o ∧ r.factor s o < 2 := by
  have aux (a : K) (ha : -1 < a) (hb : a < 1) : 0 < 1 + a ∧ 1 + a < 2 := by
    constructor
    · simpa [add_comm] using add_lt_add_right ha 1
    · simpa [add_comm, one_add_one_eq_two] using add_lt_add_right hb 1
  rcases o with ⟨v, _ | b⟩
  · simp [factor]
  obtain ⟨ha, hb⟩ := r.bounds v
  by_cases hv : r.support v = true
  · by_cases he : b = s
    · simpa [factor, hv, he] using aux _ ha hb
    · simpa [factor, hv, he] using aux (-(r.coeff v)) (neg_lt_neg hb)
        (by simpa using neg_lt_neg ha)
  · simp [factor, hv]

/-- Product over a single block, with a common orientation. -/
def gain (s : Bool) : List (Output V) → K
  | [] => 1
  | o :: u => r.factor s o * gain s u

theorem gain_pos [IsStrictOrderedRing K] (s : Bool) (u : List (Output V)) : 0 < r.gain s u := by
  induction u with
  | nil => exact zero_lt_one
  | cons o u ih => exact mul_pos (r.factor_bounds s o).1 ih

theorem gain_append (s : Bool) (u w : List (Output V)) :
    r.gain s (u ++ w) = r.gain s u * r.gain s w := by
  induction u with
  | nil => simp [gain]
  | cons o u ih => simp [gain, ih, mul_assoc]

def peak (u : List (Output V)) : K := max (r.gain false u) (r.gain true u)

theorem gain_le_peak (s : Bool) (u : List (Output V)) : r.gain s u ≤ r.peak u := by
  cases s
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem peak_pos [IsStrictOrderedRing K] (u : List (Output V)) : 0 < r.peak u :=
  lt_of_lt_of_le (r.gain_pos false u) (r.gain_le_peak false u)

/-- The denominator of the propagated budget. -/
def charge : History V → K
  | [] => 1
  | u :: h => r.peak u * charge h

theorem charge_pos [IsStrictOrderedRing K] (h : History V) : 0 < r.charge h := by
  induction h with
  | nil => exact zero_lt_one
  | cons u h ih => exact mul_pos (r.peak_pos u) ih

def room (h : History V) : K := r.cap / r.charge h

@[simp] theorem room_nil : r.room [] = r.cap := by simp [room, charge]

/-- The multiplicative version of (5). -/
theorem room_cons (u : List (Output V)) (h : History V) :
    r.room (u :: h) = r.room h / r.peak u := by
  simp only [room, charge, div_mul_eq_div_div_swap]

theorem room_unaffected (h : History V)
    (hs : ∀ o ∈ past h, r.support o.1 = false) : r.room h = r.cap := by
  induction h with
  | nil => exact r.room_nil
  | cons u h ih =>
    rw [past_cons] at hs
    have hu (s : Bool) : r.gain s u = 1 := by
      have hm : ∀ o ∈ u, r.support o.1 = false :=
        fun o ho => hs o (List.mem_append_right _ ho)
      clear hs
      induction u with
      | nil => rfl
      | cons o u hu =>
        have he := hm o List.mem_cons_self
        have ht := hu (fun w hw => hm w (List.mem_cons_of_mem _ hw))
        simp [gain, factor, he, ht]
    rw [room_cons, ih (fun o ho => hs o (List.mem_append_left _ ho))]
    simp [peak, hu]

/-- Product for specified orientations, one per sibling group. Only
orientation lists of matching length are used as witnesses. -/
def weight : History V → List Bool → K
  | [], _ => 1
  | _ :: _, [] => 1
  | u :: h, s :: ss => r.gain s u * weight h ss

theorem weight_le [IsStrictOrderedRing K] (h : History V) (ss : List Bool)
    (hlen : ss.length = h.length) :
    r.weight h ss ≤ r.charge h := by
  induction h generalizing ss with
  | nil => simp [charge, weight]
  | cons u h ih =>
    cases ss with
    | nil => simp at hlen
    | cons s ss =>
      have ht := ih ss (Nat.succ.inj hlen)
      exact (mul_le_mul_of_nonneg_left ht (r.gain_pos s u).le).trans
        (mul_le_mul_of_nonneg_right (r.gain_le_peak s u) (r.charge_pos h).le)

theorem attain (h : History V) :
    ∃ ss ∈ orientations h.length, r.weight h ss = r.charge h := by
  induction h with
  | nil => exact ⟨[], by simp [orientations], rfl⟩
  | cons u h ih =>
    obtain ⟨ss, hss, he⟩ := ih
    have hm (b : Bool) : b :: ss ∈ orientations (u :: h).length := by
      rw [mem_orientations] at hss ⊢
      simp [hss]
    rcases le_total (r.gain false u) (r.gain true u) with hl | hl
    · exact ⟨true :: ss, hm true, by simp [weight, he, charge, peak, max_eq_right hl]⟩
    · exact ⟨false :: ss, hm false, by simp [weight, he, charge, peak, max_eq_left hl]⟩

/-- Strict inequality is necessary. A budget exactly two admits either sign. -/
theorem tight_iff_witness [IsStrictOrderedRing K] (h : History V) :
    r.room h < 2 ↔ ∃ ss ∈ orientations h.length, r.cap / 2 < r.weight h ss := by
  have eqv : r.room h < 2 ↔ r.cap / 2 < r.charge h := by
    rw [room, div_lt_iff₀ (r.charge_pos h), div_lt_iff₀ zero_lt_two, mul_comm]
  rw [eqv]
  constructor
  · intro ht
    obtain ⟨ss, hs, he⟩ := r.attain h
    exact ⟨ss, hs, he.symm ▸ ht⟩
  · rintro ⟨ss, hs, ht⟩
    exact ht.trans_le (r.weight_le h ss ((mem_orientations _ _).mp hs))

end Row

/-- The order specifies which label wins a tie. Extra metadata such as the
scale or row family can be carried by the label type. -/
structure Stage (V I K : Type) [Field K] [LinearOrder K] where
  row : I → Row V K
  «priority» : List I

namespace Stage

variable (S : Stage V I K)

/-- The first offending row is chosen without seeing the current raw bit. -/
def blame (h : History V) (v : V) : Option I :=
  S.priority.find? (fun i => (S.row i).support v && decide ((S.row i).room h < 2))

def sign (x : V → Bool) (h : History V) (v : V) : Option Bool :=
  if (S.blame h v).isSome then none else some (x v)

theorem deferred_iff (x : V → Bool) (h : History V) (v : V) :
    S.sign x h v = none ↔
      ∃ i ∈ S.priority, (S.row i).support v = true ∧ (S.row i).room h < 2 := by
  simp [sign, blame]

theorem responsible [IsStrictOrderedRing K] {h : History V} {v : V} {i : I}
    (hi : S.blame h v = some i) :
    i ∈ S.priority ∧ (S.row i).support v = true ∧
      ∃ ss ∈ orientations h.length, (S.row i).cap / 2 < (S.row i).weight h ss := by
  unfold blame at hi
  refine ⟨List.mem_of_find?_eq_some hi, ?_⟩
  rw [← Row.tight_iff_witness]
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.find?_some hi

theorem deferred_iff_witness [IsStrictOrderedRing K] (x : V → Bool) (h : History V) (v : V) :
    S.sign x h v = none ↔ ∃ i ∈ S.priority, (S.row i).support v = true ∧
      ∃ ss ∈ orientations h.length, (S.row i).cap / 2 < (S.row i).weight h ss := by
  simp only [deferred_iff, Row.tight_iff_witness]

/-- At each new child the gain of *all* previous siblings is used together. -/
def run (x : V → Bool) : Plan V → History V → List (Output V)
  | .empty, _ => []
  | .leaf v, h => [(v, S.sign x h v)]
  | .snoc a d, h =>
      let u := run x a h
      u ++ run x d (u :: h)

theorem run_sites (x : V → Bool) (t : Plan V) (h : History V) :
    (S.run x t h).map Prod.fst = t.sites := by
  induction t generalizing h with
  | empty => rfl
  | leaf v => rfl
  | snoc a d ha hd => simp [run, Plan.sites, ha, hd]

section Bound

variable [IsStrictOrderedRing K] {i : I}

theorem leaf_bound (hi : i ∈ S.priority) (x : V → Bool) (h : History V)
    (hh : 1 ≤ (S.row i).room h) (v : V) (s : Bool) :
    (S.row i).factor s (v, S.sign x h v) ≤ (S.row i).room h := by
  by_cases hv : (S.row i).support v = true
  · rcases lt_or_ge ((S.row i).room h) 2 with ht | ht
    · have he := (S.deferred_iff x h v).mpr ⟨i, hi, hv, ht⟩
      simpa [Row.factor, he] using hh
    · exact ((S.row i).factor_bounds s _).2.le.trans ht
  · simpa [Row.factor, hv] using hh

/-- Both oriented bounds on the earlier children provide a valid budget
for the next child. -/
theorem child_budget (h : History V) (u : List (Output V))
    (hu : ∀ s, (S.row i).gain s u ≤ (S.row i).room h) :
    1 ≤ (S.row i).room (u :: h) := by
  rw [Row.room_cons, one_le_div ((S.row i).peak_pos u)]
  exact max_le (hu false) (hu true)

/-- The bound holds for each competing row separately, even if a different
row wins the tie at some or all deferred sites. -/
theorem run_bound (hi : i ∈ S.priority) (x : V → Bool) (t : Plan V)
    (h : History V) (hh : 1 ≤ (S.row i).room h) (s : Bool) :
    (S.row i).gain s (S.run x t h) ≤ (S.row i).room h := by
  induction t generalizing h s with
  | empty => exact hh
  | leaf v => simpa [run, Row.gain] using S.leaf_bound hi x h hh v s
  | snoc a d ha hd =>
    let u := S.run x a h
    have hc := S.child_budget (i := i) h u (ha h hh)
    rw [run, Row.gain_append]
    calc
      _ ≤ (S.row i).peak u * (S.row i).room (u :: h) :=
        mul_le_mul ((S.row i).gain_le_peak s u) (hd _ hc s)
          ((S.row i).gain_pos s _).le ((S.row i).peak_pos u).le
      _ = (S.row i).room h := by
        rw [Row.room_cons, mul_div_cancel₀ _ ((S.row i).peak_pos u).ne']

/-- Both signs of every listed row satisfy (1). -/
theorem simultaneous_bound (x : V → Bool) (t : Plan V) :
    ∀ i ∈ S.priority, ∀ s, (S.row i).gain s (S.run x t []) ≤ (S.row i).cap := by
  intro i hi s
  simpa using S.run_bound hi x t [] (by simpa using (S.row i).initial) s

end Bound

/-- A visit records the exact history reaching a leaf. Its constructors
follow the plan, with one new sibling group on each descent into a child. -/
inductive Visit (x : V → Bool) : Plan V → History V → V → History V → Prop where
  | leaf (v : V) (h : History V) : Visit x (.leaf v) h v h
  | earlier {a d : Plan V} {h k : History V} {v : V} :
      Visit x a h v k → Visit x (.snoc a d) h v k
  | child {a d : Plan V} {h k : History V} {v : V} :
      Visit x d (S.run x a h :: h) v k → Visit x (.snoc a d) h v k

variable {S} {x : V → Bool} {t : Plan V} {h k : History V} {v : V}

theorem Visit.prefix (p : S.Visit x t h v k) :
    ∃ w, past h ++ S.run x t h = past k ++ (v, S.sign x k v) :: w := by
  induction p with
  | leaf v h => exact ⟨[], rfl⟩
  | @earlier a d h k v _ ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w ++ S.run x d (S.run x a h :: h), ?_⟩
    rw [run, ← List.append_assoc, hw, List.append_assoc, List.cons_append]
  | child _ ih =>
    simpa only [run, past_cons, List.append_assoc] using ih

theorem Visit.length_le (p : S.Visit x t h v k) : k.length ≤ h.length + t.depth := by
  induction p with
  | leaf v h => exact le_rfl
  | earlier _ ih => simp only [Plan.depth]; omega
  | child _ ih => simp only [Plan.depth, List.length_cons] at *; omega

theorem Visit.budget [IsStrictOrderedRing K] (p : S.Visit x t h v k)
    {i : I} (hi : i ∈ S.priority) (hh : 1 ≤ (S.row i).room h) :
    1 ≤ (S.row i).room k := by
  induction p with
  | leaf => exact hh
  | earlier _ ih => exact ih hh
  | @child a d h k v _ ih =>
    exact ih (S.child_budget h _ (S.run_bound hi x a h hh))

/-- Every output position has a visit with exactly the prescribed prefix,
even for plans in which a site name occurs several times. -/
theorem visit_of_split {z : Option Bool} {u w : List (Output V)}
    (e : S.run x t h = u ++ (v, z) :: w) :
    ∃ k, S.Visit x t h v k ∧ past k = past h ++ u ∧ z = S.sign x k v := by
  induction t generalizing h u w with
  | empty => simp [run] at e
  | leaf a =>
    cases u with
    | nil =>
      simp [run] at e
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      exact ⟨h, .leaf _ _, by simp, rfl⟩
    | cons o u => simp [run] at e
  | snoc a d ha hd =>
    rw [run] at e
    rcases List.append_eq_append_iff.mp e with ⟨b, rfl, eb⟩ | ⟨b, hb, eb⟩
    · obtain ⟨k, pk, hk, hz⟩ := hd eb
      exact ⟨k, .child pk, by simpa [List.append_assoc] using hk, hz⟩
    · cases b with
      | nil =>
        simp only [List.append_nil] at hb
        obtain ⟨k, pk, hk, hz⟩ := hd (u := []) eb.symm
        exact ⟨k, .child pk, by simpa [hb] using hk, hz⟩
      | cons o b =>
        rw [List.cons_append, List.cons.injEq] at eb
        obtain ⟨rfl, rfl⟩ := eb
        obtain ⟨k, pk, hk, hz⟩ := ha hb
        exact ⟨k, .earlier pk, hk, hz⟩

/-- At *any* pivot the history is the strict prefix, all budgets are
nonnegative in log units, and deferral is equivalent to (6) for some
competing row with exactly one orientation per group. -/
theorem prefix_witness [IsStrictOrderedRing K] {z : Option Bool} {u w : List (Output V)}
    (e : S.run x t [] = u ++ (v, z) :: w) :
    ∃ k, S.Visit x t [] v k ∧ past k = u ∧ k.length ≤ t.depth ∧
      (∀ i ∈ S.priority, 1 ≤ (S.row i).room k) ∧
      (z = none ↔ ∃ i ∈ S.priority, (S.row i).support v = true ∧
        ∃ ss ∈ orientations k.length, (S.row i).cap / 2 < (S.row i).weight k ss) := by
  obtain ⟨k, p, hk, rfl⟩ := visit_of_split e
  refine ⟨k, p, hk, by simpa using p.length_le, ?_, S.deferred_iff_witness x k v⟩
  intro i hi
  exact p.budget hi (by simpa using (S.row i).initial)

theorem Visit.extends_history (p : S.Visit x t h v k) :
    ∃ g, k = g ++ h := by
  induction p with
  | leaf => exact ⟨[], rfl⟩
  | earlier _ ih => exact ih
  | @child a d h k v _ ih =>
    obtain ⟨g, rfl⟩ := ih
    exact ⟨g ++ [S.run x a h], by simp⟩

theorem run_congr (S : Stage V I K) {y : V → Bool}
    (he : ∀ a ∈ t.sites, x a = y a) (h : History V) : S.run x t h = S.run y t h := by
  induction t generalizing h with
  | empty => rfl
  | leaf v => simp [run, sign, he v (by simp [Plan.sites])]
  | snoc a d ha hd =>
    have ea := ha (fun v hv => he v (List.mem_append_left _ hv)) h
    have ed := hd (fun v hv => he v (List.mem_append_right _ hv))
    simp only [run, ea, ed]

/-- Replacing any signs beyond the strict prefix preserves the full history
and therefore also the identity of the responsible row. -/
theorem Visit.replay (p : S.Visit x t h v k) {y : V → Bool}
    (he : ∀ o ∈ past k, x o.1 = y o.1) : S.Visit y t h v k := by
  induction p with
  | leaf => exact .leaf _ _
  | earlier _ ih => exact .earlier (ih he)
  | @child a d h k v q ih =>
    apply Visit.child
    have ha : ∀ b ∈ a.sites, x b = y b := by
      intro b hb
      rw [← S.run_sites x a h] at hb
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hb
      apply he o
      obtain ⟨g, hg⟩ := q.extends_history
      rw [hg]
      simp only [past, List.reverse_append, List.flatten_append, List.reverse_cons,
        List.flatten_cons, List.flatten_nil, List.append_nil]
      exact List.mem_append_left _ (List.mem_append_right _ ho)
    rw [← S.run_congr ha h]
    exact ih he

/-- Changing raw bits at and after the pivot preserves the preceding outputs
and the pivot's deferral decision. -/
theorem predictable {y : V → Bool} {u w : List (Output V)} {z : Option Bool}
    (e : S.run x t [] = u ++ (v, z) :: w) (he : ∀ o ∈ u, x o.1 = y o.1) :
    ∃ w', S.run y t [] = u ++ (v, z.map (fun _ => y v)) :: w' := by
  obtain ⟨k, p, hk, rfl⟩ := visit_of_split e
  change past k = u at hk
  subst u
  obtain ⟨w', ew⟩ := (p.replay he).prefix
  have hs : (S.sign x k v).map (fun _ => y v) = S.sign y k v := by
    unfold sign
    split <;> rfl
  rw [hs]
  exact ⟨w', ew⟩

end Stage

/-- Reverse a nonzero output and keep the deferred output at zero. -/
def flip (o : Output V) : Output V := (o.1, o.2.map Bool.not)

theorem Row.factor_flip (r : Row V K) (s : Bool) (o : Output V) :
    r.factor s (flip o) = r.factor (!s) o := by
  rcases o with ⟨v, _ | b⟩
  · rfl
  cases b <;> cases s <;> rfl

theorem Row.gain_flip (r : Row V K) (s : Bool) (u : List (Output V)) :
    r.gain s (u.map flip) = r.gain (!s) u := by
  induction u with
  | nil => rfl
  | cons o u ih => simp [gain, factor_flip, ih]

theorem Row.peak_flip (r : Row V K) (u : List (Output V)) :
    r.peak (u.map flip) = r.peak u := by
  simp only [peak, gain_flip, Bool.not_false, Bool.not_true, max_comm]

namespace Stage

variable (S : Stage V I K)

/-- Equivariance even when the incoming histories differ, provided the
incoming multiplicative budgets agree. -/
theorem reverse_run (x : V → Bool) (t : Plan V) {h j : History V}
    (he : ∀ i, (S.row i).room j = (S.row i).room h) :
    S.run (fun v => !(x v)) t j = (S.run x t h).map flip := by
  induction t generalizing h j with
  | empty => rfl
  | leaf v =>
    have hb : S.blame j v = S.blame h v := by simp only [blame, he]
    simp only [run, List.map_cons, List.map_nil, flip, sign, hb]
    split <;> rfl
  | snoc a d ha hd =>
    rw [run, run, ha he, List.map_append]
    apply congrArg (List.append _)
    apply hd
    intro i
    rw [Row.room_cons, Row.room_cons, Row.peak_flip, he]

/-- In a single block only the raw signs in that block must be reversed.
The preceding history is kept fixed. -/
theorem reverse_block {x y : V → Bool} (t : Plan V) (h : History V)
    (hy : ∀ v ∈ t.sites, y v = !(x v)) :
    S.run y t h = (S.run x t h).map flip := by
  rw [S.run_congr (y := fun v => !(x v)) hy h]
  exact S.reverse_run x t (fun _ => rfl)

end Stage

/-! ## Number and localization of possible witnesses -/

/-- Discard the outputs but retain every site and every group boundary. -/
def labels (h : History V) : List (List V) := h.map (List.map Prod.fst)

@[simp] theorem labels_cons (u : List (Output V)) (h : History V) :
    labels (u :: h) = u.map Prod.fst :: labels h := rfl

@[simp] theorem past_append (g h : History V) : past (g ++ h) = past h ++ past g := by
  simp [past]

namespace Row

variable (r : Row V K)

/-- The entire list of candidate triples (pivot, sibling groups,
orientations) is fixed before the raw assignment. -/
def table : Plan V → List (List V) → List (V × List (List V) × List Bool)
  | .empty, _ => []
  | .leaf v, g =>
      if r.support v then (orientations g.length).map (fun ss => (v, g, ss)) else []
  | .snoc a d, g => table a g ++ table d (a.sites :: g)

theorem table_bound (t : Plan V) (g : List (List V)) :
    (r.table t g).length ≤ (t.sites.filter r.support).length * 2 ^ (g.length + t.depth) := by
  induction t generalizing g with
  | empty => simp [table, Plan.sites]
  | leaf v => cases he : r.support v <;> simp [table, he, Plan.sites, Plan.depth, count_orientations]
  | snoc a d ha hd =>
    rw [table, List.length_append, Plan.sites, List.filter_append, List.length_append, Nat.add_mul]
    apply Nat.add_le_add
    · refine (ha g).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_))
      simp only [Plan.depth]
      omega
    · refine (hd (a.sites :: g)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_))
      simp only [Plan.depth, List.length_cons]
      omega

/-- Starting at the designated block charges only its internal depth. -/
theorem witness_count (t : Plan V) :
    (r.table t []).length ≤ (t.sites.filter r.support).length * 2 ^ t.depth := by
  simpa using r.table_bound t []

theorem room_local (g h : History V) (hs : ∀ o ∈ past h, r.support o.1 = false) :
    r.room (g ++ h) = r.room g := by
  induction g with
  | nil => simpa using r.room_unaffected h hs
  | cons u g ih => rw [List.cons_append, room_cons, room_cons, ih]

end Row

namespace Stage

variable {S : Stage V I K} {x : V → Bool} {t : Plan V} {h k : History V} {v : V}

/-- Strip the incoming history from a visit. Every orientation of the
remaining groups occurs at that pivot in the predetermined list. -/
theorem Visit.in_table (p : S.Visit x t h v k) (r : Row V K) (hv : r.support v = true) :
    ∃ g, k = g ++ h ∧ ∀ b : History V, ∀ ss ∈ orientations (g ++ b).length,
      (v, labels (g ++ b), ss) ∈ r.table t (labels b) := by
  induction p with
  | leaf v h =>
    refine ⟨[], rfl, ?_⟩
    intro b ss hs
    simp only [List.nil_append] at hs ⊢
    rw [Row.table, if_pos hv]
    exact List.mem_map.mpr ⟨ss, by simpa [labels] using hs, rfl⟩
  | earlier _ ih =>
    obtain ⟨g, hg, hg'⟩ := ih hv
    exact ⟨g, hg, fun b ss hs => List.mem_append_left _ (hg' b ss hs)⟩
  | @child a d h k v _ ih =>
    obtain ⟨g, hg, hg'⟩ := ih hv
    refine ⟨g ++ [S.run x a h], by simpa using hg, ?_⟩
    intro b ss hs
    rw [Row.table]
    apply List.mem_append_right
    simp only [List.append_assoc, List.singleton_append] at hs ⊢
    simpa only [labels_cons, S.run_sites] using hg' (S.run x a h :: b) ss hs

/-- For a responsible row, membership and the strict product witness both
hold in the table of its own introduction block, regardless of how many
levels occur above that block. -/
theorem Visit.local_witness [IsStrictOrderedRing K] (p : S.Visit x t h v k) {i : I}
    (hi : S.blame k v = some i)
    (hpast : ∀ o ∈ past h, (S.row i).support o.1 = false) :
    i ∈ S.priority ∧ (S.row i).support v = true ∧
      ∃ g ss, k = g ++ h ∧ (v, labels g, ss) ∈ (S.row i).table t [] ∧
        ss.length = g.length ∧ (S.row i).cap / 2 < (S.row i).weight g ss := by
  obtain ⟨hm, hv, ht⟩ := S.responsible hi
  obtain ⟨g, hg, mem⟩ := p.in_table (S.row i) hv
  rw [← Row.tight_iff_witness, hg, Row.room_local _ _ _ hpast, Row.tight_iff_witness] at ht
  obtain ⟨ss, hs, hw⟩ := ht
  specialize mem [] ss (by simpa using hs)
  exact ⟨hm, hv, g, ss, hg, by simpa [labels] using mem, (mem_orientations _ _).mp hs, hw⟩

end Stage

/-! ## Raw witnesses and strict predecessors -/

/-- Use raw signs in a predetermined grouping of the sites. -/
def rawHistory (x : V → Bool) (G : List (List V)) : History V :=
  G.map (List.map (fun v => (v, some (x v))))

theorem Row.gain_raw (r : Row V K) (s : Bool) (x : V → Bool) (u : List (Output V))
    (ha : ∀ o ∈ u, r.support o.1 = true → o.2 = some (x o.1)) :
    r.gain s u = r.gain s ((u.map Prod.fst).map (fun v => (v, some (x v)))) := by
  induction u with
  | nil => rfl
  | cons o u ih =>
    have ht := ih (fun a h => ha a (List.mem_cons_of_mem _ h))
    rw [List.map_cons, List.map_cons, gain, gain, ht]
    by_cases hs : r.support o.1 = true
    · simp [factor, ha o List.mem_cons_self hs]
    · simp [factor, hs]

theorem Row.weight_raw (r : Row V K) (x : V → Bool) (g : History V) (ss : List Bool)
    (ha : ∀ o ∈ past g, r.support o.1 = true → o.2 = some (x o.1)) :
    r.weight g ss = r.weight (rawHistory x (labels g)) ss := by
  induction g generalizing ss with
  | nil => rfl
  | cons u g ih =>
    rw [past_cons] at ha
    cases ss with
    | nil => rfl
    | cons s ss =>
      have hu := r.gain_raw s x u (fun o ho => ha o (List.mem_append_right _ ho))
      have hg := ih ss (fun o ho => ha o (List.mem_append_left _ ho))
      rw [weight, hu, hg]
      rfl

namespace Stage

variable {S : Stage V I K} {x : V → Bool} {t : Plan V} {h k : History V} {v : V}

/-- Each nondeferred sign is the corresponding raw sign. -/
theorem run_raw {o : Output V} (ho : o ∈ S.run x t h) (hne : o.2 ≠ none) :
    o.2 = some (x o.1) := by
  induction t generalizing h with
  | empty => simp [run] at ho
  | leaf v =>
    rw [run, List.mem_singleton] at ho
    subst o
    simp only [sign] at hne ⊢
    split <;> simp_all
  | snoc a d ha hd =>
    rw [run, List.mem_append] at ho
    exact ho.elim ha hd

/-- The part of the history below a block is exactly the part before the
pivot inside the block. -/
theorem Visit.split (p : S.Visit x t h v k) {g : History V} (e : k = g ++ h) :
    ∃ w, S.run x t h = past g ++ (v, S.sign x k v) :: w := by
  obtain ⟨w, he⟩ := p.prefix
  have hp : past k = past h ++ past g := by rw [e, past_append]
  rw [hp, List.append_assoc] at he
  exact ⟨w, List.append_cancel_left he⟩

/-- A local row whose raw witnesses have all been excluded cannot cause
a deferral unless a strictly earlier site of that same support deferred.
The order is witnessed by an explicit decomposition of the output list. -/
theorem Visit.raw_predecessor [IsStrictOrderedRing K] (p : S.Visit x t h v k) {i : I}
    (hi : S.blame k v = some i)
    (hpast : ∀ o ∈ past h, (S.row i).support o.1 = false)
    (hsafe : ∀ G ss, (v, G, ss) ∈ (S.row i).table t [] →
      (S.row i).weight (rawHistory x G) ss ≤ (S.row i).cap / 2) :
    ∃ a u b w, (S.row i).support u = true ∧
      S.run x t h = a ++ (u, none) :: (b ++ (v, none) :: w) := by
  obtain ⟨_, _, g, ss, hg, hm, _, hw⟩ := p.local_witness hi hpast
  obtain ⟨w, he⟩ := p.split hg
  have hd : S.sign x k v = none := by simp [sign, hi]
  rw [hd] at he
  have hz : ∃ o ∈ past g, (S.row i).support o.1 = true ∧ o.2 = none := by
    by_contra hn
    apply (not_le.mpr hw)
    rw [Row.weight_raw _ x]
    · exact hsafe _ _ hm
    · intro o ho hs
      have hmem : o ∈ S.run x t h := by rw [he]; exact List.mem_append_left _ ho
      exact run_raw hmem (fun e => hn ⟨o, ho, hs, e⟩)
  obtain ⟨⟨u, z⟩, ho, hu, hnone⟩ := hz
  change z = none at hnone
  subst z
  obtain ⟨a, b, hab⟩ := List.append_of_mem ho
  exact ⟨a, u, b, w, hu, by simpa [hab] using he⟩

end Stage

/-! ## Sitewise decisions on plans with distinct sites -/

/-- A subplan identifies a block (or an initial sequence of its siblings)
inside the full traversal. -/
inductive Plan.Inside (b : Plan V) : Plan V → Prop where
  | here : Inside b b
  | earlier {a d : Plan V} : Inside b a → Inside b (.snoc a d)
  | child {a d : Plan V} : Inside b d → Inside b (.snoc a d)

theorem Plan.Inside.mem {b t : Plan V} {v : V} (p : b.Inside t) (hv : v ∈ b.sites) :
    v ∈ t.sites := by
  induction p with
  | here => exact hv
  | earlier _ ih => exact List.mem_append_left _ ih
  | child _ ih => exact List.mem_append_right _ ih

section Retained

variable [DecidableEq V]

def retained (v : V) (u : List (Output V)) : Bool :=
  u.any (fun o => decide (o.1 = v) && o.2.isSome)

theorem retained_append (v : V) (u w : List (Output V)) :
    retained v (u ++ w) = (retained v u || retained v w) := List.any_append

theorem retained_flip (v : V) (u : List (Output V)) :
    retained v (u.map flip) = retained v u := by
  induction u with
  | nil => rfl
  | cons o u ih =>
    simp only [retained, List.map_cons, List.any_cons, flip, Option.isSome_map] at *
    rw [ih]

theorem retained_absent {v : V} {u : List (Output V)} (h : v ∉ u.map Prod.fst) :
    retained v u = false := by
  rw [retained, List.any_eq_false]
  intro o ho
  have hne : o.1 ≠ v := fun e => h (List.mem_map.mpr ⟨o, ho, e⟩)
  simp [hne]

theorem retained_iff (v : V) (u : List (Output V)) :
    retained v u = true ↔ ∃ a s w, u = a ++ (v, some s) :: w := by
  simp only [retained, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨b, z⟩, ho, hv, hz⟩
    change b = v at hv
    subst b
    cases z with
    | none => contradiction
    | some s =>
      obtain ⟨a, w, he⟩ := List.append_of_mem ho
      exact ⟨a, s, w, he⟩
  · rintro ⟨a, s, w, rfl⟩
    exact ⟨(v, some s), List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩

namespace Stage

variable (S : Stage V I K)

/-- The sitewise decision takes exactly the raw configuration as input once
the plan and stage are fixed. Absent sites are assigned false. -/
def keep (t : Plan V) (v : V) (x : V → Bool) : Bool := retained v (S.run x t [])

theorem keep_at {t : Plan V} {v : V} {x : V → Bool} (hn : t.sites.Nodup)
    {u w : List (Output V)} {z : Option Bool} (e : S.run x t [] = u ++ (v, z) :: w) :
    S.keep t v x = z.isSome := by
  rw [← S.run_sites x t [], e, List.map_append, List.map_cons] at hn
  obtain ⟨_, hn', hdis⟩ := List.nodup_append.mp hn
  have hu : v ∉ u.map Prod.fst := fun hv => hdis v hv _ List.mem_cons_self rfl
  have hw : v ∉ w.map Prod.fst := (List.nodup_cons.mp hn').1
  have hc : retained v ((v, z) :: w) = z.isSome := by
    change (decide (v = v) && z.isSome || retained v w) = z.isSome
    simp [retained_absent hw]
  rw [keep, e, retained_append, retained_absent hu, hc, Bool.false_or]

theorem retained_outside {t : Plan V} {v : V} (hv : v ∉ t.sites)
    (x : V → Bool) (h : History V) : retained v (S.run x t h) = false :=
  retained_absent (by rw [S.run_sites]; exact hv)

/-- A block reversal fixes the decision at each of its sites in the full
run. Raw signs outside the block are unchanged. -/
theorem retained_inside {b t : Plan V} {x y : V → Bool} {v : V} (p : b.Inside t)
    (hn : t.sites.Nodup) (hv : v ∈ b.sites)
    (hr : ∀ a ∈ b.sites, y a = !(x a)) (ho : ∀ a, a ∉ b.sites → y a = x a)
    (h : History V) : retained v (S.run y t h) = retained v (S.run x t h) := by
  induction p generalizing h with
  | here => rw [S.reverse_block b h hr, retained_flip]
  | @earlier a d pa ih =>
    obtain ⟨ha, _, hdis⟩ := List.nodup_append.mp hn
    have hnv : v ∉ d.sites := fun he => hdis v (pa.mem hv) v he rfl
    simp only [run, retained_append, S.retained_outside hnv, ih ha]
  | @child a d pd ih =>
    obtain ⟨_, hd, hdis⟩ := List.nodup_append.mp hn
    have he : ∀ w ∈ a.sites, y w = x w :=
      fun w hw => ho w (fun hb => hdis w hw w (pd.mem hb) rfl)
    simp only [run, S.run_congr he, retained_append, ih hd]

theorem keep_reverse {b t : Plan V} {x y : V → Bool} {v : V} (p : b.Inside t)
    (hn : t.sites.Nodup) (hv : v ∈ b.sites)
    (hr : ∀ a ∈ b.sites, y a = !(x a)) (ho : ∀ a, a ∉ b.sites → y a = x a) :
    S.keep t v y = S.keep t v x := S.retained_inside p hn hv hr ho []

end Stage

end Retained

/-- In the traversal order, the keep decision is a function of strictly
earlier raw coordinates. This is the input to reverse-order integration. -/
theorem Stage.keep_predictable [LinearOrder V] (S : Stage V I K) {t : Plan V}
    (ht : t.sites.Pairwise (· < ·)) (v : V) (x y : V → Bool)
    (he : ∀ u, u < v → x u = y u) : S.keep t v x = S.keep t v y := by
  have forward (a b : V → Bool) (hab : ∀ u, u < v → a u = b u)
      (ha : S.keep t v a = true) : S.keep t v b = true := by
    obtain ⟨u, s, w, e⟩ := (retained_iff _ _).mp ha
    have hp := ht
    rw [← S.run_sites a t [], e, List.map_append, List.map_cons] at hp
    have hprefix : ∀ o ∈ u, a o.1 = b o.1 := by
      intro o ho
      exact hab o.1 ((List.pairwise_append.mp hp).2.2 _ (List.mem_map_of_mem ho) _
        List.mem_cons_self)
    obtain ⟨w', ew⟩ := Stage.predictable e hprefix
    exact (retained_iff _ _).mpr ⟨u, b v, w', ew⟩
  exact Bool.eq_iff_iff.mpr ⟨forward x y he, forward y x (fun u hu => (he u hu).symm)⟩

/-- The predictable decisions reconstruct the full list of outputs. -/
theorem Stage.run_from_keep [DecidableEq V] (S : Stage V I K) (x : V → Bool) (t : Plan V)
    (hn : t.sites.Nodup) :
    S.run x t [] = t.sites.map (fun v => (v, if S.keep t v x then some (x v) else none)) := by
  rw [← S.run_sites x t [], List.map_map]
  refine (List.map_id (S.run x t [])).symm.trans (List.map_congr_left ?_)
  rintro ⟨v, z⟩ ho
  obtain ⟨u, w, he⟩ := List.append_of_mem ho
  have hm := S.keep_at hn he
  cases z with
  | none => simp [hm]
  | some b =>
    have hz := Stage.run_raw ho (by simp)
    change some b = some (x v) at hz
    simp [hm, hz]

/-! ## Reversal symmetry of the raw exclusions -/

theorem Row.table_complement (r : Row V K) {t : Plan V} {g G : List (List V)}
    {v : V} {ss : List Bool} (hm : (v, G, ss) ∈ r.table t g) :
    (v, G, ss.map Bool.not) ∈ r.table t g := by
  induction t generalizing g with
  | empty => simp [table] at hm
  | leaf a =>
    rw [table] at hm ⊢
    split at hm
    · rename_i hv
      rw [if_pos hv]
      obtain ⟨s, hs, he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact List.mem_map.mpr ⟨_, by simpa [mem_orientations] using hs, rfl⟩
    · contradiction
  | snoc a d ha hd =>
    rw [table, List.mem_append] at hm ⊢
    exact hm.imp ha hd

theorem Row.raw_reverse (r : Row V K) (x : V → Bool) (G : List (List V)) (ss : List Bool) :
    r.weight (rawHistory (fun v => !(x v)) G) ss =
      r.weight (rawHistory x G) (ss.map Bool.not) := by
  induction G generalizing ss with
  | nil => rfl
  | cons u G ih =>
    cases ss with
    | nil => rfl
    | cons s ss =>
      have he : u.map (fun v => (v, some (!(x v)))) =
          (u.map (fun v => (v, some (x v)))).map flip := by
        rw [List.map_map]
        rfl
      simp only [rawHistory, List.map_cons, weight] at *
      rw [he, gain_flip, ih]

/-- Including all orientations makes exclusion of the raw witnesses
invariant under reversal. -/
def Row.rawSafe (r : Row V K) (t : Plan V) (x : V → Bool) : Prop :=
  ∀ v G ss, (v, G, ss) ∈ r.table t [] → r.weight (rawHistory x G) ss ≤ r.cap / 2

theorem Row.rawSafe_reverse (r : Row V K) (t : Plan V) (x : V → Bool) :
    r.rawSafe t (fun v => !(x v)) ↔ r.rawSafe t x := by
  have forward (y : V → Bool) (hs : r.rawSafe t y) : r.rawSafe t (fun v => !(y v)) := by
    intro v G ss hm
    rw [raw_reverse]
    exact hs _ _ _ (r.table_complement hm)
  exact ⟨fun h => by simpa using forward _ h, forward x⟩

/-- A deferred output has a designated competing row, a budget in [1,2),
and a strict product witness from its predetermined table at the root.
For a lower introduction block use `Stage.Visit.local_witness` instead. -/
theorem Stage.deferral_certificate [IsStrictOrderedRing K] {S : Stage V I K}
    {x : V → Bool} {t : Plan V} {v : V} {u w : List (Output V)}
    (e : S.run x t [] = u ++ (v, none) :: w) :
    ∃ k i ss, S.Visit x t [] v k ∧ past k = u ∧ S.blame k v = some i ∧
      i ∈ S.priority ∧ (S.row i).support v = true ∧
      1 ≤ (S.row i).room k ∧ (S.row i).room k < 2 ∧
      (v, labels k, ss) ∈ (S.row i).table t [] ∧ ss.length = k.length ∧
      (S.row i).cap / 2 < (S.row i).weight k ss := by
  obtain ⟨k, p, hk, hz⟩ := Stage.visit_of_split e
  cases hi : S.blame k v with
  | none => simp [Stage.sign, hi] at hz
  | some i =>
    obtain ⟨hm, hv, g, ss, hg, he, hlen, hw⟩ := p.local_witness hi (by simp [past])
    rw [List.append_nil] at hg
    subst g
    refine ⟨k, i, ss, p, hk, hi, hm, hv, ?_, ?_, he, hlen, hw⟩
    · exact p.budget hm (by simpa using (S.row i).initial)
    · exact ((S.row i).tight_iff_witness k).mpr
        ⟨ss, (mem_orientations _ _).mpr hlen, hw⟩

#print axioms Row.factor_formula
#print axioms Row.room_cons
#print axioms Stage.simultaneous_bound
#print axioms Stage.prefix_witness
#print axioms Stage.deferral_certificate
#print axioms Stage.Visit.local_witness
#print axioms Row.witness_count
#print axioms Stage.predictable
#print axioms Stage.reverse_block
#print axioms Stage.run_from_keep
#print axioms Stage.keep_predictable
#print axioms Stage.keep_reverse
#print axioms Row.rawSafe_reverse
#print axioms Stage.Visit.raw_predecessor

end StageBudgets
