import WindowMomentSchedule

/-!
# Last-triple selection on ordered draws

The rule reads the current regularity flag, marks against all earlier
draws, and the predetermined marker supply. A horizon triple drops
the word before projecting the sentinels. Otherwise, if a triple is
present, its last stage is the greatest index in a finite set of marks.
The chosen route and all its inputs are invariant under changing the
suffix of the ordered draw. All choices precede sampling any signs.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

namespace Schedule
variable {V Q : Type} {d k t : ℕ} (S : Schedule V Q d k)


/-- The two possible reasons to discard a word before checking
the size of its potential-class mark sets. -/
def initialDrop (p : Draw t (Fin d)) (i : Fin t) : Prop :=
  (S.main ∧ S.H ≤ S.h p i) ∨ (¬S.main ∧ S.pair p i)

def triples (p : Draw t (Fin d)) (i : Fin t) : Finset ℕ :=
  (range (S.i₁ + 1)).filter fun j => 3 ≤ (S.hits p i j).card

/-- The default 0 for an empty set is never used for a prefix cap. -/
def last (p : Draw t (Fin d)) (i : Fin t) : ℕ :=
  if h : (S.triples p i).Nonempty then (S.triples p i).max' h else 0

theorem last_spec {p : Draw t (Fin d)} {i : Fin t}
    (h0 : 3 ≤ (S.hits p i 0).card) (hI : (S.hits p i S.i₁).card ≤ 2) :
    S.last p i < S.i₁ ∧ 3 ≤ (S.hits p i (S.last p i)).card ∧
      (S.hits p i (S.last p i + 1)).card ≤ 2 := by
  have ht : (S.triples p i).Nonempty :=
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), h0⟩⟩
  unfold last
  rw [dif_pos ht]
  let j := (S.triples p i).max' ht
  have hj : j ∈ S.triples p i := max'_mem _ ht
  obtain ⟨hjl, hm⟩ := mem_filter.mp hj
  have hjI : j < S.i₁ := by
    have h := mem_range.mp hjl
    have hh : j ≠ S.i₁ := by
      intro e
      rw [e] at hm
      omega
    omega
  refine ⟨hjI, hm, ?_⟩
  change (S.hits p i (j + 1)).card ≤ 2
  by_contra h
  have hmem : j + 1 ∈ S.triples p i :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
  exact Nat.not_succ_le_self j ((S.triples p i).le_max' _ hmem)

/-- A route describes the deterministic choice of terms. The tested
route always includes two terms, even if the test is never triggered. -/
inductive Route where
  | skip
  | drop
  | direct
  | late (j : ℕ)
  | scarce (j : ℕ)
  | tested (j : ℕ)

def atCut (x : Fin d) (j : ℕ) : Route :=
  if S.i₀ < j then .late j else if S.supply x then .tested j else .scarce j

def route (p : Draw t (Fin d)) (i : Fin t) : Route :=
  if S.regular (p i) then
    if S.initialDrop p i then .drop
    else if (S.hits p i 0).card ≤ 2 then .direct
    else if 3 ≤ (S.hits p i S.i₁).card then .drop
    else S.atCut (p i) (S.last p i)
  else .skip

/-- The case witnesses record only label facts that will be used
by one of the payment, separation or incidence arguments. -/
inductive Chosen (p : Draw t (Fin d)) (i : Fin t) : Route → Prop
  | skip (hr : ¬S.regular (p i)) : Chosen p i .skip
  | drop (hr : S.regular (p i)) (hd : S.initialDrop p i ∨
      (S.main ∧ 3 ≤ (S.hits p i S.i₁).card)) : Chosen p i .drop
  | direct (hr : S.regular (p i)) (h0 : (S.hits p i 0).card ≤ 2)
      (hc : S.h p i ≤ 1 ∨ (S.main ∧ 2 ≤ S.h p i ∧ S.h p i < S.H)) :
      Chosen p i .direct
  | cut (hr : S.regular (p i)) (hm : S.main) (hh : S.h p i < S.H)
      (h0 : 3 ≤ (S.hits p i 0).card)
      (j : ℕ) (hj : j < S.i₁) (ht : 3 ≤ (S.hits p i j).card)
      (hn : (S.hits p i (j + 1)).card ≤ 2) :
      Chosen p i (S.atCut (p i) j)

theorem chosen (p : Draw t (Fin d)) (i : Fin t) : S.Chosen p i (S.route p i) := by
  unfold route
  by_cases hr : S.regular (p i)
  · rw [if_pos hr]
    by_cases hd : S.initialDrop p i
    · rw [if_pos hd]
      exact .drop hr (.inl hd)
    rw [if_neg hd]
    have hh (hm : S.main) : S.h p i < S.H :=
      lt_of_not_ge fun h => hd (.inl ⟨hm, h⟩)
    have hm (h : S.pair p i) : S.main :=
      Classical.byContradiction fun hn => hd (.inr ⟨hn, h⟩)
    by_cases hs : (S.hits p i 0).card ≤ 2
    · rw [if_pos hs]
      apply Chosen.direct hr hs
      by_cases hu : 2 ≤ S.h p i
      · have hmain := hm (.inl hu)
        exact .inr ⟨hmain, hu, hh hmain⟩
      · exact .inl (by omega)
    rw [if_neg hs]
    have h0 : 3 ≤ (S.hits p i 0).card := by omega
    have hmain := hm (.inr (by omega))
    by_cases ht : 3 ≤ (S.hits p i S.i₁).card
    · rw [if_pos ht]
      exact .drop hr (.inr ⟨hmain, ht⟩)
    rw [if_neg ht]
    obtain ⟨hj, htr, hn⟩ := S.last_spec h0 (by omega)
    exact .cut hr hmain (hh hmain) h0 _ hj htr hn
  · rw [if_neg hr]
    exact .skip hr

theorem h_congr {p q : Draw t (Fin d)} {i : Fin t}
    (he : ∀ r, r ≤ i → p r = q r) : S.h p i = S.h q i := by
  unfold h
  exact congrArg Finset.card (marks_congr fun r hr => congrArg S.upper (he r hr))

theorem hits_congr {p q : Draw t (Fin d)} {i : Fin t}
    (he : ∀ r, r ≤ i → p r = q r) : S.hits p i = S.hits q i := by
  funext j
  exact marks_congr fun r hr => congrArg (S.label j) (he r hr)

theorem last_congr {p q : Draw t (Fin d)} {i : Fin t}
    (he : ∀ r, r ≤ i → p r = q r) : S.last p i = S.last q i := by
  have ht : S.triples p i = S.triples q i := by unfold triples; rw [S.hits_congr he]
  unfold last
  simp only [ht]

theorem route_congr {p q : Draw t (Fin d)} {i : Fin t}
    (he : ∀ r, r ≤ i → p r = q r) : S.route p i = S.route q i := by
  unfold route
  refine if_congr ?_ ?_ rfl
  · rw [he i le_rfl]
  refine if_congr ?_ rfl ?_
  · unfold initialDrop pair
    rw [S.h_congr he, S.hits_congr he]
  refine if_congr ?_ rfl ?_
  · rw [S.hits_congr he]
  refine if_congr ?_ rfl ?_
  · rw [S.hits_congr he]
  rw [he i le_rfl, S.last_congr he]

#print axioms last_spec
#print axioms chosen
#print axioms route_congr

end Schedule
end WindowMoment
