import WindowMomentExpansion

/-!
# Collision marks for an ordered list of starts

A class label is attached to every occurrence in every drawn word.
All earlier occurrences are counted, even when their factors have
been deleted or their words have been discarded. A refining family of
labels therefore gives decreasing mark sets. After the last triple
collision, erasing the next mark set costs at most two positions.

For arbitrary deterministic selections of retained positions, the
absence of retained marks and within-word uniqueness imply joint
injectivity across the list. A conditional product estimate on
distinct classes is then enough for the one-stage hypothesis of
the reverse integration lemma. No tail estimate for the number of
collisions is assumed or proved in this module.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace WindowMoment

variable {t : ℕ} {P V J H A Ω : Type} [Fintype P]

/-- Marks for one word, including matches to all discarded positions. -/
def marks (c : Fin t → P → V) (i : Fin t) : Finset P :=
  univ.filter fun p => ∃ r < i, ∃ q, c r q = c i p

theorem mem_marks {c : Fin t → P → V} {i : Fin t} {p : P} :
    p ∈ marks c i ↔ ∃ r < i, ∃ q, c r q = c i p := by
  simp [marks]

/-- The current marks do not use any future labels. -/
theorem marks_congr {c c' : Fin t → P → V} {i : Fin t}
    (hc : ∀ r, r ≤ i → c r = c' r) : marks c i = marks c' i := by
  ext p
  rw [mem_marks, mem_marks]
  constructor
  · rintro ⟨r, hr, q, hq⟩
    exact ⟨r, hr, q, by rwa [← hc r hr.le, ← hc i le_rfl]⟩
  · rintro ⟨r, hr, q, hq⟩
    exact ⟨r, hr, q, by rwa [hc r hr.le, hc i le_rfl]⟩

/-- A finer label can only remove marks. -/
theorem marks_subset {W : Type} {c : Fin t → P → V} {d : Fin t → P → W}
    (h : ∀ r i q p, d r q = d i p → c r q = c i p) (i : Fin t) :
    marks d i ⊆ marks c i := by
  intro p hp
  obtain ⟨r, hr, q, hq⟩ := mem_marks.mp hp
  exact mem_marks.mpr ⟨r, hr, q, h r i q p hq⟩

omit [Fintype P] in
/-- If the first and last mark counts straddle the threshold, choose
the largest stage with a triple. Erasing the next mark set suffices
at every later stage. -/
theorem last_triple {I : ℕ} {S : ℕ → Finset P}
    (hdec : ∀ j k, j ≤ k → k ≤ I → S k ⊆ S j)
    (h0 : 3 ≤ (S 0).card) (hI : (S I).card ≤ 2) :
    ∃ j < I, 3 ≤ (S j).card ∧ (S (j + 1)).card ≤ 2 ∧
      ∀ k, j < k → k ≤ I → S k ⊆ S (j + 1) := by
  let T := (range (I + 1)).filter fun j => 3 ≤ (S j).card
  have ht : T.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos I), h0⟩⟩
  let j := T.max' ht
  have hm : j ∈ T := T.max'_mem ht
  obtain ⟨hjl, hj⟩ := mem_filter.mp hm
  have hjI : j < I := by
    have h := mem_range.mp hjl
    have hh : j ≠ I := by
      intro e
      rw [e] at hj
      omega
    omega
  refine ⟨j, hjI, hj, ?_, fun k hk hkI => hdec (j + 1) k hk hkI⟩
  by_contra h
  have hmem : j + 1 ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
  exact (Nat.not_succ_le_self j) (T.le_max' _ hmem)

omit [Fintype P] in
/-- A retained subset after a coarser deletion avoids the finer marks. -/
theorem clean_of_sdiff [DecidableEq P] {S T U W : Finset P} (hST : S ⊆ T) (hW : W ⊆ U \ T) :
    ∀ p ∈ W, p ∉ S :=
  fun _ hp hs => (mem_sdiff.mp (hW hp)).2 (hST hs)

/-- The list of retained occurrences is indexed by both draw and position.
Repeated starts remain separate occurrences in this set. -/
def sites (U : Fin t → Finset P) : Finset (Fin t × P) :=
  univ.filter fun z => z.2 ∈ U z.1

theorem mem_sites {U : Fin t → Finset P} {z : Fin t × P} :
    z ∈ sites U ↔ z.2 ∈ U z.1 := by
  simp [sites]

theorem sites_card (U : Fin t → Finset P) :
    (sites U).card ≤ t * Fintype.card P := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using card_le_univ (sites U)

theorem sites_prod (U : Fin t → Finset P) (f : Fin t × P → ℝ) :
    (∏ z ∈ sites U, f z) = ∏ i, ∏ p ∈ U i, f (i, p) :=
  prod_finset_product (sites U) univ U (by simp [mem_sites])

theorem sites_injective {U : Fin t → Finset P} {c : Fin t → P → V}
    (hsep : ∀ i, Set.InjOn (c i) (U i))
    (hclean : ∀ i, ∀ p ∈ U i, p ∉ marks c i) :
    Set.InjOn (fun z : Fin t × P => c z.1 z.2) (sites U) := by
  rintro ⟨i, p⟩ hp ⟨r, q⟩ hq he
  have hi : p ∈ U i := mem_sites.mp hp
  have hr : q ∈ U r := mem_sites.mp hq
  change c i p = c r q at he
  rcases lt_trichotomy i r with h|h|h
  · exact False.elim (hclean r q hr (mem_marks.mpr ⟨i, h, p, he⟩))
  · subst r
    rw [hsep i hi hr he]
  · exact False.elim (hclean i p hi (mem_marks.mpr ⟨r, h, q, he.symm⟩))

/-- Construct a valid expansion from a product bound on each stage for
arbitrary distinct potential classes. Site factors may depend on the
history. Their occurrences in each alternative are fixed in advance. -/
theorem Terms.valid_of_sites [LinearOrder J]
    {Y : Terms Ω J A t} {μ : Law Ω} {stages : Finset J}
    {msg : J → Ω → H} {D : J → ℝ}
    (c : J → Fin t → P → V) (f : J → Fin t × P → Ω → ℝ)
    (U : Fin t → A → J → Finset P)
    (hD : ∀ j ∈ stages, 0 ≤ D j)
    (he : ∀ i a j, j ∈ stages →
      Y.factor i a j = fun w => ∏ p ∈ U i a j, f j (i, p) w)
    (hn : ∀ j ∈ stages, ∀ z, ∀ w ∈ μ.support, 0 ≤ f j z w)
    (hp : ∀ j ∈ stages, ∀ k ∈ stages, k < j → ∀ z, μ.Observed (msg j) (f k z))
    (hsep : ∀ i a j, j ∈ stages → Set.InjOn (c j i) (U i a j))
    (hclean : ∀ i a j, j ∈ stages → ∀ p ∈ U i a j, p ∉ marks (c j) i)
    (hstage : ∀ j ∈ stages, ∀ T : Finset (Fin t × P), T.card ≤ t * Fintype.card P →
      Set.InjOn (fun z : Fin t × P => c j z.1 z.2) T →
      μ.GivenLE (msg j) (fun w => ∏ z ∈ T, f j z w) (fun _ => D j)) :
    Y.Valid μ stages msg D := by
  refine ⟨hD, ?_, ?_, ?_⟩
  · intro i a j hj w hw
    rw [he i a j hj]
    exact prod_nonneg fun p _ => hn j hj (i, p) w hw
  · intro i a j hj k hk hkj
    rw [he i a k hk]
    exact Law.observe_prod (F := fun p => f k (i, p)) fun _ _ => hp j hj k hk hkj _
  · intro b j hj
    let R := fun i => U i (b i) j
    have hl : Y.layer b j = fun w => ∏ z ∈ sites R, f j z w := by
      funext w
      rw [sites_prod]
      exact prod_congr rfl fun i _ => congrFun (he i (b i) j hj) w
    rw [hl]
    exact hstage j hj _ (sites_card R) <| sites_injective
      (fun i => hsep i (b i) j hj) (fun i => hclean i (b i) j hj)

#print axioms marks_subset
#print axioms last_triple
#print axioms sites_injective
#print axioms Terms.valid_of_sites

end WindowMoment
