import MatrixLabelCost

/-!
# Combining covers for prescribed-site records

A bound for every finite family distinguished by the observations gives
a cover even when starts range over an infinite set. Dependent products
allow each geometric index to carry its own coordinate dimension and
threshold set. The last lemma separates the costs of variable prescribed
sites, records with those sites fixed, and choices of an individual row
once a record is fixed.
-/

set_option autoImplicit false

namespace GeoLabel

open MatrixLabel Finset

noncomputable section

variable {α β γ : Type*} {P : α → Prop} {f : α → β} {m n : ℕ}

theorem cover_of_finite
    (h : ∀ S : Finset α, (∀ a ∈ S, P a) →
      (∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) → S.card ≤ m) :
    Cost P f m := by
  classical
  by_contra hc
  have aux (r : ℕ) (hr : r ≤ m+1) :
      ∃ S : Finset α, S.card = r ∧ (∀ a ∈ S, P a) ∧
        ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b := by
    induction r with
    | zero => exact ⟨∅, by simp⟩
    | succ r ih =>
      obtain ⟨S, hs, hp, hi⟩ := ih (by omega)
      have hb : (S.image f).card ≤ m := card_image_le.trans (by omega)
      have hex : ∃ a, P a ∧ f a ∉ S.image f := by
        by_contra! hne
        exact hc ⟨_, hb, hne⟩
      obtain ⟨a, ha, hna⟩ := hex
      have hn : a ∉ S := fun h => hna (mem_image_of_mem f h)
      refine ⟨insert a S, by rw [card_insert_of_notMem hn, hs], ?_, ?_⟩
      · intro b h
        exact (mem_insert.mp h).elim (fun he => he.symm ▸ ha) (hp b)
      · intro b hb c hc he
        rcases mem_insert.mp hb with hba | hbs <;> rcases mem_insert.mp hc with hca | hcs
        · exact hba.trans hca.symm
        · exact (hna (mem_image.mpr ⟨_, hcs, he.symm.trans (congrArg f hba)⟩)).elim
        · exact (hna (mem_image.mpr ⟨_, hbs, he.trans (congrArg f hca)⟩)).elim
        · exact hi b hbs c hcs he
  obtain ⟨S, hs, hp, hi⟩ := aux (m+1) le_rfl
  have := h S hp hi
  omega

theorem dependent_cover {ι : Type*} [Fintype ι] {B : ι → Type*} {u : ι → ℕ}
    {v : α → ∀ i, B i} (h : ∀ i, Cost P (fun a => v a i) (u i)) :
    Cost P v (∏ i, u i) := by
  classical
  choose A hA ha using h
  refine ⟨Fintype.piFinset A, ?_, fun a h => Fintype.mem_piFinset.mpr fun i => ha i a h⟩
  rw [Fintype.card_piFinset]
  exact prod_le_prod' fun i _ => hA i

theorem finite_choices {ι : Type*} [Fintype ι] (v : α → ι) :
    Cost P v (Fintype.card ι) :=
  ⟨univ, by simp, fun _ _ => mem_univ _⟩

theorem below_bound {v : α → ℕ} (h : ∀ a, P a → v a < m) : Cost P v m :=
  ⟨range m, le_of_eq (card_range _), fun a ha => mem_range.mpr (h a ha)⟩

/-- Five bounded choices (length and four positions) can be made before
applying a fixed-site estimate. A row can also reflect earlier choices,
provided the number of possibilities for each fixed record is bounded
with that history held fixed. -/
theorem individual_rows {r B : ℕ} (positions : α → Fin 5 → ℕ)
    (record : α → β) (row : α → γ)
    (hb : ∀ a, P a → ∀ i, positions a i < B)
    (hfixed : ∀ p, Cost (fun a => P a ∧ positions a = p) record m)
    (hrow : ∀ b, Cost (fun a => P a ∧ record a = b) row r) :
    Cost P record (B^5*m) ∧ Cost P row (B^5*m*r) := by
  have hp : Cost P positions (B^5) := by
    simpa only [Fintype.card_fin] using Cost.power (v:=positions) (m:=B)
      (P:=P) (fun i => below_bound (fun a ha => hb a ha i))
  have hc := hp.branch hfixed
  exact ⟨hc, hc.branch hrow⟩

/-- Four projected prescriptions cost at most the fourth power of the
one-site completion count, including optional cubic completions. -/
theorem projected_records (letters : α → Fin 4 → β) (record : α → γ)
    (hc : ∀ i, Cost P (fun a => letters a i) n)
    (hf : ∀ b, Cost (fun a => P a ∧ letters a = b) record m) :
    Cost P record (n^4*m) := by
  have h := Cost.power hc
  rw [Fintype.card_fin] at h
  exact h.branch hf

#print axioms cover_of_finite
#print axioms dependent_cover
#print axioms individual_rows
#print axioms projected_records

end
end GeoLabel
