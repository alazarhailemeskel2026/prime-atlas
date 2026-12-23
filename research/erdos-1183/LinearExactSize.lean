import LinearSpec

/-!
# An alternative reading with a prescribed size

The usual parameter asks for at least m sets. One can also ask for
exactly m sets. Both parameters have the same order of growth. The
lower argument trims a chain. It never trims an arbitrary lattice.
-/

set_option autoImplicit false
open Finset Filter Asymptotics
noncomputable section
namespace Erdos1183.Spec

def attainable (n : ℕ) : Set ℕ :=
  {m | ∀ c : Finset (Fin n) → Bool,
    ∃ F : Finset (Finset (Fin n)), m = F.card ∧
      (∃ b : Bool, ∀ A ∈ F, c A = b) ∧ IsSublattice (F : Set (Finset (Fin n)))}

-- As in the proof of LinearWord.chain_paired, keep the chain itself.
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

theorem attain_chain (n : ℕ) : (n+2)/2 ∈ attainable n := by
  classical
  intro c
  obtain ⟨F, hc, _, ht⟩ := full_chain (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at hc
  let part := fun b : Bool => F.filter (fun S => c S = b)
  have hparts : F = part true ∪ part false := by
    ext S
    cases h : c S <;> simp [part, h]
  have bound : n+1 ≤ (part true).card + (part false).card := by
    rw [← hc,hparts]
    exact card_union_le _ _
  obtain ⟨b,hb⟩ : ∃ b : Bool, (n+2)/2 ≤ (part b).card := by
    by_cases h : (n+2)/2 ≤ (part true).card
    · exact ⟨true,h⟩
    · exact ⟨false,by omega⟩
  obtain ⟨G, hs, hcard⟩ := Finset.exists_subset_card_eq hb
  refine ⟨G,hcard.symm,⟨b,fun _ hx => (mem_filter.mp (hs hx)).2⟩,(operations _).mpr ?_⟩
  intro S hS T hT
  rcases ht S (mem_filter.mp (hs hS)).1 T (mem_filter.mp (hs hT)).1 with h|h
  · rw [union_eq_right.mpr h, inter_eq_left.mpr h]
    exact ⟨hT,hS⟩
  · rw [union_eq_left.mpr h, inter_eq_right.mpr h]
    exact ⟨hS,hT⟩

theorem exact_bounds (n : ℕ) :
    (n+2)/2 ≤ sSup (attainable n) ∧ sSup (attainable n) ≤ f n := by
  have h : ∀ m ∈ attainable n, m ≤ f n := by
    intro m hm
    apply agreement.mp
    intro c
    obtain ⟨F,he,hc,hl⟩ := hm c
    exact ⟨F,he.le,hc,hl⟩
  exact ⟨le_csSup ⟨f n,fun {m} => h m⟩ (attain_chain n),
    csSup_le ⟨_,attain_chain n⟩ h⟩

theorem convert_exact (h : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → n ≤ 2 * f n ∧ f n ≤ C * n) :
    (fun n : ℕ => ((sSup (attainable n) : ℕ) : ℝ)) =Θ[atTop] (fun n => (n : ℝ)) := by
  obtain ⟨C,hC⟩ := h
  refine IsBigO.antisymm (IsBigO.of_bound (C:ℝ) ?_) (IsBigO.of_bound 2 ?_)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    simp only [Real.norm_eq_abs,Nat.abs_cast]
    exact_mod_cast (exact_bounds n).2.trans (hC n hn).2
  · filter_upwards with n
    simp only [Real.norm_eq_abs,Nat.abs_cast]
    have hb := (exact_bounds n).1
    exact_mod_cast (show n ≤ 2 * sSup (attainable n) by omega)

#print axioms attain_chain
#print axioms exact_bounds
#print axioms convert_exact
end Erdos1183.Spec
