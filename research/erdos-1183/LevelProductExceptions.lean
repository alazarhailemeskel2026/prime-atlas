import LevelProductCell

/-!
# Exceptional decisions and repeated moving atoms

For a terminal subcell an ideal outside the initial central product has
a witness among the newly persistent atoms. The witness forces all
comparable initial persistent coordinates. We also control all moving
sets simultaneously on any finite collection of disjoint cells,
including a mixture of central and terminal products.
-/

set_option autoImplicit false
noncomputable section
namespace LevelProduct
open Finset WeightedPoset WeightedLevel
open scoped Classical

variable {P : Type} [Fintype P] [PartialOrder P]
variable {c d : Cell P} {x y : P} {I : Finset P} {t : ℕ}

namespace Cell

def Exceptional (c : Cell P) (I : Finset P) (x : P) : Prop :=
  (x ∈ c.pre ∧ x ∉ I) ∨ (x ∈ c.post ∧ x ∈ I)

theorem outside_iff (hi : I ∈ hull P c.lo c.hi) :
    I ∉ c.central ↔ ∃ x, c.Exceptional I x := by
  have hiff : I ∈ c.central ↔ c.pre ⊆ I ∧ Disjoint c.post I :=
    central_criterion hi
  constructor
  · intro h
    by_contra hn
    apply h
    apply hiff.mpr
    refine ⟨?_,disjoint_left.mpr ?_⟩
    · intro x hx
      by_contra h'
      exact hn ⟨x,.inl ⟨hx,h'⟩⟩
    · intro x hx hx'
      exact hn ⟨x,.inr ⟨hx,hx'⟩⟩
  · rintro ⟨x,h⟩ h'
    obtain ⟨hp,hq⟩ := hiff.mp h'
    rcases h with ⟨hx,hn⟩ | ⟨hx,hy⟩
    · exact hn (hp hx)
    · exact disjoint_left.mp hq hx hy

theorem Exceptional.comparable (h : c.Exceptional I x) :
    x ∉ c.H ∧ ∃ y ∈ c.H, x ≤ y ∨ y ≤ x := by
  rcases h with ⟨hx,_⟩ | ⟨hx,_⟩
  · obtain ⟨_,hn,y,hy,hxy⟩ := mem_Pre.mp hx
    exact ⟨hn,y,hy,.inl hxy⟩
  · obtain ⟨_,hn,y,hy,hyx⟩ := mem_Post.mp hx
    exact ⟨hn,y,hy,.inr hyx⟩

theorem Exceptional.forces (h : c.Exceptional I x) (hi : I ∈ ideals P)
    (hy : y ∈ c.H) (hxy : x ≤ y ∨ y ≤ x) : y ∈ I ↔ x ∈ I := by
  rcases h with ⟨hx,hn⟩ | ⟨hx,hm⟩
  · exact iff_of_false (pre_forced c.H_convex hi hx hn hy hxy) hn
  · exact iff_of_true (post_forced c.H_convex hi hx hm hy hxy) hm

theorem Exceptional.active (h : c.Exceptional I x) (hi : I ∈ ideals P) (ht : c.At I.card) :
    x ∈ U P I.card := by
  have hl := mem_level.mpr (show I ∈ ideals P ∧ I.card = I.card from ⟨hi,rfl⟩)
  rcases h with ⟨hx,hn⟩ | ⟨hx,hm⟩
  · exact mem_U.mpr ⟨(B_switch ht.bound).mpr ((pre_status hx).1.le.trans ht.1),
      fun h => hn (A_subset hl h)⟩
  · exact mem_U.mpr ⟨subset_B hl hm,
      fun h => (A_switch.mp h).not_ge (ht.2.trans (post_status hx).2.2.le)⟩

theorem active_whole (ht : c.At t) : U P t ⊆ c.whole := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := (U_switch ht.bound).mp hx
  exact mem_whole.mpr ⟨h₁.trans ht.2,ht.1.trans h₂⟩

/-- The terminal product itself suffices to identify a persistent witness. -/
theorem terminal_exception (hd : d.Inside c) (hterm : d.Terminal)
    (hi : I ∈ ideals P) (ht : d.At I.card) (ho : I ∉ c.central) :
    ∃ x ∈ d.H \ c.H, x ∉ Free d.H c.H ∧ c.Exceptional I x ∧
      ∀ y ∈ c.H, x ≤ y ∨ y ≤ x → (y ∈ I ↔ x ∈ I) := by
  obtain ⟨x,hx⟩ := (outside_iff (ideal_hull (hd.at_parent ht) hi)).mp ho
  obtain ⟨hn,y,hy,hxy⟩ := hx.comparable
  have hw := active_whole ht (hx.active hi (hd.at_parent ht))
  have hp : x ∈ d.H := by
    by_contra h
    have hf := hterm (hd.persistent hy) (mem_Q.mpr ⟨hw,h⟩)
    exact hxy.elim hf.2 hf.1
  refine ⟨x,mem_sdiff.mpr ⟨hp,hn⟩,?_,hx,fun _ hz h => hx.forces hi hz h⟩
  intro hf
  have h := (mem_Free.mp hf).2 y hy
  exact hxy.elim h.1 h.2

end Cell

section Moving
variable {ι : Type} {S : Finset ι} {f : ι → Cell P} {M : ι → Finset P}

def Separated (S : Finset ι) (f : ι → Cell P) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i).hi < (f j).lo ∨ (f j).hi < (f i).lo

theorem moving_overlap (hs : Separated S f) (hm : ∀ i ∈ S, M i ⊆ (f i).Q) (x : P) :
    (S.filter (fun i => x ∈ M i)).card ≤ 2 := by
  let g := fun i =>
    if (f i).lo < first x ∧ first x ≤ (f i).hi then first x else last x + 1
  have hpos (i : ι) (h : i ∈ S.filter (fun j => x ∈ M j)) :
      (f i).lo < g i ∧ g i ≤ (f i).hi := by
    obtain ⟨hi,hx⟩ := mem_filter.mp h
    have h := Cell.Q_switch (hm i hi hx)
    unfold g
    split
    · assumption
    · exact h.resolve_left (by assumption)
  have hb : (S.filter (fun i => x ∈ M i)).card ≤ ({first x,last x+1} : Finset ℕ).card := by
    apply card_le_card_of_injOn g
    · intro i _
      change g i ∈ ({first x,last x+1} : Finset ℕ)
      unfold g
      split <;> simp
    · intro i hi j hj he
      have h₁ := hpos i hi
      have h₂ := hpos j hj
      by_contra hn
      rcases hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hn with h | h <;> omega
  exact hb.trans (by simpa using card_insert_le (first x) ({last x+1} : Finset ℕ))

theorem moving_mass (hs : Separated S f) (hm : ∀ i ∈ S, M i ⊆ (f i).Q) (a : P → ℕ) :
    (∑ i ∈ S, mass a (M i)) ≤ 2 * mass a univ := by
  have he (i : ι) : mass a (M i) = ∑ x : P, if x ∈ M i then a x else 0 := by
    have hf : univ.filter (fun x => x ∈ M i) = M i := by ext; simp
    rw [← sum_filter,hf]
    rfl
  simp_rw [he]
  rw [sum_comm,mass,mul_sum]
  apply sum_le_sum
  intro x _
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (moving_overlap hs hm x)

end Moving

#print axioms Cell.terminal_exception
#print axioms moving_overlap
#print axioms moving_mass

end LevelProduct
