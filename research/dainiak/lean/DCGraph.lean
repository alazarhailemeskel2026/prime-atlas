import DCBase

/-!
Two disjoint copies of a finite partial order form the two parts of a graph.
Its cross edges encode the order, including the diagonal. Its maximal
independent sets correspond to the order ideals. The size bound uses the
injectivity of both projections in every bipartite graph.
-/
namespace DC

section Bipartite

variable {L R : Type} {e : L → R → Prop} {s : Set L × Set R}

/-- Maximality fills the whole left part compatible with the right part. -/
theorem MaxInd.left_eq (hs : MaxInd e s) :
    s.1 = {x | ∀ y ∈ s.2, ¬e x y} := by
  have h := hs.2 ({x | ∀ y ∈ s.2, ¬e x y}, s.2)
    (fun _ hx => hx) (fun x hx => hs.1 x hx) (Set.Subset.refl _)
  exact (congrArg Prod.fst h).symm

/-- The analogous description holds on the right. -/
theorem MaxInd.right_eq (hs : MaxInd e s) :
    s.2 = {y | ∀ x ∈ s.1, ¬e x y} := by
  have h := hs.2 (s.1, {y | ∀ x ∈ s.1, ¬e x y})
    (fun x hx _ hy => hy x hx) (Set.Subset.refl _) (fun y hy x hx => hs.1 x hx y hy)
  exact (congrArg Prod.snd h).symm

theorem left_injective (e : L → R → Prop) :
    Function.Injective (fun s : {s // MaxInd e s} => s.val.1) := by
  intro s t h
  change s.val.1 = t.val.1 at h
  apply Subtype.ext
  refine Prod.ext h ?_
  rw [s.property.right_eq, t.property.right_eq, h]

theorem right_injective (e : L → R → Prop) :
    Function.Injective (fun s : {s // MaxInd e s} => s.val.2) := by
  intro s t h
  change s.val.2 = t.val.2 at h
  apply Subtype.ext
  refine Prod.ext ?_ h
  rw [s.property.left_eq, t.property.left_eq, h]

end Bipartite

section FromOrder

variable {P : Type} {r : P → P → Prop}

/-- For order edges, the right side of a maximal independent set is an ideal. -/
theorem MaxInd.down (hr : OrderOK r) {s : Set P × Set P} (hs : MaxInd r s) :
    Down r s.2 := by
  intro x y hxy hy
  rw [hs.right_eq]
  intro z hz hzx
  exact hs.1 z hz y hy (hr.2.1 z x y hzx hxy)

/-- Every ideal gives a maximal independent set with one copy of each point. -/
theorem Down.maxInd (hr : OrderOK r) {i : Set P} (hi : Down r i) :
    MaxInd r (iᶜ, i) := by
  refine ⟨fun x hx y hy hxy => hx (hi x y hxy hy), ?_⟩
  intro t ht hl hr'
  apply Prod.ext
  · refine Set.Subset.antisymm ?_ hl
    intro x hx hxi
    exact ht x hx x (hr' hxi) (hr.1 x)
  · refine Set.Subset.antisymm ?_ hr'
    intro y hy
    change y ∈ i
    by_contra hyi
    exact ht y (hl hyi) y hy (hr.1 y)

def idealEquiv (hr : OrderOK r) :
    {i : Set P // Down r i} ≃ {s : Set P × Set P // MaxInd r s} where
  toFun i := ⟨(i.valᶜ, i.val), i.property.maxInd hr⟩
  invFun s := ⟨s.val.2, s.property.down hr⟩
  left_inv _ := rfl
  right_inv _ := right_injective r rfl

theorem order_mis (hr : OrderOK r) : mis r = ideals r :=
  (Nat.card_congr (idealEquiv hr)).symm

end FromOrder

theorem order_graph {k n : ℕ} (h : HasOrder k n) : HasGraph k (2*n) := by
  obtain ⟨P,inst,r,hr,hk,hn⟩ := h
  exact ⟨P,P,inst,inst,r,(order_mis hr).trans hk,by omega⟩

/-- Even the ceiling of the base-two logarithm is a lower bound on each part. -/
theorem graph_lower_clog {k n : ℕ} (h : HasGraph k n) : 2 * Nat.clog 2 k ≤ n := by
  obtain ⟨L,R,instL,instR,e,hk,hn⟩ := h
  have hl : Nat.clog 2 k ≤ Nat.card L := by
    rw [Nat.clog_le_iff_le_pow Nat.one_lt_two, ← hk, mis]
    have he : Nat.card (Set L) = 2 ^ Nat.card L := by
      rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]
    exact (Nat.card_le_card_of_injective _ (left_injective e)).trans_eq he
  have hr : Nat.clog 2 k ≤ Nat.card R := by
    rw [Nat.clog_le_iff_le_pow Nat.one_lt_two, ← hk, mis]
    have he : Nat.card (Set R) = 2 ^ Nat.card R := by
      rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]
    exact (Nat.card_le_card_of_injective _ (right_injective e)).trans_eq he
  omega

theorem graph_lower {k n : ℕ} (h : HasGraph k n) : 2 * Nat.log 2 k ≤ n :=
  (Nat.mul_le_mul_left 2 (Nat.log_le_clog 2 k)).trans (graph_lower_clog h)

end DC

