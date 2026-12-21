import DCDainiak
import Mathlib.Topology.Separation.Basic

/-! A finite topology with a prescribed number of open sets. -/
namespace DC

/-- Any topology, with no separation assumption in the minimum. -/
def HasTopology (k n : ℕ) : Prop :=
  ∃ X : Type, ∃ _ : Fintype X, ∃ t : TopologicalSpace X,
    Nat.card {s : Set X // t.IsOpen s} = k ∧ Nat.card X ≤ n

noncomputable def M (k : ℕ) := sInf {n | HasTopology k n}

def lowerTopology {X : Type} (r : X → X → Prop) : TopologicalSpace X where
  IsOpen := Down r
  isOpen_univ := fun _ _ _ _ => Set.mem_univ _
  isOpen_inter := fun _ _ hs ht x y hr hy => ⟨hs x y hr hy.1, ht x y hr hy.2⟩
  isOpen_sUnion := by
    intro s h x y hr hy
    obtain ⟨U,hU,hyU⟩ := hy
    exact ⟨U,hU,h U hU x y hr hyU⟩

theorem lower_t0 {X : Type} (r : X → X → Prop) (hr : OrderOK r) :
    @T0Space X (lowerTopology r) := by
  letI := lowerTopology r
  apply (t0Space_iff_exists_isOpen_xor'_mem X).mpr
  intro x y hxy
  have ho (a : X) : IsOpen {z | r z a} :=
    fun b c hbc hca => hr.2.1 b c a hbc hca
  by_cases e : r x y
  · exact ⟨{z | r z x}, ho x, Or.inl ⟨hr.1 x, fun g => hxy (hr.2.2 x y e g)⟩⟩
  · exact ⟨{z | r z y}, ho y, Or.inr ⟨hr.1 y,e⟩⟩

theorem small_topology {k : ℕ} (hk : 0 < k) :
    ∃ X : Type, ∃ _ : Fintype X, ∃ t : TopologicalSpace X,
      @T0Space X t ∧ Nat.card {s : Set X // t.IsOpen s} = k ∧
      Nat.card X ≤ Nat.log 2 k + 16*Nat.sqrt (Nat.log 2 k) + 14 := by
  obtain ⟨X,f,r,hr,hc,hn⟩ := small_order hk
  exact ⟨X,f,lowerTopology r,lower_t0 r hr,hc,hn⟩

theorem topology_bounds {k : ℕ} (hk : 0 < k) :
    Nat.clog 2 k ≤ M k ∧ M k ≤ Nat.log 2 k + 16*Nat.sqrt (Nat.log 2 k) + 14 := by
  obtain ⟨X,f,t,_,hc,hn⟩ := small_topology hk
  have ht : HasTopology k (Nat.log 2 k + 16*Nat.sqrt (Nat.log 2 k) + 14) :=
    ⟨X,f,t,hc,hn⟩
  refine ⟨?_,Nat.sInf_le (s := {n | HasTopology k n}) ht⟩
  have h : HasTopology k (M k) :=
    Nat.sInf_mem (s := {n | HasTopology k n}) ⟨_,ht⟩
  obtain ⟨Y,g,u,he,hy⟩ := h
  refine le_trans ?_ hy
  rw [Nat.clog_le_iff_le_pow Nat.one_lt_two, ← he]
  have hu : Nat.card (Set Y) = 2 ^ Nat.card Y := by
    rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective (fun s => s.1) Subtype.val_injective).trans_eq hu

#print axioms small_topology
#print axioms topology_bounds
end DC

