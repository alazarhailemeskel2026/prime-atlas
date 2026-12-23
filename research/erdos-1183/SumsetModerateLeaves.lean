import SumsetModerateProduct
import SumsetModerateCertificate

/-!
# Primary terminal pieces and the pooled certificate

When excess is large we charge all assigned rows of the terminal
cell. Otherwise only noncentral rows are charged there, using the
exceptional assignment bound. Any small-excess contributing leaf
also supplies both properties needed for the single central pool.
-/

set_option autoImplicit false
open Finset PilotTransfer MaskInduction WeightedLevel LevelProduct
open scoped Classical
noncomputable section
namespace SumsetModerate.Setting

variable {s : Setting} {D V : Finset (Finset s.H.carrier)}
    {c : Cell s.H.carrier} {p : Leaf s.H.carrier} {g m b : ℕ}

def payAll (s : Setting) (p : Leaf s.H.carrier) : Prop :=
  ¬ Small s.T (persistent s.H p.cell.H) s.k

theorem leaf_padding (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b)
    (hp : p ∈ leaves c) (hsub : D ⊆ V) (hn : (Cells.atLeaf D p).Nonempty) :
    Padding s g (s.enlarged p.cell.H).card g p.Ψ := by
  have h := (leaves_charged c).toPartition
  have hf := Cells.persistent_inside hp
  have he := Cells.extra_mass hv hp hsub hn
  have ht : ∃ t : ℤ, ∀ x ∈ supportZ s.H.weight c.H, ∀ y ∈ supportZ s.H.weight (p.extra c),
      t+x+y ∈ supportZ s.H.weight p.cell.H :=
    ⟨WeightedPoset.mass s.H.weight (Pre p.cell.H c.H),
      fun _ hx _ hy => h.support_translate hp hx hy⟩
  have hfree := free_count hv ht he
  obtain ⟨J,hJ⟩ := hn
  have hc := active_cap (s := s) J.card_le_univ (Cell.H_active (Cells.mem_atLeaf.mp hJ).2)
  obtain ⟨ha,hz,ha'⟩ := s.sizes p.cell.H
  have hm := hv.toCluster.row_le.trans (card_le_card hf)
  have hpath := (h.route _ hp).first_and_free
  exact primary_padding (s := s) (h := p.h) hv.eligible hc.size hm
    (ha.trans ha') (ha.trans hz) (psi_pos p.path)
    (h.psi_le hp) (Nat.pow_le_pow_left hpath 4) hfree

theorem primary_piece (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b)
    (hV : V ⊆ WeightedPoset.ideals s.H.carrier) (hp : p ∈ leaves c) :
    let D := Cells.atLeaf (if s.payAll p then V else V \ c.central) p
    D.Nonempty → 4*p.Ψ ≤ g ∧
      (D.card : ℝ) ≤ s.p.terminal*s.cost*
        (((g/(4*p.Ψ) : ℕ) : ℝ)+1+WeightedPoset.mass s.H.weight p.cell.Q)*
        (decay (terminalRate s.S.θ) b+error s.d) := by
  let E := if s.payAll p then V else V \ c.central
  have hsub : E ⊆ V := by
    unfold E
    split
    · exact Subset.rfl
    exact sdiff_subset
  let D := Cells.atLeaf E p
  change D.Nonempty → _
  intro hn
  have hd : D ⊆ V := fun _ hi => hsub (Cells.mem_atLeaf.mp hi).1
  have hpad := leaf_padding hv hp hsub hn
  have h := Cells.terminal_choice (H := s.H) hp (hsub.trans hV) hn
  have hf := Cells.persistent_inside hp
  have hs : Saved s.T (persistent s.H p.cell.H) s.k (projected p.cell.H D).card := by
    by_cases hpay : s.payAll p
    · exact .inl (le_of_not_gt hpay)
    obtain ⟨J,hJ⟩ := hn
    have hcert := certify hv hf (hd hJ) (h.active J hJ) (not_not.mp hpay)
    apply hcert.restricted hp h.nonempty
    intro I hi
    obtain ⟨hi,ht⟩ := Cells.mem_atLeaf.mp hi
    change I ∈ E at hi
    rw [show E = V \ c.central from if_neg hpay] at hi
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hi
    exact ⟨hV hi,ht,ho⟩
  have hb : b ≤ (s.enlarged p.cell.H).card := by
    obtain ⟨ha,hz,_⟩ := s.sizes p.cell.H
    exact hv.toCluster.higher_le.trans ((card_le_card hf).trans
      ((Nat.le_of_succ_le ha).trans hz))
  exact ⟨hpad.fits, count_product hv h hd hf (Cells.moving_inside hp) hpad
    h.restricted.1 h.restricted.2 hs (single_price s.S.θ hb)⟩

theorem pool_of_small_leaf (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b)
    (h : ∃ p ∈ leaves c, ¬s.payAll p ∧ (Cells.atLeaf V p).Nonempty) :
    PoolBound s c g b := by
  obtain ⟨p,hp,hs,J,hJ⟩ := h
  obtain ⟨hv',ht⟩ := Cells.mem_atLeaf.mp hJ
  have hf := Cells.persistent_inside hp
  have hcert := certify hv hf hv' (Cell.H_active ht) (not_not.mp hs)
  exact hcert.pool hv hf

#print axioms leaf_padding
#print axioms primary_piece
#print axioms pool_of_small_leaf
end SumsetModerate.Setting

/-!
## Terminal products of the second partition

We lift the new persistent factor from the moving order Q₀ back
to the original poset, where it lies freely beside c.H. Small
excess is impossible by the comparison bound in the initial
factor. The composed eligibility estimates and the exponential
path bound pay for the second padding. We retain separate decay
factors for the primary and secondary higher counts.
-/

namespace SumsetModerate.Setting

variable {s : Setting} {D V : Finset (Finset s.H.carrier)} {c : Cell s.H.carrier}
    {e : Cell ↥c.Q₀} {p : Leaf ↥c.Q₀} {g m b y n u : ℕ}

/-- The secondary cells are indexed by the original assigned ideals. -/
def Secondary (s : Setting) (c : Cell s.H.carrier) (g : ℕ)
    (D : Finset (Finset s.H.carrier)) (e : Cell ↥c.Q₀) (y n u : ℕ) : Prop :=
  Bands.Cluster (moving s.H c.base c.Q₀) g 1 D
    (fun I => (piece c.Q₀ I).card) e y n u

private theorem free_support (s : Setting) (c : Cell s.H.carrier) (p : Leaf ↥c.Q₀) :
    ∃ t : ℤ, ∀ x ∈ supportZ s.H.weight c.H, ∀ y ∈ supportZ s.H.weight (spread p.cell.H),
      t+x+y ∈ supportZ s.H.weight (c.H ∪ spread p.cell.H) := by
  refine ⟨0,?_⟩
  intro x hx y hy
  rw [zero_add,supportZ_union _ (Cells.secondary_parallel c p)]
  exact mem_sums.mpr ⟨x,hx,y,hy,rfl⟩

private theorem secondary_subset (hp : p ∈ leaves e) :
    e.H.card ≤ (c.H ∪ spread p.cell.H).card := by
  have h := card_le_card (Cells.persistent_inside hp)
  exact h.trans ((spread_card p.cell.H).ge.trans (card_le_card subset_union_right))

private theorem path_exponential {P : Type} [Fintype P] [PartialOrder P]
    {e : Cell P} {p : Leaf P} (hp : p ∈ leaves e) : p.Ψ ≤ (2^p.cell.H.card)^4 := by
  have hpath := ((leaves_charged e).toPartition.route _ hp).exponential
  exact Nat.pow_le_pow_left
    (hpath.trans (Nat.pow_le_pow_right (by decide) (card_le_card sdiff_subset))) 4

theorem second_padding (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b)
    (he : s.Secondary c g D e y n u)
    (hp : p ∈ leaves e) (hsub : D ⊆ V) (hd : D ⊆ c.central)
    (hn : (Cells.atSecondary c D p).Nonempty) :
    Padding s g (s.enlarged (c.H ∪ spread p.cell.H)).card y p.Ψ := by
  unfold Secondary at he
  let F := c.H ∪ spread p.cell.H
  have hc := Cells.secondary_choice (H := s.H) hp hd (fun I hi => hv.level _ (hsub hi)) hn
  have hcap := chosen_cap (s := s) hc
  have hm := Cells.secondary_mass hv hp hsub hd hn
  have hcount := free_count hv (s.free_support c p) hm
  rw [spread_card] at hcount
  have hr := (leaves_charged e).toPartition
  have hsize : p.h ≤ J F := (J_spread p.cell.H).ge.trans (J_mono subset_union_right)
  have hb := path_exponential hp
  have h₁ : m ≤ F.card := hv.toCluster.row_le.trans (card_le_card subset_union_left)
  have h₂ : n ≤ F.card := he.row_le.trans (secondary_subset hp)
  obtain ⟨ha,hz,hh⟩ := s.sizes F
  have hh' := (Nat.le_of_succ_le ha).trans hh
  have hz' := (Nat.le_of_succ_le ha).trans hz
  exact secondary_padding (s := s) (h := J F) hv.eligible he.eligible hcap.size
    (h₁.trans hh') (h₂.trans hh') (h₁.trans hz') (h₂.trans hz')
    (psi_pos p.path) he.le ((hr.psi_le hp).trans (Nat.pow_le_pow_left hsize 8)) hb hcount

theorem secondary_piece (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b)
    (he : s.Secondary c g D e y n u)
    (hp : p ∈ leaves e) (hsub : D ⊆ V) (hd : D ⊆ c.central)
    (hn : (Cells.atSecondary c D p).Nonempty) :
    4*p.Ψ ≤ y ∧ ((Cells.atSecondary c D p).card : ℝ) ≤ s.p.terminal*s.cost*
      (((y/(4*p.Ψ) : ℕ) : ℝ)+1+WeightedPoset.mass (moving s.H c.base c.Q₀).weight p.cell.Q)*
      (decay (terminalRate s.S.θ) b * decay (terminalRate s.S.θ) u + error s.d) := by
  let F := c.H ∪ spread p.cell.H
  have hpad := second_padding hv he hp hsub hd hn
  unfold Secondary at he
  have h := Cells.secondary_choice (H := s.H) hp hd (fun I hi => hv.level _ (hsub hi)) hn
  have hv' : Cells.atSecondary c D p ⊆ V :=
    fun _ hi => hsub (Cells.mem_atSecondary.mp hi).1
  have hs : Saved s.T (persistent s.H F) s.k (J F) := by
    left
    apply le_of_not_gt
    intro hsmall
    obtain ⟨I,hI⟩ := hn
    have cert := certify hv (F := F) subset_union_left (hv' hI) (h.active I hI) hsmall
    obtain ⟨x,hx⟩ := Cells.leaf_nonempty he hp
    have hx' := (spread_at _).mpr hx
    exact cert.no_free (mem_union_right c.H hx')
      (fun _ hy => Cells.secondary_parallel c p hy hx')
  have hz : F.card ≤ (s.enlarged F).card := by
    obtain ⟨ha,hz,_⟩ := s.sizes F
    exact (Nat.le_of_succ_le ha).trans hz
  have hb := hv.toCluster.higher_le.trans ((card_le_card subset_union_left).trans hz)
  have hu := he.higher_le.trans ((secondary_subset hp).trans hz)
  have hsum := count_product hv h hv' subset_union_left (Cells.secondary_inside c p)
    hpad le_rfl h.count hs (split_price s.S.θ hb hu)
  rw [spread_mass] at hsum
  exact ⟨hpad.fits,hsum⟩

theorem secondary_cell (hv : Bands.Primary s.H s.d s.p.r s.p.κ V c g m b)
    (he : s.Secondary c g D e y n u) (hsub : D ⊆ V) (hd : D ⊆ c.central) :
    (D.card : ℝ) ≤ 2*s.p.terminal*s.cost*
      ((y : ℝ)+WeightedPoset.mass (moving s.H c.base c.Q₀).weight e.Q)*
      (decay (terminalRate s.S.θ) b * decay (terminalRate s.S.θ) u + error s.d) := by
  have hR := add_nonneg (mul_nonneg (decay_pos (terminalRate s.S.θ) b).le
    (decay_pos (terminalRate s.S.θ) u).le) (error_nonneg s.d)
  have hD : ∀ I ∈ D, e.At (piece c.Q₀ I).card := by
    unfold Secondary at he
    exact he.level
  exact Cells.secondary_bound c D e y hD s.p.terminal_nonneg s.cost_pos.le hR
    (fun p hp => secondary_piece hv he hp hsub hd)

#print axioms second_padding
#print axioms secondary_piece
#print axioms secondary_cell
end SumsetModerate.Setting
