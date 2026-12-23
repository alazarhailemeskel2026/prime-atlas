import LocalDeletionScales

/-!
# Incidence inputs for initial markers

Whole words use the scale x, light rows use x^0.96. For the latter a
through-letter count exp(C x^0.96) suffices, even though the available
count has the smaller exponent 0.80. For the supply condition a cluster
represents one anchor and matrix class with the anchor already removed.
Its threshold bound uses the number of classes and all record counts.
All exponents b for matrix class counts use natural logarithms.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker

structure Line (L : Type) where
  sites : Finset L
  scale : ℕ

/-- Records sharing an anchor, split so that off-anchor letters within
one color are disjoint. The indexing types retain multiplicities. -/
structure Cluster (L : Type) (k : ℕ) where
  scale : ℕ
  stage : Fin (k+1)
  b : ℝ
  Color : Type
  [colors : Fintype Color]
  Index : Color → Type
  [records : ∀ c, Fintype (Index c)]
  sites : ∀ c, Index c → Finset L

attribute [instance] Cluster.colors Cluster.records

variable {L U H : Type} [Fintype L] [DecidableEq L] [Fintype U] [Fintype H] {k : ℕ}
  {P : Parameters} {a C : ℝ} {N : ℕ}

open Scale

/-- Minimum size, minimum scale and maximum count through a letter. -/
structure Lines (A : U → Line L) (N : ℕ) (a C : ℝ) (w : ℝ → ℝ) : Prop where
  large : ∀ i, N ≤ (A i).scale
  length : ∀ i, a * w (A i).scale ≤ (A i).sites.card
  through : ∀ u n, (((univ.filter fun i => u ∈ (A i).sites).filter fun i =>
    (A i).scale = n).card : ℝ) ≤ Real.exp (C * w n)

/-- Number of markers strictly above the bottom stage on this line. -/
def Line.active (A : Line L) (m : L → Fin (k+1)) : ℕ :=
  Family.count (fun u : ↥A.sites => ⊥ < m u.val)

namespace Cluster

variable (G : Cluster L k)

def block (P : Parameters) (a : ℝ) (c : G.Color) : Block L k where
  I := G.Index c
  row := G.sites c
  stage := G.stage
  δ := need G.scale
  μ₀ := amount P a G.scale
  a := first G.scale
  D := 2 * loss G.scale
  y := saving P a G.scale

/-- This is the number of deficient off-anchor records, so it bounds
the number still deficient after the anchor is included. -/
def weak (m : L → Fin (k+1)) : ℝ :=
  ∑ c : G.Color, (Family.count (fun j : G.Index c =>
    (Family.count (fun u : ↥(G.sites c j) => m u.val = G.stage) : ℝ) < need G.scale) : ℝ)

def used (c : G.Color) (u : L) : Prop := ∃ j, u ∈ G.sites c j

/-- The supply hypotheses for a single cluster, with all color classes
using the same scale and target stage. -/
structure Input (N : ℕ) (a : ℝ) : Prop where
  large : N ≤ G.scale
  stage : (G.stage.val : ℝ) ≤ (994/1000) * Real.logb 2 G.scale
  separate : ∀ c i j u, u ∈ G.sites c i → u ∈ G.sites c j → i = j
  length : ∀ c j, a * G.scale ≤ (G.sites c j).card
  base : a * G.scale ≤ G.b
  colors : (Fintype.card G.Color : ℝ) ≤ Real.exp (G.b / 4)
  count : (∑ c : G.Color, (Fintype.card (G.Index c) : ℝ)) ≤ Real.exp (G.b + error G.scale)

variable {G}

omit [Fintype L] [DecidableEq L] in
theorem Input.ready (h : G.Input N a) (ha : 0 < a) (hl : Large P a C G.scale)
    (c : G.Color) : (G.block P a c).Ready P := by
  refine ⟨h.separate c, ?_, amount_pos ha hl.one, hl.level, hl.gap⟩
  exact fun j => P.mean_lower hl.one ha.le h.stage (h.length c j)

omit [Fintype L] [DecidableEq L] in
theorem Input.price (h : G.Input N a) (ha : 0 < a) (hl : Large P a C G.scale)
    (c : G.Color) : ((G.block P a c).group P).price ≤
      P.η⁻¹ * G.scale * Real.exp (-(C * G.scale + (G.scale:ℝ))) := by
  have hy : 0 ≤ saving P a G.scale := div_nonneg (amount_pos ha hl.one).le (by norm_num)
  refine (Block.price (G.block P a c) P hl.one h.stage hy).trans ?_
  rw [div_eq_mul_inv,mul_comm (G.scale:ℝ) P.η⁻¹]
  exact mul_le_mul_of_nonneg_left (Real.exp_monotone (neg_le_neg hl.gain))
    (mul_nonneg (inv_pos.mpr P.eta_pos).le (Nat.cast_nonneg _))

omit [Fintype L] [DecidableEq L] in
theorem Input.combine (h : G.Input N a) (hl : Large P a C G.scale)
    {m : L → Fin (k+1)} (hg : ∀ c, ((G.block P a c).group P).Good m) :
    G.weak m ≤ Real.exp (G.b - loss G.scale) := by
  have ht := aggregate (fun c => (G.block P a c).group P) m hg
    (a := (⌈Real.exp (first G.scale)⌉₊:ℝ)) (b := Real.exp (-(2 * loss G.scale)))
    (fun c => (G.block P a c).threshold_upper)
  exact ht.trans (hl.combine h.base h.colors h.count)

end Cluster

def groups (G : H → Cluster L k) (P : Parameters) (a : ℝ) (j : Σ i, (G i).Color) :=
  ((G j.1).block P a j.2).group P

/-- A global count for incidences at an off-anchor letter. -/
def Through (G : H → Cluster L k) (C : ℝ) : Prop :=
  ∀ u n, (((univ.filter fun j : Σ i, (G i).Color => (G j.1).used j.2 u).filter
    fun j => (G j.1).scale = n).card : ℝ) ≤ Real.exp (C * n)

variable {A : U → Line L} {w : ℝ → ℝ} {G : H → Cluster L k}

omit [Fintype L] in
/-- This bound on the two kinds of row gives one quarter of the site
budget to each kind. -/
theorem Lines.price (h : Lines A N a C w)
    (hw : ∀ x : ℝ, 1 ≤ x → light x ≤ w x)
    (hscale : ∀ n : ℕ, N ≤ n → Large P a C n)
    (hy : C + 1 ≤ P.β * P.y * a) (u : L) :
    (∑ i with u ∈ (A i).sites, (P.upper (A i).sites).price) ≤ P.τ / 4 := by
  apply sum_budget _ (fun i => (A i).scale) _ (by linarith [P.tau_pos])
  intro n
  by_cases hn : N ≤ n
  · have ht := hscale n hn
    refine le_trans ?_ ht.upper
    refine by_count (p := 96/100) _ _ (Nat.cast_nonneg n) (inv_pos.mpr P.R_pos).le (h.through u n) ?_
    intro i hi
    have he : (A i).scale = n := (mem_filter.mp hi).2
    have hlen := h.length i
    rw [he] at hlen
    have hh := hw n ht.one
    have hw0 := (Real.rpow_nonneg (Nat.cast_nonneg n) (96/100:ℝ)).trans hh
    have hcost : C*w n + light n ≤ (A i).sites.card * (P.β * P.y) := by
      calc
        _ ≤ (C+1)*w n := by linarith
        _ ≤ (P.β * P.y * a)*w n := mul_le_mul_of_nonneg_right hy hw0
        _ ≤ _ := by
          rw [mul_assoc (P.β*P.y),mul_comm ((A i).sites.card:ℝ)]
          exact mul_le_mul_of_nonneg_left hlen (mul_pos P.beta_pos P.rate_pos).le
    change Real.exp (-((A i).sites.card * (P.β * P.y))) / P.R ≤ _
    rw [div_eq_mul_inv,mul_comm _ P.R⁻¹]
    exact mul_le_mul (le_mul_of_one_le_right (inv_pos.mpr P.R_pos).le ht.one)
      (Real.exp_monotone (neg_le_neg hcost)) (Real.exp_pos _).le
      (mul_nonneg (inv_pos.mpr P.R_pos).le (Nat.cast_nonneg _))
  · have he : ((univ.filter fun i => u ∈ (A i).sites).filter
        fun i => (A i).scale = n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun i hi => hn ((mem_filter.mp hi).2 ▸ h.large i)
    rw [he,sum_empty]
    exact mul_nonneg (by linarith [P.tau_pos]) (step_nonneg (Nat.cast_nonneg _))

omit [Fintype L] [DecidableEq L] in
theorem groups_price (h : ∀ i, (G i).Input N a) (hg : Through G C)
    (ha : 0 < a) (hscale : ∀ n : ℕ, N ≤ n → Large P a C n) (u : L) :
    (∑ j with (groups G P a j).uses u, (groups G P a j).price) ≤ P.τ / 2 := by
  apply sum_budget _ (fun j => (G j.1).scale) _ (half_pos P.tau_pos).le
  intro n
  by_cases hn : N ≤ n
  · have ht := hscale n hn
    have hs : P.η⁻¹ * n * Real.exp (-((n:ℝ) ^ (1:ℝ))) ≤ P.τ / 2 * step n := by
      simpa only [Real.rpow_one] using ht.supply
    refine le_trans ?_ hs
    refine by_count (p := 1) _ _ (Nat.cast_nonneg n) (inv_pos.mpr P.eta_pos).le (hg u n) ?_
    intro j hj
    have he : (G j.1).scale = n := (mem_filter.mp hj).2
    subst n
    simpa only [Real.rpow_one] using (h j.1).price ha ht j.2
  · have he :
        ((univ.filter fun j => (groups G P a j).uses u).filter
          fun j => (G j.1).scale = n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun j hj => hn ((mem_filter.mp hj).2 ▸ (h j.1).large)
    rw [he,sum_empty]
    exact mul_nonneg (half_pos P.tau_pos).le (step_nonneg (Nat.cast_nonneg _))

end Marker
end LocalDeletion
end

/-!
# The initial markers on abstract incidence data

The scale cutoff precedes all finite choices of letters, stages, lines and
clusters. Whole words and light rows obey the same fraction bound. The
supply statement counts deficient records without using the anchor. Thus
the same bound applies if one also tests the anchor. Inputs are the
length and incidence estimates coming from the earlier label arguments.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace LocalDeletion
namespace Marker
open Scale

/-- A uniform cutoff with the conclusions of the initial marker lemma.
The scale argument for each family of lines controls both their lengths
and their logarithmic counts. Clusters are indexed separately for each
anchor and matrix class. -/
def Admits (β a C : ℝ) (N : ℕ) : Prop :=
  ∀ {L W D H : Type} [Fintype L] [DecidableEq L] [Fintype W] [Fintype D]
      [Fintype H] {k : ℕ} (A : W → Line L) (B : D → Line L) (G : H → Cluster L k),
    Lines A N a C id → Lines B N a C light →
    (∀ i, (G i).Input N a) → Through G C →
    ∃ m : L → Fin (k+1),
      (∀ i, ((A i).active m : ℝ) ≤ (A i).sites.card * β) ∧
      (∀ i, ((B i).active m : ℝ) ≤ (B i).sites.card * β) ∧
      ∀ i, (G i).weak m ≤ Real.exp ((G i).b - loss (G i).scale)

theorem admit_of_large {P : Parameters} {a C : ℝ} {N : ℕ}
    (ha : 0 < a) (hy : C + 1 ≤ P.β * P.y * a)
    (hscale : ∀ n : ℕ, N ≤ n → Large P a C n) : Admits P.β a C N := by
  intro L W D H _ _ _ _ _ k A B G ha' hb' hg ht
  let F := Sum.elim (fun i => P.upper (A i).sites) (fun i => P.upper (B i).sites)
  have hf (i : W ⊕ D) : (F i).Valid (P.trial L k) := by
    cases i <;> exact P.upper_valid _ _
  have hs (i : Σ j, (G j).Color) : (groups G P a i).Valid (P.trial L k) :=
    ((hg i.1).ready ha (hscale _ (hg i.1).large) i.2).valid
  have hfull : ∀ x : ℝ, 1 ≤ x → light x ≤ id x := by
    intro x hx
    simpa only [Real.rpow_one, id] using
      Real.rpow_le_rpow_of_exponent_le hx (show (96/100:ℝ) ≤ 1 by norm_num)
  have ht' (u : L) : (∑ i with u ∈ (F i).row, (F i).price) ≤ P.τ / 2 := by
    have h1 := ha'.price hfull hscale hy u
    have h2 := hb'.price (fun _ _ => le_rfl) hscale hy u
    rw [sum_filter,Fintype.sum_sum_type]
    rw [sum_filter] at h1 h2
    exact (add_le_add h1 h2).trans (by linarith)
  obtain ⟨m,hf',hs'⟩ := assignment (P.trial L k) F (groups G P a) hf hs ht'
    (groups_price hg ht ha hscale)
  refine ⟨m, fun i => hf' (.inl i), fun i => hf' (.inr i), ?_⟩
  exact fun i => (hg i).combine (hscale _ (hg i).large) (fun c => hs' ⟨i,c⟩)

/-- The scale threshold depends only on β, the common length/base
constant a, and the upper incidence constant C. -/
theorem initial_markers {β a C : ℝ} (hb : 0 < β) (ha : 0 < a) (hc : 0 ≤ C) :
    ∃ N : ℕ, Admits β a C N := by
  let y := (C + 1) / (β * a)
  have hy : 0 < y := div_pos (by linarith) (mul_pos hb ha)
  obtain ⟨P,hβ,he,_⟩ := Parameters.exists_params hb hy
    (show (0:ℝ) < 1/20000 by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := cutoff P ha C
  have h : C + 1 ≤ P.β * P.y * a := by
    rw [hβ,he,mul_comm β,mul_assoc]
    exact (div_mul_cancel₀ _ (mul_pos hb ha).ne').symm.le
  exact ⟨N,hβ ▸ admit_of_large ha h hN⟩

#print axioms initial_markers

end Marker
end LocalDeletion
end
