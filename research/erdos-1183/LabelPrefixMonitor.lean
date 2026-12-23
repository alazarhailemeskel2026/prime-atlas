import LabelPrefixGains
import MonitorListsFamily

/-!
# Precursor data for the individual and list monitors

A fixed group retains its slow selection and its allowed anchors at all
stages. Before sampling the new signs, normalize the prior weights by
2^(Γ+r). The initial marker count pays at stage zero. At a successor
the projected sum bound and a single polynomial extension cost suffice.
The four-class condition is imposed before restricting eligibility.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace LabelPrefix.Group
variable {L V W X β : Type} {N : ℕ} {K : Keys L V N} {F : Family K W X}
  [Fintype X] (G : Group F) (g : ℕ → V → ℝ)

structure Incoming (i : ℕ) (Γ r : ℝ) : Prop where
  pos : ∀ w ∈ G.R i, 0 < G.prior g w
  total : ∀ v, (∑ w ∈ G.through i v, G.prior g w) ≤ (2:ℝ)^(Γ+r)

def Four (cls : V → β) (i lim : ℕ) : Prop :=
  ∀ T : Finset β, T.card = 4 →
    ((G.R i).filter fun w => T ⊆ (G.anchor w).image cls).card ≤ lim

variable {i m lim : ℕ} {Γ r : ℝ}

theorem incoming_zero [Fintype W] (hr : 0 ≤ r)
    (h : ∀ u, ((G.initial u).card:ℝ) ≤ (2:ℝ)^Γ) :
    G.Incoming g 0 Γ r := by
  refine ⟨fun w _ => by rw [G.prior_zero]; exact zero_lt_one,?_⟩
  intro v
  simp only [prior_zero,sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (G.first_count v)).trans ((h _).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_add_of_nonneg_right hr)))

theorem incoming_succ (hd : F.Distinct) (hs : G.Short m)
    (hp : (poly m : ℝ) ≤ (2:ℝ)^r) (hg : ∀ j v, 0 < g j v)
    (h : ∀ u, (∑ w ∈ G.through i u, G.Y g w) ≤ (2:ℝ)^Γ) :
    G.Incoming g (i+1) Γ r := by
  refine ⟨fun w _ => G.prior_pos g hg w,?_⟩
  intro v
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),mul_comm]
  refine (G.precursor hd hs (Y := G.Y g) (fun w _ => (G.Y_pos g hg w).le) v).trans ?_
  exact mul_le_mul hp (h _) (sum_nonneg fun w _ => (G.Y_pos g hg w).le) (by positivity)

theorem normalized (hp : G.Incoming g i Γ r) (v : V) :
    (∑ w ∈ G.through i v, G.prior g w / (2:ℝ)^(Γ+r)) ≤ 1 := by
  rw [← sum_div]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < 2^(Γ+r))).mpr (by
    rw [one_mul]; exact hp.total v)

theorem four_eligible {cls : V → β} (hf : G.Four cls i lim) (eligible : V → Prop) (v : V)
    (B : Finset β) (hB : B.card = 4) :
    ((G.through i v).filter fun w => B ⊆ (G.sites eligible w).image cls).card ≤ lim := by
  refine (card_le_card ?_).trans (hf B hB)
  intro w hw
  obtain ⟨hw,hsub⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨(G.mem_through.mp hw).1,
    hsub.trans (image_subset_image (G.sites_sub eligible w))⟩

def monitor (eligible : V → Prop) (cls : V → β)
    (hs : G.Short m) (hp : G.Incoming g i Γ r)
    (hi : ∀ w ∈ G.R i, Set.InjOn cls (G.anchor w)) (hf : G.Four cls i lim) :
    MonitorLists.Family (F.Record i) V β where
  R := G.R i
  anchor := G.anchor
  sites := G.sites eligible
  cls := cls
  p w := G.prior g w / (2:ℝ)^(Γ+r)
  m := m
  lim := lim
  used := G.used
  size := G.size hs
  sub w _ := G.sites_sub eligible w
  inj w hw := (hi w hw).mono (G.sites_sub eligible w)
  pos w hw := div_pos (hp.pos w hw) (by positivity)
  total := G.normalized g hp
  four := G.four_eligible hf eligible

#print axioms incoming_zero
#print axioms incoming_succ
#print axioms normalized
#print axioms monitor
end LabelPrefix.Group
