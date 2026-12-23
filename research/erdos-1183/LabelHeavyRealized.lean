import LabelHeavySlow
import LabelHeavyFiber
import ForcedWordThrough
import ForcedWordGrid
import RealizedLabelsSlow

/-!
# Middle incidence on ordinary progressions

At a prescribed heavy enlarged letter the four-site slow-word argument
and the fixed-word geometry spend half the available budget each.
The result bounds the actual observation of the middle sentinel test.
Its proof works with any ordinary family of progressions through a heavy
anchor, including those with few heavy positions. The original internal
test with at least half heavy positions is a restriction.

The realized key uses the full matrix, geometric and parity tuple.
The retained-index conditions give ordinary ticks on each component,
and high auxiliary labels are fixed by the grid law. The cutoff depends
only on the dimension, lower length ratio and forcing probability after
fixing the scale-uniform norm and auxiliary estimate.
-/

set_option autoImplicit false
open Filter Finset Real ForcedWord GeoLabel
open scoped Classical
noncomputable section

namespace LabelHeavy

section

variable {σ γ β : Type} [Fintype σ] {m k N C : ℕ} {c : Config}
  {slow : ℕ → β} {F : Aux β} {ε p r : ℝ}
  {P : Through.Start → Prop}

abbrev start (z : Through.Start) := z.1
abbrev step (z : Through.Start) := z.2

theorem at_scale (S : Schedule) (M : Table σ γ)
    (h : Room (Table.rate (Fintype.card σ)) ε m)
    (hg : HeavyEstimate 1 2 ε m)
    (hk : (k:ℝ) ≤ m)
    (hkey : Key S M start step slow)
    (g : Through.Grid c N C S.geo slow F)
    (hr : Refines slow S.geo)
    (hd : ∀ a, P a → AtScale m a.2)
    (hf : ∀ a, P a → Inside N a.1 a.2 k)
    (ho : ∀ a, P a → c.ordinary m a.1 a.2 k)
    (hs : S.OrdinaryFamily start step (fun _ => k) m P)
    (ht : M.Ordinary start step (fun _ => k) m P)
    (v : Enlarged β S.geo)
    (hv : ∀ a, P a → ∃ i ∈ heavy slow m a.1 a.2 k,
      extend slow S.geo F (a.1 + i*a.2) = v) :
    Bits P (Through.part (extend slow S.geo F) k (Through.chosen slow m k)) (2 * ε * m) := by
  have hpos : 0 < m := lt_of_lt_of_le (by decide : 0 < 16) h.size
  have hslow := slow_cost S M start step slow h hkey (Nat.cast_le.mp hk) hd hs ht v.1
    (fun a ha => by
      obtain ⟨i,hi,he⟩ := hv a ha
      exact ⟨i,hi,congrArg Prod.fst he⟩)
  have H := joint_bits hpos hk hg S.large hr
    (fun a ha => tail g.geo g.high_label (hf a ha) (ho a ha)) v hv hslow
  exact H.determines (fun _ _ _ _ he => congrArg Prod.snd he)

def share (r p : ℝ) := cs p * r / 256

theorem share_pos (hr : 0 < r) (hp : 0 < p) : 0 < share r p := by
  unfold share cs
  positivity

theorem share_eq (c : Config) (p : ℝ) :
    slope c p / 64 = 2 * share c.lower p := by
  unfold slope share
  ring

end

open RealizedLabels

variable {σ γ : Type} [Fintype σ] {m k N C : ℕ} {c : Config}
  (S : Schedule) (M : Table σ γ) {ε p r : ℝ}

theorem realized_key : Key S M start step (slow S M) := by
  intro a b i
  rw [slow_at S M start step a i, slow_at S M start step b i, Prod.mk.injEq]

theorem realized_refines : Refines (slow S M) S.geo := by
  intro n t h j hj
  exact ((slow_eq S M n t).mp h).2.1 j hj

theorem middle_at
    (F : Aux (Slow S M)) (hr : Retained c S M)
    (g : Through.Grid c N C S.geo (slow S M) F)
    (h : Room (Table.rate (Fintype.card σ)) ε m)
    (hg : HeavyEstimate 1 2 ε m)
    (hm : c.start ≤ m) (hk : c.Middle m k)
    (v : Enlarged (Slow S M) S.geo) :
    Bits (Through.HeavyAt c N (slow S M) (extend (slow S M) S.geo F) m k v)
      (Through.part (extend (slow S M) S.geo F) k (Through.chosen (slow S M) m k))
      (2 * ε * m) := by
  let P := Through.HeavyAt c N (slow S M) (extend (slow S M) S.geo F) m k v
  have ho (a : Through.Start) (ha : P a) : c.ordinary m a.1 a.2 k :=
    c.internal_ordinary hm ha.internal
  have hs : S.OrdinaryFamily start step (fun _ => k) m P := by
    intro a ha
    apply hr.ordinary start step
    rintro b rfl
    exact ho _ ha
  exact at_scale (P:=P) S M h hg (middle_length hk) (realized_key S M) g (realized_refines S M)
    (fun _ ha => ha.step) (fun _ ha => ha.fit) ho
    hs (hr.table_ordinary start step (fun _ => k) ho) v (fun _ ha => ha.anchor)

/-- No N-dependent threshold, even if the table and auxiliary frequencies
are reselected on each finite interval. -/
theorem heavy_of_estimate (s : ℕ) (hr : 0 < r) (hp : 0 < p)
    (hgeom : ∀ᶠ m : ℕ in atTop, HeavyEstimate 1 2 (share r p) m) :
    ∃ m₀ : ℕ, ∀ {σ γ : Type} [Fintype σ], Fintype.card σ = s →
      ∀ (S : Schedule) (M : Table σ γ) (c : Config) (N C : ℕ) (F : Aux (Slow S M)),
      c.lower = r → m₀ ≤ c.start → Retained c S M →
      Through.Grid c N C S.geo (slow S M) F →
      Through.Heavy c N (slow S M) (extend (slow S M) S.geo F) p := by
  have hall := (eventual_room (Table.rate_nonneg s) (share_pos hr hp)).and hgeom
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp hall
  refine ⟨m₀,?_⟩
  intro σ γ inst hs S M c N C F hl hm hret g m hstart k hk v
  obtain ⟨h,hg⟩ := hm₀ m (hm.trans hstart)
  rw [← hs] at h
  rw [share_eq, hl]
  exact middle_at S M F hret g h hg hstart hk v

#print axioms at_scale
#print axioms share_eq
#print axioms realized_key
#print axioms realized_refines
#print axioms middle_at
#print axioms heavy_of_estimate

end LabelHeavy
