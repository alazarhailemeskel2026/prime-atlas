import ForcedWordIncidence
import GeoLabelRates

/-!
# From incidence in bits to fixed-length event counts

Whole words require one prescribed enlarged letter. The middle test
prescribes the letter at a heavy site and retains only enlarged letters
at heavy sites. A finite cover of these data bounds the number of event
names, independently of the number of progressions witnessing any one
event. No choice of heavy subset is charged in passing to the event count.
-/

set_option autoImplicit false
open Finset Real GeoLabel
open scoped Classical
noncomputable section

namespace ForcedWord
namespace Through

variable {L V : Type} {slow : ℕ → L} {v : ℕ → V} {u : V} {c : Config}
  {m k N : ℕ} {C p : ℝ} {a : Record V} {kind : Kind}

abbrev Start := ℕ × ℕ

def line (v : ℕ → V) (k : ℕ) (z : Start) (i : Fin k) : V := v (z.1+i.val*z.2)

def chosen (slow : ℕ → L) (m k : ℕ) (z : Start) : Finset ℕ :=
  heavy slow m z.1 z.2 k

def part (v : ℕ → V) (k : ℕ) (J : Start → Finset ℕ) (z : Start) :=
  (J z, fun i : Fin k => if i.val ∈ J z then some (line v k z i) else none)

structure WholeAt (c : Config) (N : ℕ) (v : ℕ → V) (m k : ℕ) (u : V) (z : Start) : Prop where
  step : AtScale m z.2
  fit : Inside N z.1 z.2 k
  ordinary : c.ordinary m z.1 z.2 k
  anchor : ∃ i ∈ range k, v (z.1+i*z.2) = u

structure HeavyAt (c : Config) (N : ℕ) (slow : ℕ → L) (v : ℕ → V) (m k : ℕ)
    (u : V) (z : Start) : Prop where
  step : AtScale m z.2
  fit : Inside N z.1 z.2 k
  internal : c.internal m z.1 z.2 k
  many : Many slow m z.1 z.2 k
  anchor : ∃ i ∈ chosen slow m k z, v (z.1+i*z.2) = u

def Whole (c : Config) (N : ℕ) (v : ℕ → V) (C : ℝ) : Prop :=
  ∀ m ≥ c.start, ∀ k ≤ c.h m, ∀ u : V,
    Bits (WholeAt c N v m k u) (line v k) ((C-1)*m)

def Heavy (c : Config) (N : ℕ) (slow : ℕ → L) (v : ℕ → V) (p : ℝ) : Prop :=
  ∀ m ≥ c.start, ∀ k, c.Middle m k → ∀ u : V,
    Bits (HeavyAt c N slow v m k u) (part v k (chosen slow m k)) (slope c p / 64 * m)

private theorem from_cover {α B D : Type} {P : α → Prop} {f : α → B} {g : α → D}
    {S : Finset D} {r : ℝ} (hr : 0 ≤ r) (h : Bits P f r)
    (hd : ∀ z, P z → ∀ y, P y → f z = f y → g z = g y)
    (hc : ∀ a ∈ S, ∃ z, P z ∧ g z = a) :
    (S.card:ℝ) ≤ exp r := by
  obtain ⟨n, ⟨A, hn, hA⟩, hb⟩ := h.determines hd
  have hs : S ⊆ A := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := hc a ha
    exact hA z hz
  refine (Nat.cast_le.mpr ((card_le_card hs).trans hn)).trans (hb.trans ?_)
  rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  exact exp_le_exp.mpr (mul_le_of_le_one_left hr (by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))

private theorem read_congr {z y : Start} {J : Finset ℕ}
    (h : ∀ i ∈ J, v (z.1+i*z.2) = v (y.1+i*y.2)) :
    Record.read v m z.1 z.2 k kind J = Record.read v m y.1 y.2 k kind J := by
  unfold Record.read
  have he : J.image (fun i => (i,v (z.1+i*z.2))) = J.image (fun i => (i,v (y.1+i*y.2))) :=
    image_congr (fun i hi => Prod.ext rfl (h i hi))
  rw [he]

private theorem part_read {z y : Start} (h : part v k (chosen slow m k) z =
    part v k (chosen slow m k) y) :
    Record.read v m z.1 z.2 k .middle (chosen slow m k z) =
    Record.read v m y.1 y.2 k .middle (chosen slow m k y) := by
  obtain ⟨hj,hv⟩ := Prod.mk.inj h
  rw [← hj]
  apply read_congr (z := z) (y := y)
  intro i hi
  have hi' : i < k := mem_range.mp (mem_filter.mp hi).1
  have he := congrFun hv ⟨i,hi'⟩
  have hy : i ∈ chosen slow m k y := hj ▸ hi
  rw [if_pos hi, if_pos hy] at he
  exact Option.some.inj he

theorem whole_source (h : Tested c N slow v a) (hu : u ∈ a.supp) (hn : a.kind ≠ .middle) :
    a.k ≤ c.h a.m ∧ ∃ z : Start, WholeAt c N v a.m a.k u z ∧
      Record.read v a.m z.1 z.2 a.k a.kind (range a.k) = a := by
  cases h with
  | @upper m x d k _ hd hf hk ho =>
    exact ⟨c.main_le_h hk,(x,d),⟨hd,hf,ho,Record.read_supp.mp hu⟩,rfl⟩
  | middle => exact (hn rfl).elim
  | @fixed m x d hm hd hf hi =>
    exact ⟨le_rfl,(x,d),⟨hd,hf,c.internal_ordinary hm hi,Record.read_supp.mp hu⟩,rfl⟩

theorem heavy_source (h : Tested c N slow v a) (hu : u ∈ a.supp) (hn : a.kind = .middle) :
    c.Middle a.m a.k ∧ ∃ z : Start, HeavyAt c N slow v a.m a.k u z ∧
      Record.read v a.m z.1 z.2 a.k .middle (chosen slow a.m a.k z) = a := by
  cases h with
  | upper => simp [Record.read] at hn
  | fixed => simp [Record.read] at hn
  | @middle m x d k _ hd hf hk hi hmany =>
    exact ⟨hk,(x,d),⟨hd,hf,hi,hmany,Record.read_supp.mp hu⟩,rfl⟩

theorem fixed_counts (hc : 1 ≤ C) (w : Whole c N v C) (h : Heavy c N slow v p) :
    FixedCounts c N slow v C p := by
  intro m hm k kind u A hA hu
  rcases A.eq_empty_or_nonempty with he|⟨a,ha⟩
  · rw [he, card_empty, Nat.cast_zero]
    exact (exp_pos _).le
  by_cases hk : kind = .middle
  · subst kind
    have ht (b) (hb : b ∈ A) : c.Middle m k ∧ ∃ z : Start, HeavyAt c N slow v m k u z ∧
        Record.read v m z.1 z.2 k .middle (chosen slow m k z) = b := by
      obtain ⟨hm',hk',hn',hu'⟩ := hu b hb
      rw [← hm', ← hk']
      exact heavy_source (hA hb) hu' hn'
    rw [fixedRate, if_pos rfl]
    have hr : 0 ≤ slope c p / 64 * m := by
      unfold slope cs
      have := c.lower_pos
      positivity
    exact from_cover hr (h m hm k (ht a ha).1 u)
      (fun _ _ _ _ he => part_read he) (fun b hb => (ht b hb).2)
  · have ht (b) (hb : b ∈ A) : k ≤ c.h m ∧ ∃ z : Start, WholeAt c N v m k u z ∧
        Record.read v m z.1 z.2 k kind (range k) = b := by
      obtain ⟨hm',hk',hn',hu'⟩ := hu b hb
      rw [← hm', ← hk', ← hn']
      exact whole_source (hA hb) hu' (fun he => hk (hn'.symm.trans he))
    rw [fixedRate, if_neg hk]
    refine from_cover (mul_nonneg (sub_nonneg.mpr hc) (Nat.cast_nonneg m)) (w m hm k (ht a ha).1 u)
      ?_ (fun b hb => (ht b hb).2)
    intro z _ y _ he
    exact read_congr (z := z) (y := y) (fun i hi => congrFun he ⟨i,mem_range.mp hi⟩)

#print axioms whole_source
#print axioms heavy_source
#print axioms fixed_counts

end Through
end ForcedWord
