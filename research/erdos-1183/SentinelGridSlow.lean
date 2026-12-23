import SentinelGridMain
import LocalDeletionSection

/-!
# The slow-record interface of the grid construction

Use the same finite word family and the through-one-letter estimates
as the initial marker construction. A finite cover of each projected
letter fiber, with cost at most m/4000 bits, supplies the other count.
This cover concerns realized letters only. Every record letter is
represented by an actual input to the cover.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelGrid
open Finset Real Filter
open LocalDeletion.Marker LocalDeletion.Marker.Data
open scoped Classical

variable {W D V H α : Type} {L : ℝ} {C M m : ℕ} {p : Constants}

def fromWords (A : W → Word D H) (key : ℕ → D → V) : Table W D V where
  scale w := (A w).line.scale
  letters w := (A w).line.sites
  key := key

theorem Regime.whole_le (g : Regime (p.b*p.c) L m) (hc : p.c ≤ 1/100000000) :
    p.whole m ≤ (2:ℝ)^((m:ℝ)/4000) := by
  have he := rpow_le_rpow_of_exponent_le g.cast_one
    (by norm_num : (975/1000:ℝ) ≤ 995/1000)
  have h := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m)
  unfold Constants.whole bits remTerm
  apply rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  linarith only [he,h,g.negligible,Nat.cast_nonneg (α := ℝ) m]

variable [Fintype W] [DecidableEq D] {A : W → Word D H} {B : ℕ → H → ℝ}
  {key : ℕ → D → V} {letter : α → D}

theorem completion_count (hreal : ∀ w, ∀ u ∈ (A w).line.sites, ∃ x, letter x = u)
    {v : V} (hb : GeoLabel.Bits (fun x => key m (letter x) = v) letter ((m:ℝ)/4000)) :
    (((fromWords A key).completions v m).card:ℝ) ≤ (2:ℝ)^((m:ℝ)/4000) := by
  obtain ⟨n,⟨E,hE,hcover⟩,hn⟩ := hb
  have hsub : (fromWords A key).completions v m ⊆ E := by
    intro u hu
    obtain ⟨hm,he⟩ := mem_filter.mp hu
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp hm
    obtain ⟨x,rfl⟩ := hreal w u hw
    exact hcover x he
  exact (Nat.cast_le.mpr ((card_le_card hsub).trans hE)).trans hn

theorem slow_counts (hc : p.c ≤ 1/100000000) (hg : ∀ m ≥ M, Regime (p.b*p.c) L m)
    (ha : Words A B p M)
    (hreal : ∀ w, ∀ u ∈ (A w).line.sites, ∃ x, letter x = u)
    (hb : ∀ m ≥ M, ∀ v, GeoLabel.Bits (fun x => key m (letter x) = v) letter ((m:ℝ)/4000)) :
    (fromWords A key).Counts M := by
  constructor
  · intro m hm u
    exact (ha.one u m).trans ((hg m hm).whole_le hc)
  · exact fun m hm v => completion_count hreal (hb m hm v)

theorem choose_words (hc : p.c ≤ 1/100000000) (hL : 8 ≤ L) (hC : 4*L ≤ C)
    (hg : ∀ m ≥ M, Regime (p.b*p.c) L m) (ha : Words A B p M)
    (hreal : ∀ w, ∀ u ∈ (A w).line.sites, ∃ x, letter x = u)
    (hb : ∀ m ≥ M, ∀ v, GeoLabel.Bits (fun x => key m (letter x) = v) letter ((m:ℝ)/4000)) :
    ∃ X : Sample C V, Uniform (fromWords A key) (p.b*p.c) L M X :=
  choose_grid _ hL hC hg ha.large ha.cap (slow_counts hc hg ha hreal hb)

#print axioms Regime.whole_le
#print axioms completion_count
#print axioms slow_counts
#print axioms choose_words

end SentinelGrid
