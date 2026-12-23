import MatrixLabelTriple
import MatrixLabelTips
import MatrixLabelDyadic

/-!
# Aggregate matrix records on a bounded progression

A single canonical class is attached to each early index. The future
indices record letters only. All frequencies and the normalized starts
and steps can vary with the input. At the future indices the one-change
condition is proved directly for the common dyadic rounding. The explicit
three-position price is independent of the resolutions.
-/

set_option autoImplicit false

namespace MatrixLabel
open Finset
noncomputable section

variable {α σ ι τ γ : Type*} {k U : ℕ} {P : α → Prop}

/-- The future-index condition follows from injective indices above the
cutoff U and a progression of span strictly less than 2^U. -/
theorem actual_future (n d : ℝ) (hd : 0 ≤ d) (hs : ((k : ℝ)-1)*d < 2^U)
    (a : Fin k) (L : τ → ℕ) (hl : ∀ t, U < L t) (hi : Function.Injective L)
    (B : τ → Sample σ)
    (hg : ∀ t, (B t).grid = Grid.actual (n + a.val*d) d (L t)) :
    Future (offset a) B := by
  classical
  let y : ℝ := n + ((k : ℝ)-1)*d
  have hin (i : Fin k) : n ≤ n + i.val*d ∧ n + i.val*d ≤ y := by
    have hi' : (i.val : ℝ)+1 ≤ k := by exact_mod_cast i.isLt
    have hi'' := mul_le_mul_of_nonneg_right (show (i.val : ℝ) ≤ k-1 by linarith) hd
    exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) hd),add_le_add le_rfl hi''⟩
  have hny : n ≤ y := (hin a).1.trans (hin a).2
  have hspan : y - n < 2^U := by unfold y; linarith
  have ht (t : τ) (i : Fin k) :
      (B t).grid.ticks (offset a i) = Grid.nearest (L t) (n + i.val*d) := by
    rw [hg,Grid.ticks_shift]
  have hf (t : τ) (he : Grid.nearest (L t) n = Grid.nearest (L t) y) (i : Fin k) :
      (B t).grid.ticks (offset a i) = (B t).grid.ticks 0 := by
    rw [ht, ← offset_self a, ht]
    exact (Grid.nearest_eq_inside he (hin i)).trans (Grid.nearest_eq_inside he (hin a)).symm
  constructor
  · intro t i
    rw [ht, ← offset_self a, ht]
    have hlt := hspan.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hl t).le)
    have hstep := Grid.nearest_step hlt
    have hb (j : Fin k) := And.intro (Grid.nearest_mono (L t) (hin j).1)
      (Grid.nearest_mono (L t) (hin j).2)
    have ha := hb a
    have hi' := hb i
    rw [abs_le]
    omega
  · by_cases h : ∃ t, Grid.nearest (L t) n ≠ Grid.nearest (L t) y
    · obtain ⟨t,he⟩ := h
      refine ⟨some t, fun l hlt => hf l ?_⟩
      by_contra hn
      exact hlt (congrArg some (hi (Grid.crossing_unique hny hspan (hl t) (hl l) he hn)))
    · exact ⟨none,fun l _ => hf l (by by_contra hn; exact h ⟨l,hn⟩)⟩

/-- Per-index price through three prescribed letters on a word of length k. -/
def threePrice (s k : ℕ) : ℕ := localPrice s k k (k ^ s) (triplePrice s k k (k+2))

variable [Fintype σ]

theorem triple_at (S : Scale) (A : α → Sample σ) (mark : (σ → ℤ) → (σ → ℤ) → γ)
    (first i j t : Fin k) (hij : i < j) (hjt : j < t)
    (hv : ∀ a, P a → (A a).Valid)
    (c d e : Letter σ)
    (hc : ∀ a, P a → (A a).letter S (offset i i) = c)
    (hd : ∀ a, P a → (A a).letter S (offset i j) = d)
    (he : ∀ a, P a → (A a).letter S (offset i t) = e) :
    Cost P (fun a => (A a).record S (offset i) first mark) (threePrice (Fintype.card σ) k) := by
  let W (M : Sample σ) := ∃ a, P a ∧ A a = M
  let r := j.val - i.val
  have hgap : offset i j = offset i i + r := by unfold offset r; omega
  have h₁ : offset i i ≠ offset i t := fun h => (ne_of_lt (hij.trans hjt)) (offset_inj i h)
  have h₂ : offset i j ≠ offset i t := fun h => (ne_of_lt hjt) (offset_inj i h)
  have hv' : ∀ M, W M → M.Valid := by rintro _ ⟨a,h,rfl⟩; exact hv a h
  have hc' : ∀ M, W M → M.x S 0 = c.1 := by
    rintro _ ⟨a,h,rfl⟩
    simpa only [offset_self,Sample.letter] using congrArg Prod.fst (hc a h)
  have hg : ∀ M, W M → ∀ l, M.x S (offset i j) l - M.x S (offset i i) l = d.1 l - c.1 l := by
    rintro _ ⟨a,h,rfl⟩ l
    have h₃ : (A a).x S (offset i j) = d.1 := congrArg Prod.fst (hd a h)
    have h₄ : (A a).x S (offset i i) = c.1 := congrArg Prod.fst (hc a h)
    rw [h₃,h₄]
  have convertZ (p : Fin k) (z : Letter σ)
      (h : ∀ a, P a → (A a).letter S (offset i p) = z) :
      ∀ M, W M → M.z S (offset i p) = z.2.1 := by
    rintro _ ⟨a,ha,rfl⟩
    exact congrArg (fun x : Letter σ => x.2.1) (h a ha)
  have h := Sample.three_record S (offset i) first mark (offset_bound i) hv' c.1 hc'
    i j t (show 0 < r by unfold r; omega) (by unfold r; omega) hgap h₁ h₂
    (fun l => d.1 l - c.1 l) hg c.2.1 d.2.1 e.2.1
    (convertZ i c hc) (convertZ j d hd) (convertZ t e he)
  rw [Fintype.card_fin] at h
  exact h.precomp A fun a ha => ⟨a,ha,rfl⟩

variable (S : ι → Scale) (D : τ → Scale) (A : α → ι → Sample σ)
    (B : α → τ → Sample σ) (mark : ι → (σ → ℤ) → (σ → ℤ) → γ)

/-- The entire observed record, including matrix parities and early classes. -/
def fullRecord (first i : Fin k) (a : α) :=
  ((fun l => (A a l).record (S l) (offset i) first (mark l)),
   (fun l t => (B a l).letter (D l) (offset i t)))

variable [Fintype ι] [Fintype τ]

theorem fullRecord_explicit (first i j t : Fin k) (hij : i < j) (hjt : j < t)
    (hv : ∀ a, P a → ∀ l, (A a l).Valid) (hw : ∀ a, P a → ∀ l, (B a l).Valid)
    (hf : ∀ a, P a → Future (offset i) (B a))
    (hc : ∀ a, P a → ∀ b, P b → ∀ l, (A a l).letter (S l) (offset i i) =
      (A b l).letter (S l) (offset i i))
    (hd : ∀ a, P a → ∀ b, P b → ∀ l, (A a l).letter (S l) (offset i j) =
      (A b l).letter (S l) (offset i j))
    (he : ∀ a, P a → ∀ b, P b → ∀ l, (A a l).letter (S l) (offset i t) =
      (A b l).letter (S l) (offset i t))
    (hb : ∀ a, P a → ∀ b, P b → ∀ l, (B a l).letter (D l) 0 = (B b l).letter (D l) 0) :
    Cost P (fullRecord S D A B mark first i)
      ((threePrice (Fintype.card σ) k)^Fintype.card ι *
        ((Fintype.card τ + 1) * (futurePrice (Fintype.card σ) k + 1))) := by
  by_cases h : ∃ a, P a
  · obtain ⟨b,hb'⟩ := h
    have h₁ : Cost P (fun a l => (A a l).record (S l) (offset i) first (mark l))
        ((threePrice (Fintype.card σ) k)^Fintype.card ι) := by
      apply Cost.power
      intro l
      exact triple_at (S l) (fun a => A a l) (mark l) first i j t hij hjt
        (fun a ha => hv a ha l) _ _ _ (fun a ha => hc a ha b hb' l)
        (fun a ha => hd a ha b hb' l) (fun a ha => he a ha b hb' l)
    have h₂ := future_cover D (offset i) B hw hf (fun l => (B b l).letter (D l) 0)
      (fun a ha l => hb a ha b hb' l)
    rw [Fintype.card_fin] at h₂
    exact h₁.pair h₂
  · exact Cost.empty h

#print axioms actual_future
#print axioms fullRecord_explicit

end
end MatrixLabel
