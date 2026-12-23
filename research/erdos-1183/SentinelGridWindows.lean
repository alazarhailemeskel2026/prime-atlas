import SentinelGridSelection
import SentinelGridClasses
import SentinelGridBins

/-!
# Uniform control over windows of starts

The only data fixed before the frequency draw are the eligible slow
records and the tests on their label subsets. An upper class determines
a slow input and its bin. Comparing each matching start with the first
one bounds every prescribed tuple at once, regardless of the origin of
the window. The count uses all d starts as denominator.
-/

set_option autoImplicit false
noncomputable section
namespace SentinelGrid
open Finset
open scoped Classical

variable {V K : Type} {m ell h d k t u : ℕ}
  {F : Finset (Test V)} {R : Fin d → Prop} {upper : Fin d → Fin k → K}
  {slow : Fin d → Fin k → V} {q : V → ℕ} {X : Draw q} {origin : ℝ}

def argument (origin : ℝ) (x : Fin d) (i : Fin k) : ℝ :=
  origin + x.val + (i.val:ℝ)*d

theorem argument_gap {x y : Fin d} (hxy : x ≤ y) (i : Fin k) :
    argument origin y i - argument origin x i = ((y.val - x.val : ℕ):ℝ) := by
  rw [Nat.cast_sub (show x.val ≤ y.val from hxy)]
  unfold argument
  ring

/-- Agreement at a position determines its frequency input and recorded bin. -/
def Refines (X : Draw q) (ell h : ℕ) (origin : ℝ) (R : Fin d → Prop)
    (slow : Fin d → Fin k → V) (upper : Fin d → Fin k → K) : Prop :=
  ∀ x, R x → ∀ y, R y → ∀ i, upper x i = upper y i →
    slow x i = slow y i ∧
    bin (2^ell) (2^h) (2^q (slow x i)) (X (slow x i)).val (argument origin x i) =
    bin (2^ell) (2^h) (2^q (slow x i)) (X (slow x i)).val (argument origin y i)

def Covers (F : Finset (Test V)) (m ell h t : ℕ)
    (R : Fin d → Prop) (slow : Fin d → Fin k → V) : Prop :=
  ∀ x, R x → ∀ s : Finset (Fin k), s.card = t →
    (⟨m,ell,h,s.image (slow x)⟩ : Test V) ∈ F

theorem window_count {n : ℕ} (hM : 0 < m) (hd : 2^(m-1) ≤ d)
    (hl : ell+h ≤ m-m/16) (hk : 90*k+2 ≤ m/16)
    (hn : n ≤ 2^ell * 2^h + 2^(m-m/16)) :
    n * 2^(90*k) ≤ d := by
  rw [← pow_add] at hn
  have hp : 2^ell * 2^h ≤ 2^(m-m/16) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hl
  rw [← pow_add] at hp
  have h' : n ≤ 2^(m-m/16+1) := by rw [pow_succ]; omega
  refine (Nat.mul_le_mul_right _ h').trans (le_trans ?_ hd)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Difference counts only inspect the finitely many inputs in a test.
This formulation permits an infinite ambient label type. -/
def Test.observed (T : Test V) (X : Draw q) :=
  T.interval.filter (fun r => ∀ v ∈ T.sites, Near T.H T.P (2^q v) r (X v).val)

def Certified (F : Finset (Test V)) (X : Draw q) :=
  ∀ T ∈ F, (T.observed X).card ≤ T.cap

theorem Certified.fixed (hg : Certified F X) (hc : Covers F m ell h t R slow)
    (hr : Refines X ell h origin R slow upper) (hM : 0 < m)
    (hd : 2^(m-1) ≤ d) (hd' : d ≤ 2^m) (hl : ell+h ≤ m-m/16)
    (hk : 90*k+2 ≤ m/16) : Fixed R upper t := by
  intro A s hs hR hsame
  rcases A.eq_empty_or_nonempty with hz|hn
  · simp [hz]
  let x := A.min' hn
  have hx : x ∈ A := min'_mem _ _
  let T : Test V := ⟨m,ell,h,s.image (slow x)⟩
  have hT : T ∈ F := hc x (hR x hx) s hs
  let f := fun y : Fin d => y.val - x.val
  have hmin (y : Fin d) (hy : y ∈ A) : x.val ≤ y.val := min'_le A y hy
  have hinj : Set.InjOn f (A : Set (Fin d)) := by
    intro y hy z hz he
    have h₁ := hmin y hy
    have h₂ := hmin z hz
    apply Fin.ext
    unfold f at he
    omega
  have hsub : A.image f ⊆ range (T.H*T.P) ∪ T.observed X := by
    intro r hr'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hr'
    apply mem_union.mpr
    by_cases ham : f y < T.H*T.P
    · exact .inl (mem_range.mpr ham)
    right
    apply mem_filter.mpr
    refine ⟨(Test.mem_interval T).mpr
      ⟨(Nat.sub_le _ _).trans_lt (y.isLt.trans_le hd'),le_of_not_gt ham⟩,?_⟩
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact near_of_bin (Nat.two_pow_pos _) (Nat.two_pow_pos _) (X (slow x i)).isLt
      (argument_gap (origin := origin) (show x ≤ y from hmin y hy) i)
      (hr x (hR x hx) y (hR y hy) i (hsame x hx y hy i hi)).2
  apply window_count hM hd hl hk
  rw [← card_image_of_injOn hinj]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_range _).le (hg T hT)))

#print axioms argument_gap
#print axioms window_count
#print axioms Certified.fixed

end SentinelGrid
