import ForcedWordRest
import RealizedLabelsSlow
import MatrixProbReady
import MatrixLabelWindow
import ForcedWordTable

/-!
# Nonregular starts at the short lengths

A repeated upper slow letter forces agreement of every matrix letter
in the selected fourth-power band, provided that band lies above the
projection cutoff. This transfers the finite-window repetition estimate
to the count needed for the complementary average. The coefficient
matching between the table and the experiment is explicit.
-/

set_option autoImplicit false
open Finset MatrixLabel MatrixProb
open scoped Classical
noncomputable section

namespace ForcedWord
namespace Band

variable {σ γ ι : Type} [Fintype σ] {M : GeoLabel.Table σ γ} {S : GeoLabel.Schedule}
  {D : ι → Scale} {L : ι → ℕ} {N : ℕ} {ω : ι → Draw σ (Fin N)}
  {B : Finset ι} {x d k m j : ℕ} {u ρ c : ℝ} {i : ι}

def Covers (M : GeoLabel.Table σ γ) (D : ι → Scale) (L : ι → ℕ)
    (ω : ι → Draw σ (Fin N)) (u : ℝ) (B : Finset ι) : Prop :=
  ∀ i ∈ B, ∃ j ≥ M.first, u ≤ ((j^4:ℕ):ℝ) ∧ Reads M D L ω j i

def regular (S : GeoLabel.Schedule) (M : GeoLabel.Table σ γ) (u : ℝ)
    (x d k : ℕ) (a : Fin d) : Prop :=
  Function.Injective fun p : Fin k => RealizedLabels.high S M u (x+a.val+p.val*d)

def origins (x d : ℕ) (a : Fin d) : ℝ := ↑(x+a.val:ℕ)

/-- A single finite coordinate set covers every step tested on [0,n),
through the loose cutoff m². A word of length one needs no repetition
bound. -/
def horizon (n : ℕ) := (Nat.clog 2 n + 1)^2 + 1

theorem below_horizon {n : ℕ} (hd : AtScale m d) (hf : Inside n x d k) (hk : 2 ≤ k) :
    m^2 < horizon n := by
  have h₀ := hf 1 hk
  rw [one_mul] at h₀
  have h₁ : m-1 < Nat.clog 2 n :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mpr (hd.1.trans (by omega))
  unfold horizon
  exact Nat.lt_succ_of_le (Nat.pow_le_pow_left (by omega) _)

theorem below_window {n : ℕ} (hd : AtScale m d)
    (hf : x + PilotTransfer.windowSpan d k ≤ n) (hk : 2 ≤ k) : m < horizon n :=
  (le_self_pow₀ hd.pos (by decide : 2 ≠ 0)).trans_lt
    (below_horizon hd (window_inside hf hd.step_pos) hk)

theorem collision {a : Fin d} (ha : ¬regular S M u x d k a) :
    ∃ p q : ℕ, p < q ∧ q < k ∧
      RealizedLabels.high S M u (x+a.val+p*d) =
      RealizedLabels.high S M u (x+a.val+q*d) := by
  unfold regular Function.Injective at ha
  push_neg at ha
  obtain ⟨p,q,h,hne⟩ := ha
  rcases lt_or_gt_of_ne hne with hp|hq
  · exact ⟨p.val,q.val,hp,q.isLt,h⟩
  · exact ⟨q.val,p.val,hq,p.isLt,h.symm⟩

theorem Covers.subset (h : Covers M D L ω u B)
    (S : GeoLabel.Schedule) (x d k : ℕ) :
    (univ.filter fun a => ¬regular S M u x d k a) ⊆
      repeats D L B ω univ (origins x d) d k := by
  intro a ha
  obtain ⟨p,q,hp,hq,he⟩ := collision (mem_filter.mp ha).2
  refine mem_filter.mpr ⟨mem_univ _,p,q,hp,hq,?_⟩
  intro i hi
  obtain ⟨j,hj,hu,hr⟩ := h i hi
  have hv := ((RealizedLabels.high_eq S M u _ _).mp he).1 j hj hu
  rw [RealizedLabels.value_at M (x+a.val) d p j,
      RealizedLabels.value_at M (x+a.val) d q j] at hv
  unfold origins
  rwa [hr.word, hr.word]

theorem Covers.sparse (h : Covers M D L ω u B) (S : GeoLabel.Schedule)
    {a : ℝ} (ha : (k:ℝ) ≤ a)
    (hb : ((repeats D L B ω univ (origins x d) d k).card:ℝ) * (2:ℝ)^a ≤ d) :
    ((univ.filter fun i => ¬regular S M u x d k i).card:ℝ) * 2^k ≤ d := by
  rw [← Real.rpow_natCast]
  exact (mul_le_mul (Nat.cast_le.mpr (card_le_card (h.subset S x d k)))
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha) (by positivity)
    (Nat.cast_nonneg _)).trans hb

variable {T : ℕ} {D' : Fin T → Scale} {L' : Fin T → ℕ} {ω' : Fin T → Draw σ (Fin N)}

omit [Fintype σ] in
theorem covers (hT : 0 < T) (ha : 0 ≤ ρ) (hf : M.first ≤ fourthCap (ρ*m/4))
    (hu : u ≤ ρ*m/4)
    (hr : ∀ j ∈ roots ρ m, Reads M D' L' ω' j (MatrixLabel.index hT (j^4))) :
    Covers M D' L' ω' u (band hT ρ m) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := (band_mem hT).mp hi
  have he := ((roots_mem ha).mp hj).1
  have ht : M.first ≤ j := hf.trans (mem_Ioc.mp hj).1.le
  exact ⟨j,ht,by rw [Nat.cast_pow]; exact hu.trans he.le,hr j hj⟩

theorem short_sparse {cfg : Config} (h : Covers M D L ω u B) (S : GeoLabel.Schedule)
    (ha : 0 ≤ ρ) (hc : 0 ≤ c) (hl : cfg.lower ≤ ρ/1000000*c)
    (hb : ((repeats D L B ω univ (origins x d) d k).card:ℝ) * (2:ℝ)^(c*ρ*m/3200) ≤ d)
    (hk : (k:ℝ) < cfg.lower*m) :
    ((univ.filter fun i => ¬regular S M u x d k i).card:ℝ) * 2^k ≤ d := by
  refine h.sparse S ?_ hb
  have ht := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg m)
  have hp : 0 ≤ c*ρ*m := by positivity
  linarith only [hk,ht,hp]

theorem table_sparse {cfg : Config} {s : ℕ} (hT : 0 < T) (G : MatrixLabel.Schedule s c)
    (S : GeoLabel.Schedule) (w : Fin T → Draw σ (Fin N))
    (mark : ℕ → ℕ → (σ → ℤ) → (σ → ℤ) → γ)
    (hm : m < T) (ha : 0 ≤ ρ) (ha' : ρ ≤ 1) (hc : 0 ≤ c)
    (hf : G.first ≤ fourthCap (ρ*m/4)) (hu : u ≤ ρ*m/4)
    (hl : cfg.lower ≤ ρ/1000000*c)
    (hb : ((repeats (scheduled G) Fin.val (band hT ρ m) w univ
      (origins x d) d k).card:ℝ) * (2:ℝ)^(c*ρ*m/3200) ≤ ((univ : Finset (Fin d)).card:ℝ))
    (hk : (k:ℝ) < cfg.lower*m) :
    ((univ.filter fun i => ¬regular S (table hT G w mark) u x d k i).card:ℝ) * 2^k ≤ d := by
  have h : Covers (table hT G w mark) (scheduled G) Fin.val w u (band hT ρ m) :=
    covers hT ha hf hu (fun j hj => table_reads hT G w mark
      ((roots_bound ha ha' hj).trans_lt hm))
  refine short_sparse h S ha hc hl ?_ hk
  simpa only [card_univ,Fintype.card_fin] using hb

/-- The rank event and prescribed-vector atom hypotheses are those of
the matrix repetition estimate. All other requirements concern only
the deterministic constants or the requested step and length. -/
theorem ready_sparse {cfg : Config} {s : ℕ} {C : ℝ} (hT : 0 < T)
    (G : MatrixLabel.Schedule s c) (S : GeoLabel.Schedule)
    (w : Fin T → Draw σ (Fin N))
    (mark : ℕ → ℕ → (σ → ℤ) → (σ → ℤ) → γ)
    (hr : MatrixProb.Ready G ρ C m) (hs : Fintype.card σ = s)
    (hm : m < T) (hd : AtScale m d) (hu : u ≤ ρ*m/4)
    (hl : cfg.lower ≤ ρ/1000000*c)
    (hw : w ∉ exceptional (scheduled G) Fin.val (band hT ρ m) m)
    (hat : ∀ a < k, Atoms (scheduled G) Fin.val (band hT ρ m)
      w univ (origins x d) d a C)
    (hk : 3 ≤ k) (hk' : (k:ℝ) < cfg.lower*m) :
    ((univ.filter fun i => ¬regular S (table hT G w mark) u x d k i).card:ℝ) * 2^k ≤ d := by
  have hsmall : k ≤ m := by
    have hl' : cfg.lower ≤ 1 := by linarith [cfg.lower_le, cfg.α_le]
    have he : (k:ℝ) ≤ m := by
      exact hk'.le.trans (mul_le_of_le_one_left (Nat.cast_nonneg m) hl')
    exact_mod_cast he
  exact table_sparse hT G S w mark hm hr.positive.le hr.unit hr.nonneg hr.first hu hl
    (ready_repeats hr hs hT hm hd (by omega : 1 ≤ k)
      (hsmall.trans (le_self_pow₀ hd.pos (by decide : 2 ≠ 0)))
      univ (origins x d) hw hat) hk'

/-- Any schedule accepting every start with distinct upper coordinates
has at most the same complementary mass. -/
theorem sparse_of_imp {R : Fin d → Prop}
    (h : ∀ i : Fin d, regular S M u x d k i → R i)
    (hs : ((univ.filter fun i => ¬regular S M u x d k i).card:ℝ) * 2^k ≤ d) :
    ((univ.filter fun i => ¬R i).card:ℝ) * 2^k ≤ d := by
  have he : (univ.filter fun i => ¬R i) ⊆
      univ.filter fun i => ¬regular S M u x d k i := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, mt (h i) (mem_filter.mp hi).2⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card he))
    (by positivity : (0:ℝ) ≤ 2^k)).trans hs

/-- Apply the common-observation estimate on the image of an arbitrary
subset of the selected exponent band. The image preserves its price. -/
theorem atoms {s : ℕ} {C : ℝ} {H : Finset ℕ} (hT : 0 < T)
    (G : MatrixLabel.Schedule s c) (w : Fin T → Draw σ (Fin N))
    (hs : Fintype.card σ = s) (hd : AtScale m d)
    (hb : ∀ i ∈ band hT ρ m, i.val ∈ H)
    (hc : MatrixLabel.AtomControl G hT w m H C) (x a : ℕ) :
    Atoms (scheduled G) Fin.val (band hT ρ m) w univ (origins x d) d a C := by
  intro I hI t
  let X := fun z i => (sample Fin.val w (origins x d z) d i).x (scheduled G i) a
  let E := atom univ I X t
  let J := I.image Fin.val
  have hJ : J ⊆ H := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    exact hb i (hI hi)
  have ht := hc d x a hd J hJ E (by
    intro y hy z hz l hl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    have hi' : MatrixLabel.index hT i.val = i := Fin.ext (MatrixLabel.index_val hT i.isLt)
    unfold atExponent
    rw [hi']
    exact ((atom_mem.mp hy).2 i hi).trans ((atom_mem.mp hz).2 i hi).symm)
  unfold J at ht
  rw [prod_image (fun _ _ _ _ h => Fin.ext h)] at ht
  rw [card_univ, Fintype.card_fin, hs]
  exact ht

/-- Short-length count for an actual finite draw on the rank event.
The class condition is one sided. It suffices for the schedule to
accept every word with distinct projected slow letters. -/
theorem schedule_sparse {cfg : Config} {s : ℕ} {C : ℝ} {H : Finset ℕ}
    (hT : 0 < T) (G : MatrixLabel.Schedule s c) (S : GeoLabel.Schedule)
    (w : Fin T → Draw σ (Fin N))
    (mark : ℕ → ℕ → (σ → ℤ) → (σ → ℤ) → γ)
    (hr : MatrixProb.Ready G ρ C m) (hs : Fintype.card σ = s)
    (hm : m < T) (hd : AtScale m d) (hu : u ≤ ρ*m/4)
    (hl : cfg.lower ≤ ρ/1000000*c)
    (hw : w ∉ exceptional (scheduled G) Fin.val (band hT ρ m) m)
    (hb : ∀ i ∈ band hT ρ m, i.val ∈ H)
    (hc : MatrixLabel.AtomControl G hT w m H C)
    {R : Fin d → Prop} (he : ∀ i, regular S (table hT G w mark) u x d k i → R i)
    (hk : 3 ≤ k) (hk' : (k:ℝ) < cfg.lower*m) :
    ((univ.filter fun i => ¬R i).card:ℝ) * 2^k ≤ d :=
  sparse_of_imp he (ready_sparse hT G S w mark hr hs hm hd hu hl hw
    (fun a _ => atoms hT G w hs hd hb hc x a) hk hk')

#print axioms below_horizon
#print axioms below_window
#print axioms Covers.subset
#print axioms covers
#print axioms short_sparse
#print axioms table_sparse
#print axioms ready_sparse
#print axioms sparse_of_imp
#print axioms atoms
#print axioms schedule_sparse

end Band
end ForcedWord
