import MatrixProbExperiment
import MatrixProbUnion

/-!
# Repetitions in a finite window

The only distributional hypothesis on the starts is the atom bound
for x at one position on arbitrary subsets of the band. Good indices
are selected using the step and gap, never the start. Summing over
at most k² pairs gives the claimed bound for the entire window as
soon as the explicit product budget holds.
-/

set_option autoImplicit false
open Finset MatrixLabel
open scoped Classical
noncomputable section
namespace MatrixProb

variable {ι σ X : Type*} [Fintype σ] {m d k N a b : ℕ}
variable (S : ι → Scale) (L : ι → ℕ) (B : Finset ι)
    (ω : ι → Draw σ (Fin N)) (U : Finset X) (n : X → ℝ)

def matchesAt (d : ℕ) (x : X) (a b : ℕ) : Prop :=
  ∀ i ∈ B, (sample L ω (n x) d i).letter (S i) a = (sample L ω (n x) d i).letter (S i) b

def repeatsAt (d a b : ℕ) := U.filter fun x => matchesAt S L B ω n d x a b

def repeats (d k : ℕ) :=
  U.filter fun x => ∃ a b : ℕ, a < b ∧ b < k ∧ matchesAt S L B ω n d x a b

def Atoms (d a : ℕ) (C : ℝ) : Prop :=
  ∀ G ⊆ B, ∀ y : ι → σ → ℤ, ((atom U G (fun x i => (sample L ω (n x) d i).x (S i) a)
    y).card : ℝ) ≤ 2 * U.card * ∏ i ∈ G, C / ((S i).Q : ℝ)^(Fintype.card σ)

variable [Fintype ι] [∀ i, Fact (S i).Q.Prime] {C R D : ℝ}

theorem one_repeat (hω : ω ∉ exceptional S L B m) (hd : 2^(m-1) < d ∧ d ≤ 2^m)
    (hab : a < b) (hb : b ≤ m^2)
    (he : Even (Fintype.card σ)) (hc : 1 ≤ C) (hD : 0 ≤ D)
    (hF : ∀ i ∈ B, (S i).Q < ((S i).F+1)^100)
    (hprice : (D*2*charge C (Fintype.card σ)^B.card)^400 ≤
      (∏ i ∈ B, ((S i).Q:ℝ))^(Fintype.card σ))
    (hatom : Atoms S L B ω U n d a C) :
    ((repeatsAt S L B ω U n d a b).card : ℝ) * D ≤ U.card := by
  have hr : 1 ≤ b-a ∧ b-a ≤ m^2 := by omega
  have hr' : (b : ℤ)-a = ((b-a : ℕ):ℤ) := by omega
  obtain ⟨G,hsub,hw,hv,hrep⟩ := retained S L B hω hd hr
  apply discounted S U B G he hc hD (Nat.cast_nonneg _) hsub hF hw hprice
  exact atom_cut S U G (fun x i => (sample L ω (n x) d i).x (S i) a)
    (fun _ => 0) (listAt S L ω d (b-a)) (zero_le_one.trans hc) (hatom G hsub)
    (fun x hx => hrep (n x) a b hr' hx) hv

def pairs (k : ℕ) := ((range k) ×ˢ (range k)).filter (fun p => p.1 < p.2)

theorem pair_count (k : ℕ) : (pairs k).card ≤ k^2 := by
  unfold pairs
  exact (card_filter_le _ _).trans_eq (by rw [card_product,card_range,sq])

theorem pair_mem {p : ℕ × ℕ} : p ∈ pairs k ↔ p.1 < p.2 ∧ p.2 < k := by
  simp only [pairs,mem_filter,mem_product,mem_range]
  omega

/-- A bound with inverse rate R for the entire window. No independence
of different positions within a word is used. -/
theorem repeated_bound (hω : ω ∉ exceptional S L B m)
    (hd : 2^(m-1) < d ∧ d ≤ 2^m) (hk : 1 ≤ k) (hk' : k ≤ m^2)
    (he : Even (Fintype.card σ)) (hc : 1 ≤ C) (hR : 0 ≤ R)
    (hF : ∀ i ∈ B, (S i).Q < ((S i).F+1)^100)
    (hprice : ((k:ℝ)^2 * R * 2 * charge C (Fintype.card σ)^B.card)^400 ≤
      (∏ i ∈ B, ((S i).Q:ℝ))^(Fintype.card σ))
    (hatom : ∀ a < k, Atoms S L B ω U n d a C) :
    ((repeats S L B ω U n d k).card : ℝ) * R ≤ U.card := by
  let E (p : ℕ × ℕ) := repeatsAt S L B ω U n d p.1 p.2
  have hsub : repeats S L B ω U n d k ⊆ (pairs k).biUnion E := by
    intro x hx
    obtain ⟨hx',a,b,hab,hb,heq⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨(a,b),pair_mem.mpr ⟨hab,hb⟩,mem_filter.mpr ⟨hx',heq⟩⟩
  have hcnt : (repeats S L B ω U n d k).card ≤ ∑ p ∈ pairs k, (E p).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hp (p : ℕ × ℕ) (h : p ∈ pairs k) :
      ((E p).card : ℝ) * ((k:ℝ)^2 * R) ≤ U.card := by
    obtain ⟨hab,hb⟩ := pair_mem.mp h
    exact one_repeat S L B ω U n hω hd hab (hb.le.trans hk') he hc (by positivity)
      hF hprice (hatom _ (hab.trans hb))
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)^2 by positivity)
  rw [mul_assoc,mul_comm R]
  calc
    _ ≤ ((∑ p ∈ pairs k, (E p).card : ℕ) : ℝ) * ((k:ℝ)^2 * R) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcnt) (by positivity)
    _ = ∑ p ∈ pairs k, ((E p).card : ℝ) * ((k:ℝ)^2 * R) := by rw [Nat.cast_sum,sum_mul]
    _ ≤ ∑ _p ∈ pairs k, (U.card : ℝ) := sum_le_sum hp
    _ = (U.card : ℝ) * (pairs k).card := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast pair_count k) (Nat.cast_nonneg _)

#print axioms one_repeat
#print axioms repeated_bound
end MatrixProb
