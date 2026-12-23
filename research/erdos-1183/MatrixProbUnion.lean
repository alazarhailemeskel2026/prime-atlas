import MatrixProbMass

/-!
# Summing the atom bound over lists of allowed vectors

The start set is arbitrary and the estimates use cardinalities.
A prescribed vector on a set of indices has an atom estimate with
a product of Q⁻ˢ factors. Summing this over the allowed lists loses
exactly the product of their sizes. Even side length lets us absorb
the rounding of F by raising to the power 400.
-/

set_option autoImplicit false
open Finset MatrixLabel
open scoped Classical
noncomputable section
namespace MatrixProb
variable {ι X Y : Type*}

def atom (U : Finset X) (G : Finset ι) (f : X → ι → Y) (y : ι → Y) : Finset X :=
  U.filter fun u => ∀ i ∈ G, f u i = y i

theorem atom_mem {U : Finset X} {G : Finset ι} {f : X → ι → Y} {y : ι → Y} {u : X} :
    u ∈ atom U G f y ↔ u ∈ U ∧ ∀ i ∈ G, f u i = y i := mem_filter

variable [Fintype ι]

theorem atom_union (U : Finset X) (G : Finset ι) (f : X → ι → Y) (b : Y)
    (v : ι → Finset Y) {P : X → Prop} [DecidablePred P] {t : ℝ}
    (ha : ∀ y : ι → Y, ((atom U G f y).card : ℝ) ≤ t)
    (hp : ∀ u, P u → ∀ i ∈ G, f u i ∈ v i) :
    ((U.filter P).card : ℝ) ≤ t * ∏ i ∈ G, ((v i).card : ℝ) := by
  let a (i : ι) := if i ∈ G then v i else {b}
  let W := Fintype.piFinset a
  have hw : (W.card : ℝ) = ∏ i ∈ G, ((v i).card : ℝ) := by
    rw [show W = Fintype.piFinset a by rfl,Fintype.card_piFinset,Nat.cast_prod]
    refine Eq.trans ?_ (Fintype.prod_ite_mem G fun i => ((v i).card : ℝ))
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ G <;> simp [a,hi]
  have hsub : U.filter P ⊆ W.biUnion (atom U G f) := by
    intro x hx
    obtain ⟨hu,hx'⟩ := mem_filter.mp hx
    let y (i : ι) := if i ∈ G then f x i else b
    refine mem_biUnion.mpr ⟨y,?_,atom_mem.mpr ⟨hu,fun i hi => (if_pos hi).symm⟩⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i ∈ G
    · simpa only [a,y,if_pos hi] using hp x hx' i hi
    simp [a,y,hi]
  calc
    _ ≤ ((∑ y ∈ W, (atom U G f y).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ y ∈ W, ((atom U G f y).card : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ _y ∈ W, t := sum_le_sum fun y _ => ha y
    _ = _ := by rw [sum_const,nsmul_eq_mul,hw,mul_comm]

theorem atom_cut (S : ι → Scale) (U : Finset X) (G : Finset ι) (f : X → ι → Y) (b : Y)
    (v : ι → Finset Y) {P : X → Prop} [DecidablePred P] {C : ℝ} {s : ℕ}
    (hc : 0 ≤ C)
    (ha : ∀ y : ι → Y, ((atom U G f y).card : ℝ) ≤
      2 * U.card * ∏ i ∈ G, C / ((S i).Q:ℝ)^s)
    (hp : ∀ u, P u → ∀ i ∈ G, f u i ∈ v i)
    (hv : ∀ i ∈ G, (v i).card * (S i).F^(s/2) ≤ factor s * (S i).Q^s) :
    ((U.filter P).card : ℝ) * (∏ i ∈ G, ((S i).F:ℝ))^(s/2) ≤
      2 * U.card * (C * factor s)^G.card := by
  have h1 (i : ι) (hi : i ∈ G) :
      (C / ((S i).Q:ℝ)^s) * (((v i).card:ℝ) * ((S i).F:ℝ)^(s/2)) ≤ C * factor s := by
    have hv' : ((v i).card:ℝ) * ((S i).F:ℝ)^(s/2) ≤ factor s * ((S i).Q:ℝ)^s := by
      exact_mod_cast hv i hi
    have hq : (0:ℝ) < (S i).Q := by exact_mod_cast (S i).qpos
    refine (mul_le_mul_of_nonneg_left hv' (by positivity :
      0 ≤ C / ((S i).Q:ℝ)^s)).trans_eq ?_
    rw [mul_comm (factor s : ℝ),← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have h2 := atom_union U G f b v ha hp
  apply (mul_le_mul_of_nonneg_right h2 (pow_nonneg
    (prod_nonneg (fun i _ => Nat.cast_nonneg (α := ℝ) (S i).F)) (s/2))).trans
  rw [mul_assoc,mul_assoc,← prod_pow,← prod_mul_distrib,← prod_mul_distrib,
    ← prod_const]
  exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => by positivity) h1)
    (by positivity)

omit [Fintype ι]

/-- The 100th-root floor, squared weight loss and s/2 independent rows
all enter this 400th-power estimate. -/
theorem weight_cut (S : ι → Scale) (B G : Finset ι) {s : ℕ} (he : Even s)
    (hF : ∀ i ∈ G, (S i).Q < ((S i).F+1)^100)
    (hw : (∏ i ∈ B, ((S i).Q : ℝ)) ≤ (∏ i ∈ G, ((S i).Q : ℝ))^2) :
    (∏ i ∈ B, ((S i).Q : ℝ))^s ≤
      ((2^(s/2) : ℝ)^G.card * (∏ i ∈ G, ((S i).F : ℝ))^(s/2))^400 := by
  have hq : (∏ i ∈ G, ((S i).Q:ℝ)) ≤ ((2:ℝ)^G.card * ∏ i ∈ G, ((S i).F:ℝ))^100 := by
    rw [← prod_const,← prod_mul_distrib,← prod_pow]
    apply prod_le_prod fun i _ => Nat.cast_nonneg _
    intro i hi
    have h := (hF i hi).le.trans
      (Nat.pow_le_pow_left (show (S i).F+1 ≤ 2*(S i).F by have := (S i).fpos; omega) 100)
    exact_mod_cast h
  have hn : 0 ≤ ∏ i ∈ B, ((S i).Q:ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hn' : 0 ≤ ∏ i ∈ G, ((S i).Q:ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
  apply (pow_le_pow_left₀ hn (hw.trans (pow_le_pow_left₀ hn' hq 2)) s).trans_eq
  have hs : 100*2*s = (s/2)*400 := by obtain ⟨t,rfl⟩ := he; omega
  have hp : ((2:ℝ)^G.card * ∏ i ∈ G, ((S i).F:ℝ))^(s/2) =
      ((2^(s/2):ℝ)^G.card * (∏ i ∈ G, ((S i).F : ℝ))^(s/2)) := by
    rw [mul_pow,← pow_mul,mul_comm G.card,pow_mul]
  rw [← pow_mul,← pow_mul,← mul_assoc,hs,pow_mul,hp]


/-- Charge for one retained index after replacing F by a power of Q. -/
def charge (C : ℝ) (s : ℕ) := C * factor s * 2^(s/2)

theorem charge_one {C : ℝ} (hc : 1 ≤ C) (s : ℕ) : 1 ≤ charge C s := by
  have h1 : (1:ℝ) ≤ (factor s:ℝ) := by
    have hp : 0 < factor s := by unfold factor; positivity
    exact_mod_cast hp
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc h1)
    (one_le_pow₀ (by norm_num))

theorem discounted (S : ι → Scale) (U : Finset X) (B G : Finset ι)
    {s : ℕ} {C D H : ℝ} (he : Even s)
    (hc : 1 ≤ C) (hd : 0 ≤ D) (hh : 0 ≤ H) (hsub : G ⊆ B)
    (hF : ∀ i ∈ B, (S i).Q < ((S i).F+1)^100)
    (hw : (∏ i ∈ B, ((S i).Q : ℝ)) ≤ (∏ i ∈ G, ((S i).Q : ℝ))^2)
    (hprice : (D*2*(charge C s)^B.card)^400 ≤ (∏ i ∈ B, ((S i).Q:ℝ))^s)
    (hcut : H * (∏ i ∈ G, ((S i).F:ℝ))^(s/2) ≤ 2 * U.card * (C * factor s)^G.card) :
    H * D ≤ U.card := by
  have h1 := charge_one hc s
  have hf := weight_cut S B G he (fun i hi => hF i (hsub hi)) hw
  have hp : D*2*(charge C s)^G.card ≤
      ((2^(s/2):ℝ)^G.card * (∏ i ∈ G, ((S i).F : ℝ))^(s/2)) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (card_le_card hsub))
      (show 0 ≤ D*2 by positivity)).trans ?_
    have hn : 0 ≤ (∏ i ∈ G, ((S i).F : ℝ)) := prod_nonneg fun _ _ => Nat.cast_nonneg _
    exact le_of_pow_le_pow_left₀ (by decide : (400:ℕ) ≠ 0) (by positivity) (hprice.trans hf)
  apply le_of_mul_le_mul_right _ (show 0 < 2*charge C s^G.card from
    mul_pos (by norm_num) (pow_pos (zero_lt_one.trans_le h1) _))
  calc
    H * D * (2*charge C s^G.card) = H * (D*2*charge C s^G.card) := by ring
    _ ≤ H * ((2^(s/2):ℝ)^G.card * (∏ i ∈ G, ((S i).F : ℝ))^(s/2)) :=
      mul_le_mul_of_nonneg_left hp hh
    _ = H * (∏ i ∈ G, ((S i).F:ℝ))^(s/2) * (2^(s/2):ℝ)^G.card := by ring
    _ ≤ 2 * U.card * (C * factor s)^G.card * (2^(s/2):ℝ)^G.card :=
      mul_le_mul_of_nonneg_right hcut (by positivity)
    _ = _ := by rw [charge,mul_pow (C * factor s)]; ring

#print axioms atom_cut
#print axioms weight_cut
#print axioms discounted
end MatrixProb
