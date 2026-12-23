import GeoLabelRates
import GeoLabelRepeatPrice
import GeoLabelHeavyData
import GeoLabelPrices

/-!
# Counting the sparse geometric and dyadic index sets

A uniform upper bound of constant times m^0.001 suffices for both
sequences through the ordinary cutoff. Multiplying a uniform
per-index budget by this bound leaves a small power saving in the
norm and heavy-site estimates. The unbounded tail is fixed on each
input family being counted.
-/

set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace GeoLabel

open Real Finset

noncomputable section

private def ratioSmall : ℝ := (6/5:ℝ)^(0.0005:ℝ)

private theorem ratioSmall_gt : 1 < ratioSmall :=
  one_lt_rpow (by norm_num) (by norm_num)

private def sparseFactor := 2 / (ratioSmall - 1)

private theorem sparseFactor_pos : 0 < sparseFactor :=
  div_pos (by norm_num) (sub_pos.mpr ratioSmall_gt)

def sparseRate := sparseFactor + 2

theorem sparseRate_pos : 0 < sparseRate :=
  add_pos sparseFactor_pos (by norm_num)

def sparseCut (m : ℕ) := ⌈sparseFactor * (m:ℝ)^(0.001:ℝ)⌉₊ + 1

theorem sparseCut_le {m : ℕ} (hm : 1 ≤ m) :
    (sparseCut m:ℝ) ≤ sparseRate * (m:ℝ)^(0.001:ℝ) := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h := one_le_rpow hm' (by norm_num : (0:ℝ) ≤ 0.001)
  have he := Nat.ceil_lt_add_one (mul_nonneg sparseFactor_pos.le (zero_le_one.trans h))
  unfold sparseCut sparseRate
  push_cast
  linarith only [he,h]

theorem sparse_mem {m j : ℕ} (hm : 1 ≤ m) (hj : index j ≤ m^2) :
    j < sparseCut m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h : (6/5:ℝ)^j ≤ 2 * (m:ℝ)^2 := by
    have h₁ : (6/5:ℝ)^j < (index j:ℝ)+1 := Nat.lt_floor_add_one _
    have h₂ : (index j:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hj
    linarith only [h₁, h₂, one_le_pow₀ hm' (n:=2)]
  have he : ratioSmall^j = ((6/5:ℝ)^j)^(0.0005:ℝ) := by
    unfold ratioSmall
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6/5),
      ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 6/5), mul_comm]
  have hq : ratioSmall^j ≤ 2 * (m:ℝ)^(0.001:ℝ) := by
    rw [he]
    apply (rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 0.0005)).trans
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),
      ← rpow_natCast_mul (by positivity : (0:ℝ) ≤ m),
      show ((2:ℕ):ℝ) * 0.0005 = 0.001 by norm_num]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (0.0005:ℝ) ≤ 1)).trans_eq (rpow_one _)
  have hb := one_add_mul_sub_le_pow (a:=ratioSmall) (by linarith only [ratioSmall_gt]) j
  have hj' : (j:ℝ) ≤ sparseFactor * (m:ℝ)^(0.001:ℝ) := by
    rw [sparseFactor,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr ratioSmall_gt)]
    linarith only [hb,hq]
  exact Nat.lt_succ_of_le (Nat.cast_le.mp (hj'.trans (Nat.le_ceil _)))

theorem dyadic_dominates (j : ℕ) : index j ≤ 2^j := by
  apply Nat.floor_le_of_le
  push_cast
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem sparse_sum {α : Type*} {P : α → Prop} {m : ℕ} {B : ℕ → Type*}
    {b : ℝ} (hm : 1 ≤ m) (hb : 0 ≤ b)
    (L : ℕ → ℕ) (hL : ∀ j, index j ≤ L j) (j₀ : ℕ) (f : α → ∀ j, B j)
    (hvis : ∀ j ≥ j₀, (L j:ℝ) ≤ (m:ℝ)^(1.001:ℝ) → Bits P (fun a => f a j) b)
    (hfix : ∀ j ≥ j₀, (m:ℝ)^(1.001:ℝ) < L j →
      ∀ a, P a → ∀ c, P c → f a j = f c j) :
    Bits P (fun a j (_ : j₀ ≤ j) => f a j) (sparseRate * (m:ℝ)^(0.001:ℝ) * b) := by
  let S := (range (sparseCut m)).filter fun j =>
    j₀ ≤ j ∧ (L j:ℝ) ≤ (m:ℝ)^(1.001:ℝ)
  let v (a : α) (j : ↥S) := f a j.val
  have hv (j : ↥S) : Bits P (fun a => v a j) b := by
    obtain ⟨_,hj,h⟩ := mem_filter.mp j.property
    exact hvis j.val hj h
  have hc := Bits.product (v:=v) (u:=fun _ => b) hv
  have hsize : S.card ≤ sparseCut m := (card_filter_le _ _).trans (card_range _).le
  have hsum : (∑ _j : ↥S, b) ≤ sparseRate * (m:ℝ)^(0.001:ℝ) * b := by
    rw [sum_const, card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hsize).trans (sparseCut_le hm)) hb
  apply (hc.bound hsum).determines
  intro a ha c hc he
  funext j hj
  by_cases hu : (L j:ℝ) ≤ (m:ℝ)^(1.001:ℝ)
  · have h := sparse_mem hm ((hL j).trans (visible_sq hm hu))
    exact congrFun he ⟨j,mem_filter.mpr ⟨mem_range.mpr h,hj,hu⟩⟩
  · exact hfix j hj (lt_of_not_ge hu) a ha c hc

#print axioms sparse_mem
#print axioms sparse_sum

end
end GeoLabel

/-!
# All norm words through a high-index prescription

A repeat at distance ≤ D m^0.96 is enough for an explicit
O(m^0.998) bound. The proof only needs equality of the geometric
readings at that pair and a fixed norm tail above m^1.001. Both the
pair and all the visible data may vary across the counted family.
-/

namespace GeoLabel

open MatrixLabel Real Filter

noncomputable section

variable {α : Type*} {P : α → Prop} {T D : ℝ} {m k j₀ ℓ : ℕ}

def ShortRepeat (D : ℝ) (m k j₀ x d : ℕ) : Prop :=
  ∃ i j : ℕ, i < j ∧ j < k ∧ ((j-i:ℕ):ℝ) ≤ D * (m:ℝ)^(0.96:ℝ) ∧
    ∀ r ≥ j₀, reading (index r) x d i = reading (index r) x d j

def normWords (j₀ k x d : ℕ) (j : ℕ) (_ : j₀ ≤ j) := sphereWord (index j) x d k

def normRate := sparseRate * 48930

theorem normRate_pos : 0 < normRate := mul_pos sparseRate_pos (by norm_num)

private theorem high_price (hm : 1 ≤ m) (hl : 1 ≤ ℓ)
    (hu : (ℓ:ℝ) ≤ (m:ℝ)^(1.001:ℝ)) :
    233 * (logb 2 m + (sphereBits ℓ:ℝ)) ≤ 48930 * (m:ℝ)^(0.997:ℝ) := by
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₁ := rpow_le_rpow (Nat.cast_nonneg _) hu (by norm_num : (0:ℝ) ≤ 0.995)
  rw [← rpow_mul (Nat.cast_nonneg _)] at h₁
  have h₂ := h₁.trans (rpow_le_rpow_of_exponent_le hp
    (by norm_num : (1.001:ℝ)*0.995 ≤ 0.997))
  have h₃ := rpow_le_rpow_of_exponent_le hp (by norm_num : (0.01:ℝ) ≤ 0.997)
  linarith only [sphere_bits_le hl,h₂,h₃,log_power (zero_lt_one.trans_le hp)]

theorem norm_words (hm : 32 ≤ m) (hk : k ≤ m^2) (hT : (k:ℝ) ≤ T*m)
    (hs : StableRange T D m) (hl : ∀ j ≥ j₀, Large (index j))
    (x d : α → ℕ) (hr : ∀ a, P a → ShortRepeat D m k j₀ (x a) (d a))
    (ht : ∀ j ≥ j₀, (m:ℝ)^(1.001:ℝ) < index j →
      ∀ a, P a → ∀ b, P b →
      sphereWord (index j) (x a) (d a) k = sphereWord (index j) (x b) (d b) k) :
    Bits P (fun a => normWords j₀ k (x a) (d a)) (normRate*(m:ℝ)^(0.998:ℝ)) := by
  have hp : 1 ≤ m := by omega
  have hp' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hp)
  have hv (j) (hj : j₀ ≤ j) (hu : (index j:ℝ) ≤ (m:ℝ)^(1.001:ℝ)) :
      Bits P (fun a => sphereWord (index j) (x a) (d a) k)
        (48930*(m:ℝ)^(0.997:ℝ)) := by
    have h₁ : 1 ≤ index j := le_trans (by decide : 1 ≤ 6) (hl j hj).lower
    rcases lt_or_ge (index j:ℝ) ((m:ℝ)^(0.997:ℝ)) with ht | ht
    · apply (cost_sphere_lo h₁ x d k).bound
      linarith only [ht, Nat.cast_nonneg (α:=ℝ) (index j)]
    obtain ⟨h₂,h₃⟩ := hs (index j) ht
    refine (cost_sphere_hi (P:=P) (h₂ k hT) hm hk x d ?_).bound (high_price hp h₁ hu)
    intro a ha
    obtain ⟨i,z,hiz,hz,hg,he⟩ := hr a ha
    exact ⟨i,z,hiz,hz,h₃ _ hg,he j hj⟩
  apply (sparse_sum (B:=fun _ => Fin k → ℤ) hp
    (by positivity : 0 ≤ 48930*(m:ℝ)^(0.997:ℝ))
    index (fun _ => le_rfl) j₀
    (fun a j => sphereWord (index j) (x a) (d a) k) hv ht).bound
  rw [normRate,mul_mul_mul_comm, ← rpow_add hp', show (0.001:ℝ)+0.997 = 0.998 by norm_num]

theorem eventually_small {C ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, C*(m:ℝ)^(0.998:ℝ) ≤ ε*m := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)^(0.002:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.002)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop (C/ε))]
    with m hm hh
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  apply (mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hh) (by positivity)).trans
  rw [mul_comm _ ε, mul_assoc, ← rpow_add hp, show (0.002:ℝ)+0.998 = 1 by norm_num,
    rpow_one]

theorem eventually_norm_words (T D : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (k j₀ : ℕ), (k:ℝ) ≤ T*m → (∀ j ≥ j₀, Large (index j)) →
    ∀ (x d : α → ℕ) (P : α → Prop),
    (∀ a, P a → ShortRepeat D m k j₀ (x a) (d a)) →
    (∀ j ≥ j₀, (m:ℝ)^(1.001:ℝ) < index j →
      ∀ a, P a → ∀ b, P b →
      sphereWord (index j) (x a) (d a) k = sphereWord (index j) (x b) (d b) k) →
    Bits P (fun a => normWords j₀ k (x a) (d a)) (ε*m) := by
  filter_upwards [eventually_ge_atTop 32, eventually_stable_range T D,
    eventually_small (C:=normRate) he,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)]
    with m hm hs hp hT k j₀ hk hl x d P hr ht
  have hk' : k ≤ m^2 := by
    have hh := hk.trans (mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _))
    rw [← sq] at hh
    exact_mod_cast hh
  exact (norm_words hm hk' hk hs hl x d hr ht).bound hp

#print axioms norm_words
#print axioms eventually_norm_words

end
end GeoLabel

/-!
# Auxiliary words on a fixed set of sites

For each represented slow value, first count the entire auxiliary
word for its fixed frequency. Two initial uniform cells and the
polynomial pair estimate suffice even if the selected positions are
not consecutive. Summing over at most T m^0.96 represented values
and all visible dyadic indices gives O_T(m^0.982) bits.
-/

namespace GeoLabel

open MatrixLabel Real Finset

noncomputable section

variable {α β : Type*} {P : α → Prop} {k m j : ℕ} {T : ℝ}

theorem unrestricted_cells (G : α → Grid) {u : ℝ} {R : ℕ}
    (hu : |u| ≤ 1) (hR : 0 < R) (hm : 16 ≤ m) (hk : k+2 ≤ m^2) :
    Bits P (fun a (z : Fin k) => (G a).cell R u (atPos z))
      (2*logb 2 R + 309 * logb 2 m) := by
  let i : Fin (k+2) := ⟨0,by omega⟩
  let l : Fin (k+2) := ⟨1,by omega⟩
  have h (t : Fin (k+2)) : Bits P (fun a => (G a).cell R u (atPos t)) (logb 2 R) :=
    Bits.of_count hR (Cost.bounded fun a _ => (G a).cell_range R u (atPos t) hR)
  rw [two_mul]
  apply ((h i).pair (h l)).branch
  rintro ⟨b,c⟩
  let Q (a : α) := P a ∧ ((G a).cell R u (atPos i), (G a).cell R u (atPos l)) = (b,c)
  have hh := uniform_pair (P:=Q) G hR hu i l (ne_of_lt (show i < l by
    exact (by decide : (0:ℕ) < 1)))
    (fun _ ha _ hb => (Prod.mk.inj (ha.2.trans hb.2.symm)).1)
    (fun _ ha _ hb => (Prod.mk.inj (ha.2.trans hb.2.symm)).2)
  have hc := Bits.of_power (by omega : 1 ≤ m) (hh.bound (uniform_bound hm hk))
  rw [Nat.cast_ofNat] at hc
  apply hc.determines
  intro a _ a' _ he
  funext z
  exact congrFun he ⟨z.val,by omega⟩

namespace Aux

variable (F : Aux β)

def freq (j : ℕ) (b : β) := (auxRes j:ℝ) * (F.theta j b * grid (2^j))

theorem freq_le (j : ℕ) (b : β) : |F.freq j b| ≤ 1 := by
  have hp := mul_nonneg (F.nonneg j b) (grid_pos (2^j)).le
  rw [freq,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hp),mul_comm]
  exact F.le j b

def candidate (j : ℕ) (b : β) (x d k : ℕ) (i : Fin k) :=
  (samples (2^j) x d).cell (auxRes j) (F.freq j b) (atPos i)

theorem candidate_eq (slow : ℕ → β) (hj : F.first ≤ j) (x d : ℕ) (i : Fin k) :
    F.candidate j (slow (x+i.val*d)) x d k i = (F.label slow j (x+i.val*d):ℤ) := by
  rw [label,if_pos hj,Int.natCast_floor_eq_floor
    (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)),bin_fract _ (auxRes_pos _)]
  rw [candidate,Grid.cell,atPos,ticks_eq,freq,mul_assoc]
  push_cast
  rfl

theorem candidate_bits (x d : α → ℕ) (hm : 16 ≤ m) (hk : k+2 ≤ m^2)
    (hu : ((2^j:ℕ):ℝ) ≤ (m:ℝ)^(1.001:ℝ)) (b : β) :
    Bits P (fun a => F.candidate j b (x a) (d a) k) (61802 * (m:ℝ)^(0.021:ℝ)) := by
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  apply (unrestricted_cells (P:=P) (fun a => samples (2^j) (x a) (d a))
    (F.freq_le j b) (auxRes_pos j) hm hk).bound
  have h₁ := (Nat.floor_le (by positivity : 0 ≤ ((2^j:ℕ):ℝ)^(0.02:ℝ))).trans
    (rpow_le_rpow (by positivity) hu (by norm_num))
  rw [← rpow_mul (Nat.cast_nonneg _)] at h₁
  have h₂ := h₁.trans (rpow_le_rpow_of_exponent_le hp
    (by norm_num : (1.001:ℝ)*0.02 ≤ 0.021))
  have h₃ := rpow_le_rpow_of_exponent_le hp (by norm_num : (0.01:ℝ) ≤ 0.021)
  rw [auxRes, Nat.cast_pow, Nat.cast_ofNat, logb_pow,
    logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one]
  linarith only [h₂,h₃,log_power (zero_lt_one.trans_le hp)]

def word (slow : ℕ → β) (J : Finset ℕ) (x d j : ℕ) (i : ↥J) :=
  F.label slow j (x+i.val*d)

variable (slow : ℕ → β) (J : Finset ℕ) (W : Finset β)

theorem word_bits (x d : α → ℕ) (hm : 16 ≤ m) (hk : k+2 ≤ m^2)
    (hj : F.first ≤ j) (hu : ((2^j:ℕ):ℝ) ≤ (m:ℝ)^(1.001:ℝ))
    (hJ : ∀ i ∈ J, i < k)
    (hW : (W.card:ℝ) ≤ T * (m:ℝ)^(0.96:ℝ))
    (hw : ∀ a, P a → ∀ i ∈ J, slow (x a + i*d a) ∈ W)
    (hs : ∀ a, P a → ∀ c, P c → ∀ i ∈ J,
      slow (x a + i*d a) = slow (x c + i*d c)) :
    Bits P (fun a => F.word slow J (x a) (d a) j) (61802*T * (m:ℝ)^(0.981:ℝ)) := by
  let v (a : α) (b : ↥W) := F.candidate j b.val (x a) (d a) k
  have hc := Bits.product (v:=v) (u:=fun _ => 61802 * (m:ℝ)^(0.021:ℝ))
    (fun b => F.candidate_bits (P:=P) x d hm hk hu b.val)
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsum : (∑ _b : ↥W, 61802 * (m:ℝ)^(0.021:ℝ)) ≤
      61802*T * (m:ℝ)^(0.981:ℝ) := by
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hW (by positivity)).trans
    rw [mul_mul_mul_comm, ← rpow_add hp, show (0.96:ℝ)+0.021 = 0.981 by norm_num, mul_comm T]
  apply (hc.bound hsum).determines
  intro a ha c hc he
  funext i
  let l : Fin k := ⟨i.val,hJ i.val i.property⟩
  let b : ↥W := ⟨slow (x a + i.val*d a),hw a ha i.val i.property⟩
  have hh : F.candidate j (slow (x a + l.val*d a)) (x a) (d a) k l =
      F.candidate j (slow (x c + l.val*d c)) (x c) (d c) k l := by
    rw [← hs a ha c hc l.val i.property]
    exact congrFun (congrFun he b) l
  rw [F.candidate_eq slow hj, F.candidate_eq slow hj] at hh
  exact Int.ofNat_inj.mp hh

def rate (T : ℝ) := sparseRate * (61802*T)

theorem all_bits (x d : α → ℕ) (hm : 16 ≤ m) (hk : k+2 ≤ m^2) (hT : 0 < T)
    (hJ : ∀ i ∈ J, i < k)
    (hW : (W.card:ℝ) ≤ T * (m:ℝ)^(0.96:ℝ))
    (hw : ∀ a, P a → ∀ i ∈ J, slow (x a + i*d a) ∈ W)
    (hs : ∀ a, P a → ∀ c, P c → ∀ i ∈ J,
      slow (x a + i*d a) = slow (x c + i*d c))
    (ht : ∀ j ≥ F.first, (m:ℝ)^(1.001:ℝ) < ((2^j:ℕ):ℝ) →
      ∀ a, P a → ∀ c, P c → F.word slow J (x a) (d a) j = F.word slow J (x c) (d c) j) :
    Bits P (fun a j (_ : F.first ≤ j) => F.word slow J (x a) (d a) j)
      (rate T * (m:ℝ)^(0.982:ℝ)) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  apply (sparse_sum (B:=fun _ => ↥J → ℕ) (by omega : 1 ≤ m)
    (by positivity : 0 ≤ 61802*T * (m:ℝ)^(0.981:ℝ))
    (fun j => 2^j) dyadic_dominates F.first (fun a => F.word slow J (x a) (d a))
    (fun _ hj hu => F.word_bits slow J W x d hm hk hj hu hJ hW hw hs) ht).bound
  rw [rate, mul_mul_mul_comm, ← rpow_add hp, show (0.001:ℝ)+0.981 = 0.982 by norm_num]

#print axioms candidate_eq
#print axioms word_bits
#print axioms all_bits

end Aux

end
end GeoLabel
