import GeoLabelSmallStep

/-!
# A change of centering forces proximity to the cut

This argument uses just the mesh and the error of a single real
coordinate. A repeated centered cell at two distinct positions,
together with a change of centering anywhere, forces the slope to
be at most four times the rounding tolerance. The unrounded start
is then close to a half-integer.
-/

set_option autoImplicit false

namespace GeoLabel

noncomputable section

def Moves (k : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ z < k, nearest (f z) ≠ nearest (f 0)

def NearCut (ℓ k : ℕ) (a : ℝ) : Prop :=
  ∃ n : ℤ, |a - ((n:ℝ) + 1/2)| ≤ (4*(k:ℝ)+1) * blur ℓ

structure Track (ℓ k : ℕ) (a w : ℝ) (f : ℕ → ℝ) : Prop extends Stable ℓ k where
  step : |w| ≤ 3 * width ℓ
  error : ∀ z, |a + (z:ℕ)*w - f z| ≤ blur ℓ

namespace Track

variable {ℓ k i j : ℕ} {a w : ℝ} {f : ℕ → ℝ}

private theorem spread (h : Track ℓ k a w f) {z : ℕ} (hz : z ≤ k) :
    |f z - a| ≤ k*|w| + blur ℓ := by
  have h₁ := abs_le.mp (h.error z)
  have h₂ := mul_le_mul_of_nonneg_left (le_abs_self w) (Nat.cast_nonneg (α:=ℝ) z)
  have h₃ := mul_le_mul_of_nonneg_left (neg_le_abs w) (Nat.cast_nonneg (α:=ℝ) z)
  have h₄ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hz) (abs_nonneg w)
  exact abs_le.mpr ⟨by linarith only [h₁.2,h₃,h₄],by linarith only [h₁.1,h₂,h₄]⟩

private theorem diameter (h : Track ℓ k a w f) {z u : ℕ} (hz : z ≤ k) (hu : u ≤ k) :
    |f z - f u| ≤ 1/10 := by
  have h₁ := abs_le.mp (h.spread hz)
  have h₂ := abs_le.mp (h.spread hu)
  have h₃ := mul_le_mul_of_nonneg_left h.step (Nat.cast_nonneg (α:=ℝ) k)
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃,h.narrow,Stable.blur_le ℓ,
    width_pos h.toStable.positive]

theorem center_index (h : Track ℓ k a w f) {z : ℕ} (hz : z < k) :
    |nearest (f z) - nearest (f 0)| ≤ 1 := by
  have h₁ := abs_le.mp (h.diameter hz.le (Nat.zero_le _))
  have h₂ := center_mem (f z)
  have h₃ := center_mem (f 0)
  unfold center at h₂ h₃
  have hh : |(nearest (f z):ℝ) - nearest (f 0)| < 2 := by
    exact abs_lt.mpr ⟨by linarith only [h₁.1,h₂.2,h₃.1],
      by linarith only [h₁.2,h₂.1,h₃.2]⟩
  have hh' : |nearest (f z) - nearest (f 0)| < 2 := by exact_mod_cast hh
  rw [abs_lt] at hh'
  rw [abs_le]
  omega

private theorem touch (h : Track ℓ k a w f) (hv : Moves k f) :
    ∃ n : ℤ, |a - ((n:ℝ)+1/2)| ≤ k*|w| + blur ℓ := by
  obtain ⟨z,hz,hn⟩ := hv
  have h₁ := abs_le.mp (h.spread hz.le)
  have h₂ := abs_le.mp (h.spread (Nat.zero_le _))
  have h₃ := center_mem (f z)
  have h₄ := center_mem (f 0)
  unfold center at h₃ h₄
  rcases lt_or_gt_of_ne hn with hl | hl
  · have he : (nearest (f z):ℝ)+1 ≤ nearest (f 0) := by
      exact_mod_cast (show nearest (f z)+1 ≤ nearest (f 0) by omega)
    exact ⟨nearest (f z),abs_le.mpr ⟨by linarith only [h₂.2,h₄.1,he],
      by linarith only [h₁.1,h₃.2]⟩⟩
  · have he : (nearest (f 0):ℝ)+1 ≤ nearest (f z) := by
      exact_mod_cast (show nearest (f 0)+1 ≤ nearest (f z) by omega)
    exact ⟨nearest (f 0),abs_le.mpr ⟨by linarith only [h₁.2,h₃.1,he],
      by linarith only [h₂.1,h₄.2]⟩⟩

private theorem towards_cut (u : ℝ) (n : ℤ) :
    1/2 - |center u| ≤ |u - ((n:ℝ)+1/2)| := by
  unfold center
  rcases le_or_gt (nearest u) n with he | he
  · have h : (nearest u:ℝ) ≤ n := by exact_mod_cast he
    linarith only [h, le_abs_self (u-(nearest u:ℝ)), neg_le_abs (u-((n:ℝ)+1/2))]
  · have h : (n:ℝ)+1 ≤ nearest u := by
      exact_mod_cast (show n+1 ≤ nearest u by omega)
    linarith only [h, neg_le_abs (u-(nearest u:ℝ)), le_abs_self (u-((n:ℝ)+1/2))]

private theorem repeat_index (h : Track ℓ k a w f) (hij : i < j) (hj : j < k)
    (he : yCell ℓ (center (f i)) = yCell ℓ (center (f j))) :
    nearest (f i) = nearest (f j) := by
  have hc := abs_le.mp (cell_diameter h.toStable.positive (center_mem _) he)
  have hs := abs_le.mp (h.diameter (hij.trans hj).le hj.le)
  have hn : width ℓ ≤ 1/100 := by
    linarith only [h.narrow,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k)
      (width_pos h.toStable.positive).le]
  unfold center at hc
  have hv : |(nearest (f i):ℝ)-nearest (f j)| < 1 :=
    abs_lt.mpr ⟨by linarith only [hc.2,hs.1,hn],by linarith only [hc.1,hs.2,hn]⟩
  have hv' : |nearest (f i)-nearest (f j)| < 1 := by exact_mod_cast hv
  rw [abs_lt] at hv'
  omega

private theorem step_bound (h : Track ℓ k a w f) (hij : i < j) :
    |w| ≤ |f i - f j| + 2 * blur ℓ := by
  have h₁ := abs_le.mp (h.error i)
  have h₂ := abs_le.mp (h.error j)
  have he : |((j:ℝ)-i)*w| ≤ |f i - f j| + 2 * blur ℓ := by
    apply abs_le.mpr
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,le_abs_self (f i-f j),neg_le_abs (f i-f j)]
  have h₃ : 1 ≤ (j:ℝ)-i := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast hij
  rw [abs_mul, abs_of_nonneg (zero_le_one.trans h₃)] at he
  exact (le_mul_of_one_le_left (abs_nonneg _) h₃).trans he

theorem near (h : Track ℓ k a w f) (hij : i < j) (hj : j < k)
    (he : yCell ℓ (center (f i)) = yCell ℓ (center (f j)))
    (hv : Moves k f) : NearCut ℓ k a := by
  obtain ⟨n,hn⟩ := h.touch hv
  have ha : 1/2 - |center (f i)| + offset ℓ ≤
      2 * (k*|w| + blur ℓ) + blur ℓ := by
    have hb := (towards_cut (f i) n).trans (abs_sub_le (f i) a ((n:ℝ)+1/2))
    linarith only [hb, hn, h.spread (hij.trans hj).le, h.close]
  have hd := (cell_diameter_at h.toStable.positive (center_mem _) he).trans
    (mul_le_mul_of_nonneg_left ha (width_pos h.toStable.positive).le)
  have hs : center (f i) - center (f j) = f i - f j := by
    unfold center
    rw [h.repeat_index hij hj he,sub_sub_sub_cancel_right]
  rw [hs] at hd
  have hw : |w| ≤ 4 * blur ℓ := by
    have h₁ := mul_le_mul_of_nonneg_right h.narrow (abs_nonneg w)
    have h₂ := mul_le_mul_of_nonneg_right h.narrow h.toStable.blur_pos.le
    have h₃ := mul_nonneg (width_pos h.toStable.positive).le (abs_nonneg w)
    have h₄ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k)
      (mul_nonneg (width_pos h.toStable.positive).le h.toStable.blur_pos.le)
    linarith only [h.step_bound hij,hd,h₁,h₂,h₃,h₄,h.toStable.blur_pos]
  exact ⟨n, by linarith only [hn,mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) k)]⟩

#print axioms center_index
#print axioms near

end Track

end
end GeoLabel

/-!
# At most one varying centering index

Two coordinates from the radix construction differ in their
unrounded start by multiplication by an even power of two. Thus
two changes of centering would put the same number close to an
integer and a half-integer. A single coordinate can be chosen to
account for all changes, with an integer correction in {-1,0,1}.
-/

namespace GeoLabel

noncomputable section

variable {ℓ k x d i j : ℕ}

private theorem even_radix (h : Stable ℓ k) {r : ℕ} (hr : 0 < r) :
    ∃ b : ℤ, (radix ℓ)^r = 2*b := by
  have hd : 0 < depth ℓ := (dim_pos h.positive).trans_le h.dim_le_depth
  obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hd hr).ne'
  refine ⟨2^e, ?_⟩
  rw [radix, ← pow_mul, he, pow_succ]
  push_cast
  exact mul_comm _ _

private theorem theta_ratio (x : ℕ) {t u : Fin (dim ℓ)} (htu : t < u) :
    theta ℓ x t = (radix ℓ)^(u.val-t.val) * theta ℓ x u := by
  have hq := zero_lt_one.trans_le (one_le_radix ℓ)
  have he : u.val+1 = (t.val+1) + (u.val-t.val) := by omega
  rw [theta, theta, he, pow_add (radix ℓ) (t.val+1) (u.val-t.val)]
  field_simp

private theorem half_separated (v n : ℤ) : 1/2 ≤ |(v:ℝ)-((n:ℝ)+1/2)| := by
  rcases le_or_gt v n with h | h
  · have hr : (v:ℝ) ≤ n := by exact_mod_cast h
    linarith only [hr, neg_le_abs ((v:ℝ)-((n:ℝ)+1/2))]
  · have hr : (n:ℝ)+1 ≤ v := by exact_mod_cast (show n+1 ≤ v by omega)
    linarith only [hr, le_abs_self ((v:ℝ)-((n:ℝ)+1/2))]

theorem near_unique_lt (h : Stable ℓ k) {t u : Fin (dim ℓ)} (htu : t < u)
    (ht : NearCut ℓ k (theta ℓ x t)) (hu : NearCut ℓ k (theta ℓ x u)) : False := by
  obtain ⟨n,hn⟩ := ht
  obtain ⟨m,hm⟩ := hu
  let r := u.val-t.val
  obtain ⟨b,hb⟩ := even_radix h (Nat.sub_pos_of_lt (show t.val < u.val from htu))
  let v := (2*m+1)*b
  have hv : (v:ℝ) = (radix ℓ)^r * ((m:ℝ)+1/2) := by
    unfold v r
    rw [hb]
    push_cast
    ring
  have hp : 0 ≤ 4*(k:ℝ)+1 := by positivity
  have ha : |theta ℓ x t - v| ≤ (4*(k:ℝ)+1) * width ℓ := by
    have hq := one_le_radix ℓ
    rw [hv, theta_ratio x htu]
    change |(radix ℓ)^r * theta ℓ x u - (radix ℓ)^r * ((m:ℝ)+1/2)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (radix ℓ)^r)]
    apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (radix ℓ)^r)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.amplify (by unfold r; omega)) hp
  have ht := hn.trans (mul_le_mul_of_nonneg_left (Stable.blur_le ℓ) hp)
  rw [abs_sub_comm] at ha
  have h₁ := (half_separated v n).trans (abs_sub_le _ (theta ℓ x t) _)
  linarith only [h₁,ha,ht,h.narrow,width_pos h.positive]

structure Correction (ℓ k x d : ℕ) where
  shifts : Fin (dim ℓ) → ℤ
  exceptional : Fin (dim ℓ)
  fixed : ∀ t, t ≠ exceptional → ∀ z < k,
    nearest (lifted ℓ x d t (shifts t) z) = nearest (lifted ℓ x d t (shifts t) 0)
  jump : ∀ z < k,
    |nearest (lifted ℓ x d exceptional (shifts exceptional) z) -
      nearest (lifted ℓ x d exceptional (shifts exceptional) 0)| ≤ 1

theorem correction_exists (h : Stable ℓ k) (hij : i < j) (hj : j < k)
    (hgap : j-i ≤ cutoff ℓ)
    (he : reading ℓ x d i = reading ℓ x d j) : Nonempty (Correction ℓ k x d) := by
  have hx : xObs ℓ x d i = xObs ℓ x d j := congrArg Prod.fst he
  have hy : yObs ℓ x d i = yObs ℓ x d j :=
    congrArg (fun p : GeoData ℓ => p.2.1) he
  choose s hs using fun t => small_step (x:=x) (d:=d) h hij hgap t (congrFun hx t)
  have htrack (t : Fin (dim ℓ)) :
      Track ℓ k (theta ℓ x t) (theta ℓ d t - s t) (lifted ℓ x d t (s t)) :=
    ⟨h,hs t,lift_close h t x d (s t)⟩
  have hnear (t : Fin (dim ℓ)) : Moves k (lifted ℓ x d t (s t)) →
      NearCut ℓ k (theta ℓ x t) := by
    apply (htrack t).near hij hj
    rw [lifted_center, lifted_center, ← yObs_eq, ← yObs_eq]
    exact congrFun hy t
  by_cases hv : ∃ t, Moves k (lifted ℓ x d t (s t))
  · obtain ⟨u,hu⟩ := hv
    refine ⟨⟨s,u,?_,fun _ hz => (htrack u).center_index hz⟩⟩
    intro t ht z hz
    by_contra hn
    have h₁ := hnear t ⟨z,hz,hn⟩
    have h₂ := hnear u hu
    rcases lt_or_gt_of_ne ht with htu | hut
    · exact near_unique_lt h htu h₁ h₂
    · exact near_unique_lt h hut h₂ h₁
  · let u : Fin (dim ℓ) := ⟨0,dim_pos h.positive⟩
    refine ⟨⟨s,u,?_,fun _ hz => (htrack u).center_index hz⟩⟩
    intro t _ z hz
    by_contra hn
    exact hv ⟨t,z,hz,hn⟩

#print axioms near_unique_lt
#print axioms correction_exists

end
end GeoLabel
