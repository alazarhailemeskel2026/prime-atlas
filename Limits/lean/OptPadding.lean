import OptHistogram
set_option autoImplicit false

/-!
# A quantitative penalty for duplicate forecasts

A repeated row can be replaced freely without losing any existing hit.
Average the number of remaining holes over all 16,384 replacements.
Each old hole survives exactly 14,913 choices of replacement.
-/
namespace Cube.Optimal

private def replaceRow (f : W 4 → W 14) (i : W 4) (x : W 14) (j : W 4) :=
  if j = i then x else f j

private theorem nearestReplace (f : W 4 → W 14) (i j : W 4)
    (same : f i = f j) (ne : i ≠ j) (x y : W 14) :
    nearest (replaceRow f i x) y = min (nearest f y) (dist y x) := by
  have a := nearest_le (replaceRow f i x) y i
  simp only [replaceRow, ↓reduceIte] at a
  have b : nearest (replaceRow f i x) y ≤ nearest f y := by
    obtain ⟨k,hk⟩ := nearest_hit f y
    by_cases h : k=i
    · subst k
      have p := nearest_le (replaceRow f i x) y j
      rw [hk, same]
      simpa only [replaceRow, if_neg (Ne.symm ne)] using p
    · rw [hk]
      simpa only [replaceRow,if_neg h] using nearest_le (replaceRow f i x) y k
  obtain ⟨k,hk⟩ := nearest_hit (replaceRow f i x) y
  have lo := nearest_le f y k
  change nearest (replaceRow f i x) y = dist y (if k=i then x else f k) at hk
  split at hk <;> omega

private theorem outsideCount (y : W 14) :
    sum 14 (fun x => ind (5 ≤ dist y x)) = 14913 := by
  have h := sum_inter (fun d => ind (5 ≤ d)) (fun _ => 1) y y
  simp only [dist_self, Int.mul_one] at h
  simp only [dist_symm y, h]
  decide +kernel

private theorem replacementSum (f : W 4 → W 14) (i j : W 4)
    (same : f i = f j) (ne : i ≠ j) :
    sum 14 (fun x => holes14 (replaceRow f i x)) = 14913 * holes14 f := by
  have entry (x y : W 14) :
      ind (5 ≤ nearest (replaceRow f i x) y) =
      ind (5 ≤ dist y x) * ind (5 ≤ nearest f y) := by
    rw [nearestReplace f i j same ne]
    unfold ind
    split <;> split <;> split <;> omega
  simp only [← nearest_holes, entry]
  rw [sum_comm]
  simp only [sum_mul, outsideCount, mul_sum]

theorem repeatBound (lower : ∀ f : W 4 → W 14, 688 ≤ holes14 f)
    (f : W 4 → W 14) (i j : W 4) (same : f i = f j) (ne : i ≠ j) :
    756 ≤ holes14 f := by
  have h := sum_le (fun x => lower (replaceRow f i x))
  rw [sum_const, replacementSum f i j same ne] at h
  omega

theorem noRepeats (lower : ∀ f : W 4 → W 14, 688 ≤ holes14 f)
    (f : W 4 → W 14) (h : holes14 f ≤ 755) : Function.Injective f := by
  intro i j e
  by_cases ne : i=j
  · exact ne
  · have := repeatBound lower f i j e ne
    omega

#print axioms repeatBound
#print axioms noRepeats
end Cube.Optimal
