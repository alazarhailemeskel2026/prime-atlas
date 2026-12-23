import PilotTransferMasks

/-!
# Transfer to arbitrary integer intervals

The word formulation uses the interval starting at zero. Translating
the sites in the conditional sign experiment shows that its expectation
is the same on every integer interval of that length for a stationary
pilot law. The number of tests needed to invoke the transfer is
unchanged. No restriction on the location of the interval is imposed.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace PilotTransfer

variable {T U : Finset ℤ} {P : Profile} {X : Pilot}
  {l l' : ℤ} {N N' : ℕ} {ε A : ℝ} {θ : Params}

def moveSites (s : ℤ) (D : Finset ℤ) := D.image (s + ·)

def moveSigns (s : ℤ) (w : Signs) : Signs := fun z => w (s + z)

private theorem add_injective (s : ℤ) : Function.Injective (s + ·) :=
  fun _ _ he => add_left_cancel he

private theorem move_powerset (s : ℤ) (D : Finset ℤ) :
    (moveSites s D).powerset = D.powerset.image (moveSites s) := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · intro V hv
    obtain ⟨U, hu, rfl⟩ := mem_image.mp hv
    exact mem_powerset.mpr (image_subset_image (mem_powerset.mp hu))
  · have hi : Function.Injective (moveSites s) := image_injective (add_injective s)
    rw [card_image_of_injective _ hi, card_powerset,
      card_powerset, moveSites, card_image_of_injective _ (add_injective s)]

private theorem moveSigns_signs (s : ℤ) (U : Finset ℤ) :
    moveSigns s (signs (moveSites s U)) = signs U := by
  funext z
  simp [moveSigns, signs, moveSites]

theorem siteMean_translate (s : ℤ) (P : Profile) (D : Finset ℤ) (f : Signs → ℝ) :
    siteMean (translate s P) D f =
      siteMean P (moveSites s D) (fun w => f (moveSigns s w)) := by
  have hi : Function.Injective (moveSites s) := image_injective (add_injective s)
  unfold siteMean
  rw [move_powerset, sum_image hi.injOn]
  apply sum_congr rfl
  intro U _
  have he : siteMass P (moveSites s D) (moveSites s U) = siteMass (translate s P) D U := by
    unfold siteMass
    rw [show moveSites s D = D.image (s + ·) from rfl, prod_image (add_injective s).injOn]
    apply prod_congr rfl
    intro z _
    change colorProb (moveSigns s (signs (moveSites s U)) z) _ = _
    rw [moveSigns_signs]
    rfl
  simp only [he, moveSigns_signs]

theorem move_maskSites (s : ℤ) (T : Finset ℤ) (l : ℤ) (N : ℕ) :
    moveSites s (maskSites T l N) = maskSites T (s + l) N := by
  ext z
  simp only [moveSites, mem_image, maskSites, mem_biUnion, mem_sites]
  constructor
  · rintro ⟨y, ⟨t, ht, hl, hu⟩, rfl⟩
    exact ⟨t, ht, by omega, by omega⟩
  · rintro ⟨t, ht, hl, hu⟩
    exact ⟨z - s, ⟨t, ht, by omega, by omega⟩, by omega⟩

theorem maskMax_translate (s : ℤ) (T : Finset ℤ) (l : ℤ) (N : ℕ) (b : Bool) (w : Signs) :
    maskMax T l N b (moveSigns s w) = maskMax T (s + l) N b w := by
  have he : masked T b (moveSigns s w) = fun z => masked T b w (s + z) := by
    funext z
    simp only [masked, moveSigns, add_assoc]
  rw [maskMax, he, idealMax_translate]
  rfl

theorem maskMean_translate (s : ℤ) (P : Profile) (T : Finset ℤ) (l : ℤ)
    (N : ℕ) (b : Bool) :
    maskMean (translate s P) T l N b = maskMean P T (s + l) N b := by
  unfold maskMean
  rw [siteMean_translate, move_maskSites]
  simp only [maskMax_translate]

theorem maskMean_mono (hP : ∀ z, 0 ≤ P z ∧ P z ≤ 1)
    (ht : T ⊆ U) (hl : l' ≤ l) (hu : l + N ≤ l' + N') (b : Bool) :
    maskMean P U l N b ≤ maskMean P T l' N' b := by
  let D := maskSites U l N ∪ maskSites T l' N'
  have h₁ : maskSites U l N ⊆ D := subset_union_left
  have h₂ : maskSites T l' N' ⊆ D := subset_union_right
  rw [← maskMean_enlarge P b h₁, ← maskMean_enlarge P b h₂]
  apply siteMean_mono hP
  intro w
  exact Nat.cast_le.mpr (idealMax_mono hl hu fun _ _ _ hw t ht' => hw t (ht ht'))

theorem Pilot.Stationary.maskMean_eq (hs : X.Stationary) (T : Finset ℤ)
    (l : ℤ) (N : ℕ) (b : Bool) :
    X.expect (fun P => PilotTransfer.maskMean P T l N b) =
      X.expect (fun P => PilotTransfer.maskMean P T 0 N b) := by
  simpa only [maskMean_translate, add_zero] using
    hs l (fun P => PilotTransfer.maskMean P T 0 N b)

theorem Pilot.Stationary.expected_interval (hs : X.Stationary) (l : ℤ) (N : ℕ) (b : Bool) :
    X.expect (fun P => maskMean P {0} l N b) = expectedMax X b N := by
  rw [hs.maskMean_eq]
  simp only [maskMean_zero, expectedMax, jointMean]

theorem TransferAt.intervals (h : TransferAt ε A θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∃ R ≥ n, ∀ (X : Pilot) (b : Bool),
      X.Stationary → InRange θ X → Tests ε A θ R b X →
      ∀ l : ℤ, X.expect (fun P => maskMean P {0} l (n + 1) b) ≤ K * ((n : ℝ) + 1) := by
  obtain ⟨K, hk, hh⟩ := h
  refine ⟨K, hk, ?_⟩
  intro n
  obtain ⟨R, hr, he⟩ := hh n
  refine ⟨R, hr, ?_⟩
  intro X b hs hv ht l
  rw [hs.expected_interval]
  exact he X b hs hv ht

#print axioms siteMean_translate
#print axioms maskMean_translate
#print axioms maskMean_mono
#print axioms Pilot.Stationary.expected_interval
#print axioms TransferAt.intervals

end PilotTransfer
