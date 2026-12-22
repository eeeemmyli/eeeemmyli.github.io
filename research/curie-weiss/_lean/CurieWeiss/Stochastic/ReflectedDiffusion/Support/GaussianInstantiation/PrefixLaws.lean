module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.CountableConstruction.PrefixMatching
import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily

/-!
Private actual Gaussian finite-prefix instantiation. Arbitrary enumerated
nonnegative times are allowed, including repeats and time zero. No covariance
invertibility, monotone enumeration, Brownian process, or continuous extension
is assumed. Generic countable-law consistency premises are discharged below.
-/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Preorder Set
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
noncomputable section
open CurieWeiss.Stochastic.ReflectedDiffusionResearch.CountableConstruction

private def timeSet (t : ℕ → ℝ≥0) (n : ℕ) : Finset ℝ≥0 := by
  classical
  exact (Finset.Iic n).image t

private theorem time_mem (t : ℕ → ℝ≥0) (n : ℕ) (k : Finset.Iic n) :
    t k.val ∈ timeSet t n := by
  classical
  exact Finset.mem_image.mpr ⟨k.val, k.property, rfl⟩

private theorem timeSet_step (t : ℕ → ℝ≥0) (n : ℕ) :
    timeSet t n ⊆ timeSet t (n+1) := by
  classical
  intro a ha
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_image.mpr ⟨k, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hk).trans (Nat.le_succ n)), rfl⟩

private def gaussianPrefixRead (t : ℕ → ℝ≥0) (n : ℕ)
    (x : timeSet t n → ℝ) : History n :=
  fun k => x ⟨t k.val, time_mem t n k⟩

private theorem gaussianPrefixRead_measurable (t : ℕ → ℝ≥0) (n : ℕ) :
    Measurable (gaussianPrefixRead t n) := by
  apply measurable_pi_lambda
  intro k
  change Measurable (fun x : timeSet t n → ℝ => x (⟨t k.val, time_mem t n k⟩ : timeSet t n))
  exact measurable_pi_apply (X := fun _ : timeSet t n => ℝ)
    (⟨t k.val, time_mem t n k⟩ : timeSet t n)

private def gaussianPairRead (t : ℕ → ℝ≥0) (n : ℕ)
    (x : timeSet t (n+1) → ℝ) : History n × ℝ :=
  (gaussianPrefixRead t n (Finset.restrict₂ (π := fun _ : ℝ≥0 => ℝ) (timeSet_step t n) x),
    x ⟨t (n+1), time_mem t (n+1) ⟨n+1, by simp⟩⟩)

private theorem gaussianPairRead_measurable (t : ℕ → ℝ≥0) (n : ℕ) :
    Measurable (gaussianPairRead t n) := by
  have hf : Measurable (fun x : timeSet t (n+1) → ℝ =>
      gaussianPrefixRead t n (Finset.restrict₂ (π := fun _ : ℝ≥0 => ℝ) (timeSet_step t n) x)) :=
    (gaussianPrefixRead_measurable t n).comp
      (Finset.measurable_restrict₂ (X := fun _ : ℝ≥0 => ℝ) (timeSet_step t n))
  have hg : Measurable (fun x : timeSet t (n+1) → ℝ =>
      x (⟨t (n+1), time_mem t (n+1) ⟨n+1, by simp⟩⟩ : timeSet t (n+1))) :=
    measurable_pi_apply (X := fun _ : timeSet t (n+1) => ℝ)
      (⟨t (n+1), time_mem t (n+1) ⟨n+1, by simp⟩⟩ : timeSet t (n+1))
  exact hf.prodMk hg

private def gaussianPrefixLaw (t : ℕ → ℝ≥0) (n : ℕ) : Measure (History n) :=
  (BrownianReal.projectiveFamily (timeSet t n)).map (gaussianPrefixRead t n)

private def gaussianPairLaw (t : ℕ → ℝ≥0) (n : ℕ) : Measure (History n × ℝ) :=
  (BrownianReal.projectiveFamily (timeSet t (n+1))).map (gaussianPairRead t n)

private theorem gaussianPairLaw_probability (t : ℕ → ℝ≥0) (n : ℕ) :
    IsProbabilityMeasure (gaussianPairLaw t n) := by
  unfold gaussianPairLaw
  infer_instance

private theorem gaussianPairLaw_prefix (t : ℕ → ℝ≥0) (n : ℕ) :
    (gaussianPairLaw t n).map Prod.fst = gaussianPrefixLaw t n := by
  unfold gaussianPairLaw gaussianPrefixLaw
  rw [Measure.map_map measurable_fst (gaussianPairRead_measurable t n)]
  have he : Prod.fst ∘ gaussianPairRead t n =
      gaussianPrefixRead t n ∘ Finset.restrict₂ (π := fun _ : ℝ≥0 => ℝ) (timeSet_step t n) := rfl
  rw [he, ← Measure.map_map (gaussianPrefixRead_measurable t n) (Finset.measurable_restrict₂ (X := fun _ : ℝ≥0 => ℝ) (timeSet_step t n)),
    (BrownianReal.measurePreserving_restrict_projectiveFamily (timeSet_step t n)).map_eq]

private theorem gaussianPairRead_extend (t : ℕ → ℝ≥0) (n : ℕ) :
    extendHistory n ∘ gaussianPairRead t n = gaussianPrefixRead t (n+1) := by
  funext x k
  dsimp only [Function.comp_apply, extendHistory, gaussianPairRead, gaussianPrefixRead]
  split_ifs with hk
  · rfl
  · have he : k.val = n+1 := by
      have hbound := Finset.mem_Iic.mp k.property
      omega
    congr 1
    apply Subtype.ext
    exact (congrArg t he).symm

private theorem gaussianPairLaw_next (t : ℕ → ℝ≥0) (n : ℕ) :
    (gaussianPairLaw t n).map (extendHistory n) = gaussianPrefixLaw t (n+1) := by
  unfold gaussianPairLaw gaussianPrefixLaw
  rw [Measure.map_map (extendHistory_measurable n) (gaussianPairRead_measurable t n),
    gaussianPairRead_extend]

private theorem gaussianPrefixLaw_initial (t : ℕ → ℝ≥0) :
    gaussianPrefixLaw t 0 =
      (gaussianReal 0 (t 0)).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℝ)).symm := by
  let e : History 0 ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => ℝ)
  let z : timeSet t 0 := ⟨t 0, time_mem t 0 ⟨0, by simp⟩⟩
  have he : e ∘ gaussianPrefixRead t 0 = (fun x : timeSet t 0 → ℝ => x z) := by
    funext x
    change x ⟨t ((default : Finset.Iic 0).val), time_mem t 0 default⟩ = x z
    have hz : (default : Finset.Iic 0).val = 0 :=
      Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp (default : Finset.Iic 0).property)
    congr 1
  have hm : (gaussianPrefixLaw t 0).map e = gaussianReal 0 (t 0) := by
    unfold gaussianPrefixLaw
    rw [Measure.map_map e.measurable (gaussianPrefixRead_measurable t 0), he]
    exact (BrownianReal.measurePreserving_eval_projectiveFamily z).map_eq
  calc
    gaussianPrefixLaw t 0 = ((gaussianPrefixLaw t 0).map e).map e.symm :=
      (MeasurableEquiv.map_symm_map e).symm
    _ = _ := by rw [hm]

private theorem actual_gaussian_countable_prefix_matching (t : ℕ → ℝ≥0) (n : ℕ) :
    letI : ∀ k, IsProbabilityMeasure (gaussianPairLaw t k) := gaussianPairLaw_probability t
    (countablePrefixLaw (gaussianReal 0 (t 0)) (gaussianPairLaw t)).map (frestrictLe n) =
      gaussianPrefixLaw t n := by
  letI : ∀ k, IsProbabilityMeasure (gaussianPairLaw t k) := gaussianPairLaw_probability t
  exact countablePrefixLaw_prefix_matching (gaussianReal 0 (t 0))
    (gaussianPrefixLaw t) (gaussianPairLaw t)
    (gaussianPrefixLaw_initial t) (gaussianPairLaw_prefix t) (gaussianPairLaw_next t) n

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation
