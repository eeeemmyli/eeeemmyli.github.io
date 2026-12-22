module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.WeightedVariation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.RawProcessSteps

/-! Actual RAW strict-stopped bounded coefficient correction in measure.
The only conditional noise subsequence premise is discharged by the actual
Brownian quadratic variation theorem; original H need not be continuous. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private def actualRawStoppedResponseNoiseCorrection
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (T : ℝ≥0) (τ : C(ℝ≥0,ℝ) → ℝ≥0∞) (H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ)
    (n : ℕ) (W : C(ℝ≥0,ℝ)) : ℝ :=
  ∑ i : Fin (2^n), strictStoppedValue (dyadicLeft T n i).val (τ W) (H (dyadicLeft T n i) W)*
    ((canonicalResponseMap h hp z hz f L hf hh W ((dyadicLeft T n i).val+dyadicStepWidth T n)-
      canonicalResponseMap h hp z hz f L hf hh W (dyadicLeft T n i).val)^2-
      (W ((dyadicLeft T n i).val+dyadicStepWidth T n)-W (dyadicLeft T n i).val)^2)

private theorem actualRawStoppedResponseNoiseCorrection_measurable
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (T : ℝ≥0) (τ : C(ℝ≥0,ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ)
    (hHN : ∀ t,Measurable[actualBrownianNatural t.val] (H t)) (n : ℕ) :
    Measurable (actualRawStoppedResponseNoiseCorrection h hp z hz f L hf hh T τ H n) := by
  unfold actualRawStoppedResponseNoiseCorrection
  apply Finset.measurable_sum
  intro i _
  have hH : Measurable (H (dyadicLeft T n i)) :=
    (hHN _).mono (actualBrownianNatural.le _) le_rfl
  have hc : Measurable (fun W : C(ℝ≥0,ℝ) =>
      strictStoppedValue (dyadicLeft T n i).val (τ W) (H (dyadicLeft T n i) W)) := by
    unfold strictStoppedValue
    exact Measurable.ite ((actualBrownianNatural.le (dyadicLeft T n i).val) _
      (actual_strict_survival_natural τ hτ (dyadicLeft T n i).val)) hH measurable_const
  have hZ : Measurable (fun W : C(ℝ≥0,ℝ) =>
      canonicalResponseMap h hp z hz f L hf hh W ((dyadicLeft T n i).val+dyadicStepWidth T n)-
      canonicalResponseMap h hp z hz f L hf hh W (dyadicLeft T n i).val) :=
    ((ContinuousMap.measurable_eval _).comp (canonicalResponseMap_measurable h hp z hz f L hf hh)).sub
      ((ContinuousMap.measurable_eval _).comp (canonicalResponseMap_measurable h hp z hz f L hf hh))
  have hW : Measurable (fun W : C(ℝ≥0,ℝ) =>
      W ((dyadicLeft T n i).val+dyadicStepWidth T n)-W (dyadicLeft T n i).val) :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  exact hc.mul ((hZ.pow_const 2).sub (hW.pow_const 2))

private theorem actualRawStoppedResponseNoiseCorrection_tendstoInMeasure
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (T : ℝ≥0) (τ : C(ℝ≥0,ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ)
    (hHN : ∀ t,Measurable[actualBrownianNatural t.val] (H t))
    (C : ℝ) (hC : 0≤C)
    (hbound : ∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw,∀ t : Icc 0 T,|H t W|≤C) :
    TendstoInMeasure pathLaw (actualRawStoppedResponseNoiseCorrection h hp z hz f L hf hh T τ H)
      atTop (fun _ => (0:ℝ)) := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (actualRawStoppedResponseNoiseCorrection_measurable h hp z hz f L hf hh T τ hτ H hHN n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨ms,hms,hae⟩ := ((actualDyadicNoiseSquareSum_tendstoInMeasure T).comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hms,?_⟩
  filter_upwards [hae,hbound] with W hW hB
  have hc (n : ℕ) (i : Fin (2^n)) :
      |strictStoppedValue (dyadicLeft T n i).val (τ W) (H (dyadicLeft T n i) W)|≤C := by
    unfold strictStoppedValue
    split_ifs
    · exact hB _
    · simpa only [abs_zero] using hC
  exact actual_weighted_response_noise_correction_subsequence h hp z hz f L hf hh W T
    (fun n i => strictStoppedValue (dyadicLeft T n i).val (τ W) (H (dyadicLeft T n i) W)) C hC hc
    (fun n => ns (ms n)) (hns.tendsto_atTop.comp hms.tendsto_atTop) hW

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
