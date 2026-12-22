module

import all CurieWeiss.Stochastic.SourceDiffusion.Interface
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-! Genuine generic filtered Brownian single-cell isometry. Coefficients may
use the ENTIRE supplied filtration, not just the natural Brownian path past.
All increment moments and independence are derived from the approved primitive
Brownian fields. No conditional moment or isometry is a premise. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion
noncomputable section

private theorem generic_filtered_increment_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W) (s u : ℝ≥0) :
    HasLaw (fun ω : Ω => W ω (s+u)-W ω s) (gaussianReal 0 u) μ := by
  refine ⟨(((ContinuousMap.measurable_eval (s+u)).comp hW.measurable).sub
    ((ContinuousMap.measurable_eval s).comp hW.measurable)).aemeasurable,?_⟩
  simpa only [add_tsub_cancel_left] using hW.gaussianIncrement s (s+u) (le_add_of_nonneg_right zero_le)

private theorem generic_filtered_increment_memLp_two
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W) (s u : ℝ≥0) :
    MemLp (fun ω : Ω => W ω (s+u)-W ω s) 2 μ :=
  (generic_filtered_increment_hasLaw μ F W hW s u).hasGaussianLaw.memLp_two

private theorem generic_filtered_increment_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W) (s u : ℝ≥0) :
    (∫ ω : Ω,W ω (s+u)-W ω s ∂μ)=0 := by
  rw [(generic_filtered_increment_hasLaw μ F W hW s u).integral_eq,integral_id_gaussianReal]

private theorem generic_filtered_increment_second_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W) (s u : ℝ≥0) :
    (∫ ω : Ω,(W ω (s+u)-W ω s)^2 ∂μ)=(u:ℝ) := by
  have hv := (generic_filtered_increment_hasLaw μ F W hW s u).variance_eq
  rw [variance_id_gaussianReal] at hv
  rw [variance_eq_integral (generic_filtered_increment_memLp_two μ F W hW s u).aemeasurable,
    generic_filtered_increment_mean μ F W hW s u] at hv
  simpa only [sub_zero] using hv

private theorem generic_filtered_past_increment_indep
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W) (s u : ℝ≥0)
    (H : Ω → ℝ) (hH : Measurable[F s] H) :
    IndepFun H (fun ω : Ω => W ω (s+u)-W ω s) μ := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B hA hB
  have hB' : MeasurableSet[MeasurableSpace.comap (fun ω : Ω => W ω (s+u)-W ω s)
      (inferInstance : MeasurableSpace ℝ)] ((fun ω : Ω => W ω (s+u)-W ω s) ⁻¹' B) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨B,hB,rfl⟩
  exact (Indep_iff _ _ μ).mp (hW.incrementIndependent s (s+u) (le_add_of_nonneg_right zero_le))
    _ _ (hH hA) hB'

private theorem generic_filtered_cell_integrable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W) (s u : ℝ≥0)
    (H : Ω → ℝ) (hH : Measurable[F s] H) (hHL2 : MemLp H 2 μ) :
    Integrable (fun ω : Ω => H ω*(W ω (s+u)-W ω s)) μ :=
  (generic_filtered_past_increment_indep μ F W hW s u H hH).integrable_mul
    (hHL2.integrable (by norm_num))
    ((generic_filtered_increment_memLp_two μ F W hW s u).integrable (by norm_num))

private theorem generic_filtered_cell_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W) (s u : ℝ≥0)
    (H : Ω → ℝ) (hH : Measurable[F s] H) (hHL2 : MemLp H 2 μ) :
    (∫ ω : Ω,H ω*(W ω (s+u)-W ω s) ∂μ)=0 := by
  rw [(generic_filtered_past_increment_indep μ F W hW s u H hH).integral_fun_mul_eq_mul_integral
    hHL2.aestronglyMeasurable (generic_filtered_increment_memLp_two μ F W hW s u).aestronglyMeasurable,
    generic_filtered_increment_mean μ F W hW s u,mul_zero]

private theorem generic_filtered_cell_square_integrable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W) (s u : ℝ≥0)
    (H : Ω → ℝ) (hH : Measurable[F s] H) (hHL2 : MemLp H 2 μ) :
    Integrable (fun ω : Ω => (H ω*(W ω (s+u)-W ω s))^2) μ := by
  have hi := (generic_filtered_past_increment_indep μ F W hW s u H hH).comp
    (show Measurable (fun x : ℝ => x^2) by fun_prop)
    (show Measurable (fun x : ℝ => x^2) by fun_prop)
  have hc := hi.integrable_mul hHL2.integrable_sq
    (generic_filtered_increment_memLp_two μ F W hW s u).integrable_sq
  simpa only [Function.comp_def,Pi.mul_def,mul_pow] using hc

private theorem generic_filtered_cell_memLp_two
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W) (s u : ℝ≥0)
    (H : Ω → ℝ) (hH : Measurable[F s] H) (hHL2 : MemLp H 2 μ) :
    MemLp (fun ω : Ω => H ω*(W ω (s+u)-W ω s)) 2 μ := by
  exact (memLp_two_iff_integrable_sq (hHL2.aestronglyMeasurable.mul
    (generic_filtered_increment_memLp_two μ F W hW s u).aestronglyMeasurable)).mpr
      (generic_filtered_cell_square_integrable μ F W hW s u H hH hHL2)

private theorem generic_filtered_cell_isometry
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W) (s u : ℝ≥0)
    (H : Ω → ℝ) (hH : Measurable[F s] H) (hHL2 : MemLp H 2 μ) :
    (∫ ω : Ω,(H ω*(W ω (s+u)-W ω s))^2 ∂μ)=
      (u:ℝ)*(∫ ω : Ω,(H ω)^2 ∂μ) := by
  have hi := (generic_filtered_past_increment_indep μ F W hW s u H hH).comp
    (show Measurable (fun x : ℝ => x^2) by fun_prop)
    (show Measurable (fun x : ℝ => x^2) by fun_prop)
  have he := hi.integral_fun_mul_eq_mul_integral hHL2.integrable_sq.aestronglyMeasurable
    (generic_filtered_increment_memLp_two μ F W hW s u).integrable_sq.aestronglyMeasurable
  simpa only [Function.comp_apply,←mul_pow,generic_filtered_increment_second_moment μ F W hW s u,mul_comm] using he

private theorem generic_filtered_cell_integrable_of_integrable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W) (s u : ℝ≥0)
    (H : Ω → ℝ) (hH : Measurable[F s] H) (hHI : Integrable H μ) :
    Integrable (fun ω : Ω => H ω*(W ω (s+u)-W ω s)) μ :=
  (generic_filtered_past_increment_indep μ F W hW s u H hH).integrable_mul hHI
    ((generic_filtered_increment_memLp_two μ F W hW s u).integrable (by norm_num))

private theorem generic_filtered_cell_mean_of_integrable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W) (s u : ℝ≥0)
    (H : Ω → ℝ) (hH : Measurable[F s] H) (hHI : Integrable H μ) :
    (∫ ω : Ω,H ω*(W ω (s+u)-W ω s) ∂μ)=0 := by
  rw [(generic_filtered_past_increment_indep μ F W hW s u H hH).integral_fun_mul_eq_mul_integral
    hHI.aestronglyMeasurable (generic_filtered_increment_memLp_two μ F W hW s u).aestronglyMeasurable,
    generic_filtered_increment_mean μ F W hW s u,mul_zero]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
