module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DriftSquares
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.RegulatorSquares

/-! The ACTUAL finite-variation part of the constructed transformed response,
its exact noise decomposition and zero dyadic quadratic variation. No BV or
quadratic-variation conclusion is added as a model hypothesis. -/
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private def canonicalFiniteVariation (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  canonicalDriftPart h hp z hz f L hf hh W+canonicalCorrection h hp z hz f L hf hh W

private theorem canonicalResponse_noise_decomposition
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (t : ℝ≥0) :
    canonicalResponseMap h hp z hz f L hf hh W t=z+(W t-W 0)+
      canonicalFiniteVariation h hp z hz f L hf hh W t := by
  simpa only [canonicalFiniteVariation,canonicalDriftPart,ContinuousMap.add_apply,
    ContinuousMap.coe_mk,add_assoc] using canonicalResponse_equation h hp z hz f L hf hh W t

private def actualDyadicFiniteVariationSquareSum
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i : Fin (2^n), (canonicalFiniteVariation h hp z hz f L hf hh W
    ((dyadicLeft T n i).val+dyadicStepWidth T n)-
    canonicalFiniteVariation h hp z hz f L hf hh W (dyadicLeft T n i).val)^2

private theorem actualDyadicFiniteVariationSquareSum_bound
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (n : ℕ) :
    actualDyadicFiniteVariationSquareSum h hp z hz f L hf hh W T n≤
      2*actualDyadicDriftSquareSum h hp z hz f L hf hh W T n+
      2*actualDyadicRegulatorSquareSum h hp z hz f L hf hh W T n := by
  change (∑ i : Fin (2^n), ((canonicalDriftPart h hp z hz f L hf hh W
      ((dyadicLeft T n i).val+dyadicStepWidth T n)+canonicalCorrection h hp z hz f L hf hh W
      ((dyadicLeft T n i).val+dyadicStepWidth T n))-
      (canonicalDriftPart h hp z hz f L hf hh W (dyadicLeft T n i).val+
        canonicalCorrection h hp z hz f L hf hh W (dyadicLeft T n i).val))^2)≤ _
  unfold actualDyadicDriftSquareSum actualDyadicRegulatorSquareSum
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg ((canonicalDriftPart h hp z hz f L hf hh W
    ((dyadicLeft T n i).val+dyadicStepWidth T n)-canonicalDriftPart h hp z hz f L hf hh W
      (dyadicLeft T n i).val)-(canonicalCorrection h hp z hz f L hf hh W
    ((dyadicLeft T n i).val+dyadicStepWidth T n)-canonicalCorrection h hp z hz f L hf hh W
      (dyadicLeft T n i).val))]

private theorem actualDyadicFiniteVariationSquareSum_tendsto_zero
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) :
    Tendsto (actualDyadicFiniteVariationSquareSum h hp z hz f L hf hh W T) atTop (𝓝 0) := by
  have hd := actualDyadicDriftSquareSum_tendsto_zero h hp z hz f L hf hh W T
  have hk := actualDyadicRegulatorSquareSum_tendsto_zero h hp z hz f L hf hh W T
  have hu : Tendsto (fun n : ℕ => 2*actualDyadicDriftSquareSum h hp z hz f L hf hh W T n+
      2*actualDyadicRegulatorSquareSum h hp z hz f L hf hh W T n) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (tendsto_const_nhds.mul hd).add (tendsto_const_nhds.mul hk)
  exact squeeze_zero (fun n => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (fun n => actualDyadicFiniteVariationSquareSum_bound h hp z hz f L hf hh W T n) hu

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
