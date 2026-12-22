module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.FiniteVariation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.NoiseQuadraticVariation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Actual canonical response quadratic algebra and measurable finite sums.
The Brownian/FV cross bound is finite Cauchy-Schwarz, not an independence
assumption. No response quadratic-variation limit is supplied as a premise. -/
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private def actualDyadicResponseSquareSum (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i : Fin (2^n), (canonicalResponseMap h hp z hz f L hf hh W
    ((dyadicLeft T n i).val+dyadicStepWidth T n)-
    canonicalResponseMap h hp z hz f L hf hh W (dyadicLeft T n i).val)^2

private def actualDyadicNoiseVariationCross (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i : Fin (2^n), (W ((dyadicLeft T n i).val+dyadicStepWidth T n)-W (dyadicLeft T n i).val)*
    (canonicalFiniteVariation h hp z hz f L hf hh W ((dyadicLeft T n i).val+dyadicStepWidth T n)-
      canonicalFiniteVariation h hp z hz f L hf hh W (dyadicLeft T n i).val)

private theorem actualDyadicNoiseVariationCross_square_bound
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (n : ℕ) :
    (actualDyadicNoiseVariationCross h hp z hz f L hf hh W T n)^2≤
      actualDyadicNoiseSquareSum T n W*actualDyadicFiniteVariationSquareSum h hp z hz f L hf hh W T n := by
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin (2^n) => W ((dyadicLeft T n i).val+dyadicStepWidth T n)-W (dyadicLeft T n i).val)
    (fun i : Fin (2^n) => canonicalFiniteVariation h hp z hz f L hf hh W
      ((dyadicLeft T n i).val+dyadicStepWidth T n)-canonicalFiniteVariation h hp z hz f L hf hh W
        (dyadicLeft T n i).val)

private theorem actualDyadicResponseSquareSum_decomposition
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (n : ℕ) :
    actualDyadicResponseSquareSum h hp z hz f L hf hh W T n=
      actualDyadicNoiseSquareSum T n W+2*actualDyadicNoiseVariationCross h hp z hz f L hf hh W T n+
      actualDyadicFiniteVariationSquareSum h hp z hz f L hf hh W T n := by
  unfold actualDyadicResponseSquareSum actualDyadicNoiseSquareSum
    actualDyadicNoiseVariationCross actualDyadicFiniteVariationSquareSum
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [canonicalResponse_noise_decomposition,canonicalResponse_noise_decomposition]
  ring

private theorem canonicalFiniteVariation_eval_measurable
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (t : ℝ≥0) :
    Measurable (fun W : C(ℝ≥0,ℝ) => canonicalFiniteVariation h hp z hz f L hf hh W t) := by
  have he : (fun W : C(ℝ≥0,ℝ) => canonicalFiniteVariation h hp z hz f L hf hh W t)=
      (fun W => canonicalResponseMap h hp z hz f L hf hh W t-z-(W t-W 0)) := by
    funext W
    linarith [canonicalResponse_noise_decomposition h hp z hz f L hf hh W t]
  rw [he]
  exact (((ContinuousMap.measurable_eval t).comp
    (canonicalResponseMap_measurable h hp z hz f L hf hh)).sub_const z).sub
      ((ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval 0))

private theorem actualDyadicFiniteVariationSquareSum_measurable
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (T : ℝ≥0) (n : ℕ) :
    Measurable (fun W : C(ℝ≥0,ℝ) => actualDyadicFiniteVariationSquareSum h hp z hz f L hf hh W T n) := by
  unfold actualDyadicFiniteVariationSquareSum
  apply Finset.measurable_sum
  intro i _
  exact ((canonicalFiniteVariation_eval_measurable h hp z hz f L hf hh _).sub
    (canonicalFiniteVariation_eval_measurable h hp z hz f L hf hh _)).pow_const 2

private theorem actualDyadicNoiseVariationCross_measurable
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (T : ℝ≥0) (n : ℕ) :
    Measurable (fun W : C(ℝ≥0,ℝ) => actualDyadicNoiseVariationCross h hp z hz f L hf hh W T n) := by
  unfold actualDyadicNoiseVariationCross
  apply Finset.measurable_sum
  intro i _
  exact ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).mul
    ((canonicalFiniteVariation_eval_measurable h hp z hz f L hf hh _).sub
      (canonicalFiniteVariation_eval_measurable h hp z hz f L hf hh _))

private theorem actualDyadicResponseSquareSum_measurable
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (T : ℝ≥0) (n : ℕ) :
    Measurable (fun W : C(ℝ≥0,ℝ) => actualDyadicResponseSquareSum h hp z hz f L hf hh W T n) := by
  unfold actualDyadicResponseSquareSum
  apply Finset.measurable_sum
  intro i _
  exact (((ContinuousMap.measurable_eval _).comp (canonicalResponseMap_measurable h hp z hz f L hf hh)).sub
    ((ContinuousMap.measurable_eval _).comp (canonicalResponseMap_measurable h hp z hz f L hf hh))).pow_const 2

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
