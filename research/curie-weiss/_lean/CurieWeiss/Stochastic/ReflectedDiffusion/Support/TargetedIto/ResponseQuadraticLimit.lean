module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.ResponseQuadraticAlgebra

/-! Actual response quadratic variation from actual Brownian variation and
proved pathwise drift/regulator variation. The conditional subsequence helper
is discharged in both actual in-measure producers by the true Brownian theorem.
No independence of Brownian/FV increments or EK moment is assumed. -/
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped NNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private theorem actualCross_tendsto_of_noise_subsequence
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W : C(ℝ≥0,ℝ)) (T : ℝ≥0) (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop)
    (hnoise : Tendsto (fun n => actualDyadicNoiseSquareSum T (ns n) W) atTop (𝓝 (T:ℝ))) :
    Tendsto (fun n => actualDyadicNoiseVariationCross h hp z hz f L hf hh W T (ns n)) atTop (𝓝 0) := by
  have ha := (actualDyadicFiniteVariationSquareSum_tendsto_zero h hp z hz f L hf hh W T).comp hns
  have hm : Tendsto (fun n => actualDyadicNoiseSquareSum T (ns n) W*
      actualDyadicFiniteVariationSquareSum h hp z hz f L hf hh W T (ns n)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using hnoise.mul ha
  have hs : Tendsto (fun n => (actualDyadicNoiseVariationCross h hp z hz f L hf hh W T (ns n))^2)
      atTop (𝓝 0) := squeeze_zero (fun _ => sq_nonneg _)
    (fun n => actualDyadicNoiseVariationCross_square_bound h hp z hz f L hf hh W T (ns n)) hm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hs.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
  rw [Real.dist_eq,sub_zero]
  nlinarith [sq_abs (actualDyadicNoiseVariationCross h hp z hz f L hf hh W T (ns n)),
    abs_nonneg (actualDyadicNoiseVariationCross h hp z hz f L hf hh W T (ns n))]

private theorem actualDyadicNoiseVariationCross_tendstoInMeasure
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (T : ℝ≥0) :
    TendstoInMeasure pathLaw (fun n W => actualDyadicNoiseVariationCross h hp z hz f L hf hh W T n)
      atTop (fun _ => (0:ℝ)) := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (actualDyadicNoiseVariationCross_measurable h hp z hz f L hf hh T n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨ms,hms,hae⟩ := ((actualDyadicNoiseSquareSum_tendstoInMeasure T).comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hms,?_⟩
  filter_upwards [hae] with W hW
  exact actualCross_tendsto_of_noise_subsequence h hp z hz f L hf hh W T
    (fun n => ns (ms n)) (hns.tendsto_atTop.comp hms.tendsto_atTop) hW

private theorem actualDyadicResponseSquareSum_tendstoInMeasure
    (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) (T : ℝ≥0) :
    TendstoInMeasure pathLaw (fun n W => actualDyadicResponseSquareSum h hp z hz f L hf hh W T n)
      atTop (fun _ => (T:ℝ)) := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (actualDyadicResponseSquareSum_measurable h hp z hz f L hf hh T n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨ms,hms,hae⟩ := ((actualDyadicNoiseSquareSum_tendstoInMeasure T).comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hms,?_⟩
  filter_upwards [hae] with W hW
  have hidx := hns.tendsto_atTop.comp hms.tendsto_atTop
  have hc := actualCross_tendsto_of_noise_subsequence h hp z hz f L hf hh W T (fun n => ns (ms n)) hidx hW
  have ha := (actualDyadicFiniteVariationSquareSum_tendsto_zero h hp z hz f L hf hh W T).comp hidx
  have he : (fun n => actualDyadicResponseSquareSum h hp z hz f L hf hh W T (ns (ms n)))=
      (fun n => actualDyadicNoiseSquareSum T (ns (ms n)) W+
        2*actualDyadicNoiseVariationCross h hp z hz f L hf hh W T (ns (ms n))+
        actualDyadicFiniteVariationSquareSum h hp z hz f L hf hh W T (ns (ms n))) := by
    funext n
    exact actualDyadicResponseSquareSum_decomposition h hp z hz f L hf hh W T (ns (ms n))
  rw [he]
  simpa only [mul_zero,add_zero,Function.comp_def] using (hW.add (tendsto_const_nhds.mul hc)).add ha

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
