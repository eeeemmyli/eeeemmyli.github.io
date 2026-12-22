module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.PrefixMeasurability
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.GlobalPatching.GlobalUniqueness
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.InitialSupport

set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private def canonicalDriver (z : ℝ) (hz : -1≤z) (W : C(ℝ≥0,ℝ)) : AdmissibleDriver :=
  ⟨⟨fun t => z+(W t-W 0),by fun_prop⟩,by
    change -1≤z+(W 0-W 0)
    simpa only [sub_self,add_zero] using hz⟩

private theorem canonicalDriver_initial (z : ℝ) (hz : -1≤z) (W : C(ℝ≥0,ℝ)) :
    (canonicalDriver z hz W).val 0=z := by
  change z+(W 0-W 0)=z
  rw [sub_self,add_zero]

private theorem canonicalDriver_measurable (z : ℝ) (hz : -1≤z) :
    Measurable (canonicalDriver z hz) := by
  apply Measurable.subtype_mk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun W : C(ℝ≥0,ℝ) => z+(W t-W 0))
  exact measurable_const.add ((ContinuousMap.measurable_eval t).sub
    (ContinuousMap.measurable_eval 0))

private theorem canonicalDriver_brownian_agreement (z : ℝ) (hz : -1≤z) :
    ∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw, ∀ t : ℝ≥0,
      (canonicalDriver z hz W).val t=z+W t := by
  filter_upwards [actual_zero_start_ae] with W hW
  intro t
  change z+(W t-W 0)=z+W t
  rw [hW,sub_zero]

private def canonicalResponseMap (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) :
    C(ℝ≥0,ℝ) → C(ℝ≥0,ℝ) :=
  fun W => globalCurveMap h hp f L hf hh (canonicalDriver z hz W)

private theorem canonicalResponseMap_measurable (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1) :
    Measurable (canonicalResponseMap h hp z hz f L hf hh) :=
  (globalCurveMap_measurable h hp f L hf hh).comp (canonicalDriver_measurable z hz)

private theorem canonicalResponseMap_causal (h : ℝ≥0) (hp : 0<h) (z : ℝ) (hz : -1≤z)
    (f : C(ℝ,ℝ)) (L : ℝ≥0) (hf : LipschitzWith L f) (hh : 2*(L*h)<1)
    (W V : C(ℝ≥0,ℝ)) (T : ℝ≥0) (hWV : ∀ r≤T,W r=V r) :
    driverRestriction T (canonicalResponseMap h hp z hz f L hf hh W)=
      driverRestriction T (canonicalResponseMap h hp z hz f L hf hh V) := by
  apply globalReflectedCurve_prefix_causality h hp
    (canonicalDriver z hz W).val (canonicalDriver z hz V).val
    (canonicalDriver z hz W).property (canonicalDriver z hz V).property f L hf hh T
  intro r hr
  change z+(W r-W 0)=z+(V r-V 0)
  rw [hWV r hr,hWV 0 zero_le]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
