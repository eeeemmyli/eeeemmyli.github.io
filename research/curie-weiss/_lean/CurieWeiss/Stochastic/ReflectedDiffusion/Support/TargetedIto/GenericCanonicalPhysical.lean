module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.SourceTransportHelpers
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.SourceGeometry

/-! Actual physical stopped functional for all initial values v in [-1,0].
Auxiliary ODE parameters remain explicit here and are to be produced INSIDE
source existence. The inverse is the original source inverse, never a cap. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti
noncomputable section

private def genericCanonicalPhysical (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W : ContinuousPath) : ContinuousPath :=
  ⟨fun t => inverseChart p (canonicalStoppedPath h hp (lampertiChart p v.val)
      (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh (lampertiChart p 0) W t),
    (inverseChart_continuous p).comp (canonicalStoppedPath h hp (lampertiChart p v.val)
      (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh (lampertiChart p 0) W).continuous⟩

private theorem genericCanonicalPhysical_range (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W : ContinuousPath) (t : ℝ≥0) :
    genericCanonicalPhysical p v h hp L hf hh W t∈Icc (-1:ℝ) 0 := by
  apply paper_inverse_stopped_range
  exact ⟨canonicalStoppedPath_barrier h hp _ _ _ L hf hh _ W t,
    canonicalStoppedPath_upper h hp _ _ _ L hf hh _ (generic_source_initial_chart_bounds p v).2 W t⟩

private theorem genericCanonicalPhysical_initial (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W : ContinuousPath) : genericCanonicalPhysical p v h hp L hf hh W 0=v.val := by
  change inverseChart p (canonicalStoppedPath h hp _ _ _ L hf hh _ W 0)=_
  rw [canonicalStoppedPath_initial,inverseChart_chart]

private theorem genericCanonicalPhysical_measurable (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) :
    Measurable (genericCanonicalPhysical p v h hp L hf hh) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (inverseChart_continuous p).measurable.comp
    ((ContinuousMap.measurable_eval t).comp (canonicalStoppedPath_measurable h hp _ _ _ L hf hh _
      (generic_source_initial_chart_bounds p v).2))

private theorem genericCanonicalPhysical_adapted
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W)
    (p : Parameters) (v : SourceInitial) (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) (t : ℝ≥0) :
    Measurable[F t] (fun ω : Ω => genericCanonicalPhysical p v h hp L hf hh (W ω) t) := by
  exact (inverseChart_continuous p).measurable.comp
    (generic_canonical_stopped_response_adapted μ F W hW h hp _
      (generic_source_initial_chart_bounds p v).1 _ L hf hh _
      (generic_source_initial_chart_bounds p v).2 t)

private theorem genericCanonicalPhysical_after (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (W : ContinuousPath) (t : ℝ≥0)
    (ht : canonicalEqualityHit h hp (lampertiChart p v.val)
      (generic_source_initial_chart_bounds p v).1 (transformedDriftMap p) L hf hh
      (lampertiChart p 0) W≤(t:ℝ≥0∞)) :
    genericCanonicalPhysical p v h hp L hf hh W t=0 := by
  change inverseChart p (canonicalStoppedPath h hp _ _ _ L hf hh _ W t)=0
  rw [canonicalStoppedPath_after h hp _ _ _ L hf hh _ W t ht,inverseChart_chart]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
