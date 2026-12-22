module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericResidualAdaptation
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericReflectionContact
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericPhysicalHit

/-! Actual canonical all-v approved stopped-source class, assembled only
from genuine geometry and the identified stochastic L2 integral. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion Lamperti GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private theorem genericCanonicalPhysical_public_sum_eq (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1)
    (T : ℝ≥0) (n : ℕ) (W : ContinuousPath) :
    stoppedNoiseSum p (genericCanonicalPhysical p v h hp L hf hh) (fun w => w) T n W=
      actualRawStoppedDyadicSum T n (genericCanonicalHit p v h hp L hf hh)
        (fun t V => Real.sqrt (2*CurieWeiss.exactAmplitude p.N (beta p)
          (genericCanonicalPhysical p v h hp L hf hh V t.val)/(p.N:ℝ))) W := by
  unfold stoppedNoiseSum actualRawStoppedDyadicSum
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [genericCanonicalPhysical_firstZeroHit]
  unfold extendedSigma
  rw [generic_physical_projection_agrees _ (genericCanonicalPhysical_range p v h hp L hf hh W _)]
  unfold strictStoppedValue
  simp only [dyadicLeft,dyadicStepWidth,genericCanonicalHit]
  split_ifs <;> simp_all <;> order

private theorem genericCanonicalSolution (p : Parameters) (v : SourceInitial)
    (h : ℝ≥0) (hp : 0<h) (L : ℝ≥0)
    (hf : LipschitzWith L (transformedDriftMap p)) (hh : 2*(L*h)<1) :
    IsStoppedSourceSolution p v pathLaw actualBrownianNatural (fun W : ContinuousPath => W)
      (genericCanonicalPhysical p v h hp L hf hh)
      (genericPhysicalCorrection p v h hp L hf hh)
      (genericSigmaResidual p v h hp L hf hh) := by
  refine {
    measurableX := genericCanonicalPhysical_measurable p v h hp L hf hh
    measurableR := genericPhysicalCorrection_measurable p v h hp L hf hh
    measurableI := genericSigmaResidual_measurable p v h hp L hf hh
    adaptedX := ?_
    adaptedR := genericPhysicalCorrection_measurable_natural p v h hp L hf hh
    adaptedI := genericSigmaResidual_measurable_natural p v h hp L hf hh
    initial := Filter.Eventually.of_forall (genericCanonicalPhysical_initial p v h hp L hf hh)
    regulatorInitial := Filter.Eventually.of_forall (genericPhysicalCorrection_initial p v h hp L hf hh)
    regulatorMonotone := Filter.Eventually.of_forall (genericPhysicalCorrection_monotone p v h hp L hf hh)
    regulatorContact := ?_
    physical := Filter.Eventually.of_forall (genericCanonicalPhysical_range p v h hp L hf hh)
    absorbed := ?_
    integralLimit := ?_
    equation := ?_ }
  · intro t
    exact (inverseChart_continuous p).measurable.comp
      (canonicalStoppedPath_measurable_natural h hp _ _ _ L hf hh _
        (generic_source_initial_chart_bounds p v).2 t)
  · apply Filter.Eventually.of_forall
    intro W s t hst hfree
    exact (genericPhysicalCorrection_contact p v h hp L hf hh W s t hst hfree).symm
  · apply Filter.Eventually.of_forall
    intro W t ht
    rw [genericCanonicalPhysical_firstZeroHit] at ht
    exact genericCanonicalPhysical_after p v h hp L hf hh W t ht
  · intro T
    obtain ⟨I,hInt,hMean,hEq,hLim⟩ := genericSigmaResidual_genuine_terminal p v h hp L hf hh T
    simpa only [genericCanonicalPhysical_public_sum_eq] using hLim
  · apply Filter.Eventually.of_forall
    intro W t
    have hc : boundedClock (firstZeroHit (genericCanonicalPhysical p v h hp L hf hh W)) t=
        boundedStopClock (genericCanonicalHit p v h hp L hf hh W) t := by
      rw [genericCanonicalPhysical_firstZeroHit]
      rfl
    rw [hc]
    have he (r : ℝ) : extendedDrift p (genericCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r))=
        CurieWeiss.exactDrift p.N (beta p) (genericCanonicalPhysical p v h hp L hf hh W (Real.toNNReal r)) :=
      (generic_source_coefficients_agree p _ (genericCanonicalPhysical_range p v h hp L hf hh W _)).1
    simp_rw [he]
    change genericCanonicalPhysical p v h hp L hf hh W t=v.val+
      genericPhysicalDriftPrimitive p v h hp L hf hh W (boundedStopClock (genericCanonicalHit p v h hp L hf hh W) t)+
      (genericCanonicalPhysical p v h hp L hf hh W t-v.val-
        genericPhysicalDriftPrimitive p v h hp L hf hh W (boundedStopClock (genericCanonicalHit p v h hp L hf hh W) t)-
        genericPhysicalCorrection p v h hp L hf hh W t)+genericPhysicalCorrection p v h hp L hf hh W t
    ring

private theorem generic_canonical_source_exists (p : Parameters) (v : SourceInitial) :
    ∃ X R I : ContinuousPath → ContinuousPath,
      IsStoppedSourceSolution p v pathLaw actualBrownianNatural (fun W : ContinuousPath => W) X R I := by
  obtain ⟨L,h,hp,hf,hh⟩ := paper_valid_auxiliary_exists p
  exact ⟨genericCanonicalPhysical p v h hp L hf hh,genericPhysicalCorrection p v h hp L hf hh,
    genericSigmaResidual p v h hp L hf hh,genericCanonicalSolution p v h hp L hf hh⟩

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
