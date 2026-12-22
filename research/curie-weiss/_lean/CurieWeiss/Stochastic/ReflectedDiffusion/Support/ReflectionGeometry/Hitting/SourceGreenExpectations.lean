module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.SourceGreenStoppedIdentity
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.ReflectionGeometry.Hitting.BoundedExpectedClock

/-! Actual Green expectation bounds and finite first hitting-time moment.
The conditional bounded-clock criterion is discharged from the actual stopped
Green identity and physical nonnegativity, never assumed as source data. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory CurieWeiss.Physical
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open GreenBackward GaussianInstantiation.Realization
noncomputable section

private theorem paper_bounded_clock_integrable (p : Parameters) (i : Initial p) (T : ℝ≥0) :
    Integrable (fun W : C(ℝ≥0,ℝ) => (boundedStopClock (paperEqualityHit p i W) T:ℝ)) pathLaw := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  have hm : Measurable (fun W : C(ℝ≥0,ℝ) => boundedStopClock (paperEqualityHit p i W) T) :=
    (measurable_const.min (paperEqualityHit_measurable p i)).ennreal_toNNReal
  apply (integrable_const (T:ℝ)).mono' hm.coe_nnreal_real.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro W
  rw [Real.norm_eq_abs,abs_of_nonneg (boundedStopClock (paperEqualityHit p i W) T).coe_nonneg]
  exact_mod_cast boundedStopClock_le (paperEqualityHit p i W) T

private theorem paper_Green_stopped_expectation (p : Parameters) (i : Initial p) (T : ℝ≥0) :
    Integrable (fun W : C(ℝ≥0,ℝ) => actualGreenValue p (paperStoppedPhysicalMap p i W T)) pathLaw ∧
    (∫ W : C(ℝ≥0,ℝ),actualGreenValue p (paperStoppedPhysicalMap p i W T) ∂pathLaw)+
      (∫ W : C(ℝ≥0,ℝ),(boundedStopClock (paperEqualityHit p i W) T:ℝ) ∂pathLaw)=GD p i := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  obtain ⟨I,hI,hMean,hId⟩ := paper_Green_stopped_identity p i T
  have hc := paper_bounded_clock_integrable p i T
  have he : (fun W : C(ℝ≥0,ℝ) => actualGreenValue p (paperStoppedPhysicalMap p i W T)) =ᵐ[pathLaw]
      (fun W : C(ℝ≥0,ℝ) => GD p i+I W-(boundedStopClock (paperEqualityHit p i W) T:ℝ)) := by
    filter_upwards [hId] with W hW
    linarith
  have hG : Integrable (fun W : C(ℝ≥0,ℝ) => actualGreenValue p (paperStoppedPhysicalMap p i W T)) pathLaw :=
    (((integrable_const (GD p i)).add hI).sub hc).congr he.symm
  refine ⟨hG,?_⟩
  have hIntegral := integral_congr_ae hId
  rw [integral_add hG hc,integral_add (integrable_const (GD p i)) hI,hMean,add_zero] at hIntegral
  simpa using hIntegral

private theorem paper_bounded_clock_expectation_le (p : Parameters) (i : Initial p) (T : ℝ≥0) :
    (∫ W : C(ℝ≥0,ℝ),(boundedStopClock (paperEqualityHit p i W) T:ℝ) ∂pathLaw)≤GD p i := by
  obtain ⟨hG,hId⟩ := paper_Green_stopped_expectation p i T
  have hn : 0≤∫ W : C(ℝ≥0,ℝ),actualGreenValue p (paperStoppedPhysicalMap p i W T) ∂pathLaw :=
    integral_nonneg (fun W => actualGreenValue_nonneg_physical p _ (paperStoppedPhysicalMap_range p i W T))
  linarith

private theorem paper_first_hit_integrable (p : Parameters) (i : Initial p) :
    (∫⁻ W : C(ℝ≥0,ℝ),paperEqualityHit p i W ∂pathLaw)≤ENNReal.ofReal (GD p i) ∧
    (∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw,paperEqualityHit p i W≠∞) ∧
    Integrable (fun W : C(ℝ≥0,ℝ) => (paperEqualityHit p i W).toReal) pathLaw ∧
    (∫ W : C(ℝ≥0,ℝ),(paperEqualityHit p i W).toReal ∂pathLaw)≤GD p i := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  have hGD : 0≤GD p i := by
    rw [←actualGreenValue_eq_literal_GD]
    exact actualGreenValue_nonneg_physical p _ (paper_initial_mem p i)
  exact integrable_of_bounded_clock_expectations pathLaw (paperEqualityHit p i)
    (paperEqualityHit_measurable p i) (GD p i) hGD
    (fun n => paper_bounded_clock_expectation_le p i (n:ℝ≥0))

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
