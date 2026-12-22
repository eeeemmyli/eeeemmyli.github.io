module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.Realization.ActualBrownianWitness

/-! Source initial-zero property under the actual continuous Brownian law.
The approved coordinate and carrier are unchanged. These are genuine
full-measure support facts, not a new assumed or fallback realization. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actual_zero_start_measurable :
    MeasurableSet {w : C(ℝ≥0, ℝ) | w 0 = 0} :=
  measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const

private theorem actual_zero_start_ae :
    ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, w 0 = 0 :=
  actual_path_isBrownianReal.toIsPreBrownianReal.eval_zero_ae_eq_zero

private theorem actual_offset_driver_initial_ae (z : ℝ) :
    ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, z + w 0 = z := by
  filter_upwards [actual_zero_start_ae] with w hw
  rw [hw, add_zero]

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
