module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicSteps
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exact decay of the mesh of the actual dyadic Brownian step sequence. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
noncomputable section

private theorem actual_dyadic_mesh_tendsto_zero (T : ℝ≥0) :
    Tendsto (fun n : ℕ => (dyadicStepWidth T n : ℝ)) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => ((1 : ℝ)/2)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hm := (tendsto_const_nhds (x := (T : ℝ))).mul hp
  have he : (fun n : ℕ => (dyadicStepWidth T n : ℝ)) =
      (fun n : ℕ => (T : ℝ)*((1 : ℝ)/2)^n) := by
    funext n
    simp [dyadicStepWidth, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_pow,
      div_eq_mul_inv, inv_pow]
  rw [he]
  simpa only [mul_zero] using hm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
