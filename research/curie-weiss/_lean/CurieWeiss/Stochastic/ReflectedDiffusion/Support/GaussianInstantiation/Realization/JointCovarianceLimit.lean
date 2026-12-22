module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.DyadicDensity
import Mathlib.Analysis.Complex.Trigonometric

/-! Private continuity of the complete joint min-covariance phase.
All cross terms are retained; no Gaussian-law premise or distribution
identification is used. Only the admitted dyadic floor-time limit enters. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.Realization
noncomputable section

private theorem joint_min_covariance_phase_tendsto {I : Type*} [Fintype I]
    (τ : I → ℝ≥0) (θ : I → ℝ) :
    Tendsto (fun n : ℕ => Complex.exp
      (-((∑ i : I, ∑ j : I, θ i * θ j *
        min (dyadicFloorTime (τ i) n : ℝ) (dyadicFloorTime (τ j) n : ℝ)) : ℂ) / 2))
      atTop (𝓝 (Complex.exp
        (-((∑ i : I, ∑ j : I, θ i * θ j * min (τ i : ℝ) (τ j : ℝ)) : ℂ) / 2))) := by
  have ht : Tendsto (fun n : ℕ => fun i : I => (dyadicFloorTime (τ i) n : ℝ))
      atTop (𝓝 (fun i : I => (τ i : ℝ))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hc : ContinuousAt (fun s : ℝ≥0 => (s : ℝ)) (τ i) :=
      continuous_subtype_val.continuousAt
    exact hc.tendsto.comp (dyadicFloorTime_tendsto (τ i))
  have hf : Continuous (fun t : I → ℝ => Complex.exp
      (-((∑ i : I, ∑ j : I, θ i * θ j * min (t i) (t j)) : ℂ) / 2)) := by
    fun_prop
  exact hf.continuousAt.tendsto.comp ht

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GaussianInstantiation.Realization
