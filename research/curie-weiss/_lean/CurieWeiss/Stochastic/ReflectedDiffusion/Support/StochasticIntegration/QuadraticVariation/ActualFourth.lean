module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.BrownianStep
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.FourthMoments

/-! Actual all-real-time Brownian fourth moments, a prerequisite for the
centered-square estimate in targeted additive Ito. No quadratic variation
limit or stochastic integral is assumed. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation GaussianInstantiation.Realization
noncomputable section

private theorem actual_real_increment_fourth_integrable (s u : ℝ≥0) :
    Integrable (fun w : C(ℝ≥0,ℝ) => ‖w (s+u)-w s‖^(4:ℕ)) pathLaw := by
  have hg : Integrable (fun x : ℝ => ‖x‖^(4:ℕ)) (gaussianReal 0 u) :=
    (memLp_id_gaussianReal' (4:ℝ≥0∞) (by norm_num)).integrable_norm_pow
      (show (4:ℕ) ≠ 0 by decide)
  exact (actual_increment_hasLaw s u).integrable_comp hg

private theorem actual_real_increment_fourth_moment (s u : ℝ≥0) :
    (∫ w : C(ℝ≥0,ℝ), ‖w (s+u)-w s‖^(4:ℕ) ∂pathLaw) =
      standardFourthConstant*(u:ℝ)^2 := by
  have hm : AEStronglyMeasurable (fun x : ℝ => ‖x‖^(4:ℕ)) (gaussianReal 0 u) :=
    (show Measurable (fun x : ℝ => ‖x‖^(4:ℕ)) by fun_prop).aestronglyMeasurable
  exact ((actual_increment_hasLaw s u).integral_comp hm).trans (gaussian_fourth_moment_scaling u)

private theorem actual_centered_square_integrable (s u : ℝ≥0) :
    Integrable (fun w : C(ℝ≥0,ℝ) => (w (s+u)-w s)^2-(u:ℝ)) pathLaw := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  exact (actual_increment_memLp_two s u).integrable_sq.sub (integrable_const _)

private theorem actual_centered_square_mean (s u : ℝ≥0) :
    (∫ w : C(ℝ≥0,ℝ), (w (s+u)-w s)^2-(u:ℝ) ∂pathLaw) = 0 := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  rw [integral_sub (actual_increment_memLp_two s u).integrable_sq (integrable_const _),
    actual_increment_second_moment]
  simp

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
