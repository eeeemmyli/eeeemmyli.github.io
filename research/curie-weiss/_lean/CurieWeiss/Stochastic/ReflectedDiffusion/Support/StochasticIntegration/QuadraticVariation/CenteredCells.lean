module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.QuadraticVariation.CenteredSquare

/-! Actual adapted centered-square cell products. The weighted cells are not
assumed independent. A whole-past coefficient is independent of the later
centered Brownian square, and all displayed integrals converge. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation GaussianInstantiation.Realization
noncomputable section

private theorem actual_qv_cell_integrable (s u : ℝ≥0)
    (h : (Iic s → ℝ) → ℝ) (hh : Measurable h)
    (hH : MemLp (fun w : C(ℝ≥0,ℝ) => h (fun r : Iic s => w r.val)) 2 pathLaw) :
    Integrable (fun w : C(ℝ≥0,ℝ) =>
      h (fun r : Iic s => w r.val)*((w (s+u)-w s)^2-(u:ℝ))) pathLaw := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  exact (actual_centered_square_past_indep s u h hh).integrable_mul
    (hH.integrable (by norm_num)) (actual_centered_square_integrable s u)

private theorem actual_qv_cell_mean (s u : ℝ≥0)
    (h : (Iic s → ℝ) → ℝ) (hh : Measurable h)
    (hH : MemLp (fun w : C(ℝ≥0,ℝ) => h (fun r : Iic s => w r.val)) 2 pathLaw) :
    (∫ w : C(ℝ≥0,ℝ), h (fun r : Iic s => w r.val)*
      ((w (s+u)-w s)^2-(u:ℝ)) ∂pathLaw)=0 := by
  rw [(actual_centered_square_past_indep s u h hh).integral_fun_mul_eq_mul_integral
    hH.aestronglyMeasurable (actual_centered_square_memLp_two s u).aestronglyMeasurable,
    actual_centered_square_mean,mul_zero]

private theorem actual_qv_cell_square_integrable (s u : ℝ≥0)
    (h : (Iic s → ℝ) → ℝ) (hh : Measurable h)
    (hH : MemLp (fun w : C(ℝ≥0,ℝ) => h (fun r : Iic s => w r.val)) 2 pathLaw) :
    Integrable (fun w : C(ℝ≥0,ℝ) =>
      (h (fun r : Iic s => w r.val)*((w (s+u)-w s)^2-(u:ℝ)))^2) pathLaw := by
  have hi := (actual_centered_square_past_indep s u h hh).comp
    (show Measurable (fun x : ℝ => x^2) by fun_prop)
    (show Measurable (fun x : ℝ => x^2) by fun_prop)
  have hc := hi.integrable_mul hH.integrable_sq
    (actual_centered_square_square_integrable s u)
  simpa only [Function.comp_def,Pi.mul_def,mul_pow] using hc

private theorem actual_qv_cell_memLp_two (s u : ℝ≥0)
    (h : (Iic s → ℝ) → ℝ) (hh : Measurable h)
    (hH : MemLp (fun w : C(ℝ≥0,ℝ) => h (fun r : Iic s => w r.val)) 2 pathLaw) :
    MemLp (fun w : C(ℝ≥0,ℝ) =>
      h (fun r : Iic s => w r.val)*((w (s+u)-w s)^2-(u:ℝ))) 2 pathLaw := by
  exact (memLp_two_iff_integrable_sq
    (hH.aestronglyMeasurable.mul (actual_centered_square_memLp_two s u).aestronglyMeasurable)).mpr
    (actual_qv_cell_square_integrable s u h hh hH)

private theorem actual_qv_cell_second_moment (s u : ℝ≥0)
    (h : (Iic s → ℝ) → ℝ) (hh : Measurable h)
    (hH : MemLp (fun w : C(ℝ≥0,ℝ) => h (fun r : Iic s => w r.val)) 2 pathLaw) :
    (∫ w : C(ℝ≥0,ℝ), (h (fun r : Iic s => w r.val)*
      ((w (s+u)-w s)^2-(u:ℝ)))^2 ∂pathLaw) =
      (∫ w : C(ℝ≥0,ℝ), ((w (s+u)-w s)^2-(u:ℝ))^2 ∂pathLaw)*
      (∫ w : C(ℝ≥0,ℝ), h (fun r : Iic s => w r.val)^2 ∂pathLaw) := by
  have hi := (actual_centered_square_past_indep s u h hh).comp
    (show Measurable (fun x : ℝ => x^2) by fun_prop)
    (show Measurable (fun x : ℝ => x^2) by fun_prop)
  have he := hi.integral_fun_mul_eq_mul_integral hH.integrable_sq.aestronglyMeasurable
    (actual_centered_square_square_integrable s u).aestronglyMeasurable
  simpa only [Function.comp_def,Pi.mul_def,←mul_pow,mul_comm] using he

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
