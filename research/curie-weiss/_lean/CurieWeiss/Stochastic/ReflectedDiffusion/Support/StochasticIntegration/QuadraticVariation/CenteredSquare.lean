module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.QuadraticVariation.ActualFourth

/-! Actual centered Brownian square cells: genuine integrability and quantitative
second-moment control. These are not a quadratic-variation limit theorem. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation GaussianInstantiation.Realization
noncomputable section

private theorem centered_square_pointwise_bound (x u : ℝ) :
    (x^2-u)^2 ≤ 2*‖x‖^(4:ℕ)+2*u^2 := by
  have he : ‖x‖^(4:ℕ)=x^4 := by
    rw [show (4:ℕ)=2*2 by norm_num, pow_mul, Real.norm_eq_abs, sq_abs]
    ring
  rw [he]
  nlinarith [sq_nonneg (x^2+u)]

private theorem actual_centered_square_square_integrable (s u : ℝ≥0) :
    Integrable (fun w : C(ℝ≥0,ℝ) => ((w (s+u)-w s)^2-(u:ℝ))^2) pathLaw := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  have hg : Integrable (fun w : C(ℝ≥0,ℝ) =>
      2*‖w (s+u)-w s‖^(4:ℕ)+2*(u:ℝ)^2) pathLaw :=
    ((actual_real_increment_fourth_integrable s u).const_mul 2).add (integrable_const _)
  apply hg.mono' (show AEStronglyMeasurable (fun w : C(ℝ≥0,ℝ) =>
      ((w (s+u)-w s)^2-(u:ℝ))^2) pathLaw from by fun_prop)
  exact ae_of_all _ fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact centered_square_pointwise_bound _ _

private theorem actual_centered_square_memLp_two (s u : ℝ≥0) :
    MemLp (fun w : C(ℝ≥0,ℝ) => (w (s+u)-w s)^2-(u:ℝ)) 2 pathLaw := by
  exact (memLp_two_iff_integrable_sq
    (show AEStronglyMeasurable (fun w : C(ℝ≥0,ℝ) =>
      (w (s+u)-w s)^2-(u:ℝ)) pathLaw from by fun_prop)).mpr
    (actual_centered_square_square_integrable s u)

private theorem actual_centered_square_moment_bound (s u : ℝ≥0) :
    (∫ w : C(ℝ≥0,ℝ), ((w (s+u)-w s)^2-(u:ℝ))^2 ∂pathLaw) ≤
      2*(standardFourthConstant+1)*(u:ℝ)^2 := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  have hf := (actual_real_increment_fourth_integrable s u).const_mul 2
  have hc : Integrable (fun _ : C(ℝ≥0,ℝ) => 2*(u:ℝ)^2) pathLaw := integrable_const _
  calc
    _ ≤ ∫ w : C(ℝ≥0,ℝ), 2*‖w (s+u)-w s‖^(4:ℕ)+2*(u:ℝ)^2 ∂pathLaw :=
      integral_mono (actual_centered_square_square_integrable s u) (hf.add hc)
        (fun w => centered_square_pointwise_bound _ _)
    _ = _ := by
      rw [integral_add hf hc, integral_const_mul, actual_real_increment_fourth_moment]
      simp only [integral_const, probReal_univ, one_smul]
      ring

private theorem actual_centered_square_past_indep (s u : ℝ≥0)
    (h : (Iic s → ℝ) → ℝ) (hh : Measurable h) :
    IndepFun (fun w : C(ℝ≥0,ℝ) => h (fun r : Iic s => w r.val))
      (fun w : C(ℝ≥0,ℝ) => (w (s+u)-w s)^2-(u:ℝ)) pathLaw := by
  simpa only [Function.comp_def, id_eq] using
    (actual_past_increment_indep s u h hh).comp measurable_id
      (show Measurable (fun x : ℝ => x^2-(u:ℝ)) by fun_prop)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
