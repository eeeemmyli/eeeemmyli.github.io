module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.Realization.ActualBrownianWitness
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.L2Space

/-! Actual-law adapted single-cell identities. Coefficients are measurable
functions of the full deterministic observed past, with a genuine L2 domain.
No supplied Brownian law, stochastic integral, or Ito assertion is assumed. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actual_increment_hasLaw (s u : ℝ≥0) :
    HasLaw (fun w : C(ℝ≥0, ℝ) => w (s + u) - w s)
      (gaussianReal 0 u) pathLaw := by
  exact (actual_path_isBrownianReal.toIsPreBrownianReal.shift s).hasLaw_eval u

private theorem actual_increment_memLp_two (s u : ℝ≥0) :
    MemLp (fun w : C(ℝ≥0, ℝ) => w (s + u) - w s) 2 pathLaw := by
  exact (actual_increment_hasLaw s u).hasGaussianLaw.memLp_two

private theorem actual_increment_mean (s u : ℝ≥0) :
    (∫ w : C(ℝ≥0, ℝ), w (s + u) - w s ∂pathLaw) = 0 := by
  exact (actual_path_isBrownianReal.toIsPreBrownianReal.shift s).integral_eval u

private theorem actual_increment_second_moment (s u : ℝ≥0) :
    (∫ w : C(ℝ≥0, ℝ), (w (s + u) - w s)^2 ∂pathLaw) = (u : ℝ) := by
  have hv := (actual_increment_hasLaw s u).variance_eq
  rw [variance_id_gaussianReal] at hv
  rw [variance_eq_integral (actual_increment_memLp_two s u).aemeasurable,
    actual_increment_mean s u] at hv
  simpa only [sub_zero] using hv

private theorem actual_past_increment_indep (s u : ℝ≥0)
    (h : (Set.Iic s → ℝ) → ℝ) (hh : Measurable h) :
    IndepFun (fun w : C(ℝ≥0, ℝ) => h (fun r : Set.Iic s => w r.val))
      (fun w : C(ℝ≥0, ℝ) => w (s + u) - w s) pathLaw := by
  have hi := actual_path_isBrownianReal.toIsPreBrownianReal.indepFun_shift s
  simpa only [Function.comp_def] using
    (hi.comp (measurable_pi_apply u) hh).symm

private theorem actual_cell_integrable (s u : ℝ≥0)
    (h : (Set.Iic s → ℝ) → ℝ) (hh : Measurable h)
    (hH : MemLp (fun w : C(ℝ≥0, ℝ) => h (fun r : Set.Iic s => w r.val)) 2 pathLaw) :
    Integrable (fun w : C(ℝ≥0, ℝ) =>
      h (fun r : Set.Iic s => w r.val) * (w (s + u) - w s)) pathLaw := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  exact (actual_past_increment_indep s u h hh).integrable_mul
    (hH.integrable (by norm_num))
    ((actual_increment_memLp_two s u).integrable (by norm_num))

private theorem actual_cell_mean (s u : ℝ≥0)
    (h : (Set.Iic s → ℝ) → ℝ) (hh : Measurable h)
    (hH : MemLp (fun w : C(ℝ≥0, ℝ) => h (fun r : Set.Iic s => w r.val)) 2 pathLaw) :
    (∫ w : C(ℝ≥0, ℝ),
      h (fun r : Set.Iic s => w r.val) * (w (s + u) - w s) ∂pathLaw) = 0 := by
  have hconv := actual_cell_integrable s u h hh hH
  rw [(actual_past_increment_indep s u h hh).integral_fun_mul_eq_mul_integral
    hH.aestronglyMeasurable (actual_increment_memLp_two s u).aestronglyMeasurable,
    actual_increment_mean s u, mul_zero]

private theorem actual_cell_square_integrable (s u : ℝ≥0)
    (h : (Set.Iic s → ℝ) → ℝ) (hh : Measurable h)
    (hH : MemLp (fun w : C(ℝ≥0, ℝ) => h (fun r : Set.Iic s => w r.val)) 2 pathLaw) :
    Integrable (fun w : C(ℝ≥0, ℝ) =>
      (h (fun r : Set.Iic s => w r.val) * (w (s + u) - w s))^2) pathLaw := by
  have hi := (actual_past_increment_indep s u h hh).comp
    (show Measurable (fun x : ℝ => x^2) by fun_prop)
    (show Measurable (fun x : ℝ => x^2) by fun_prop)
  have hc := hi.integrable_mul hH.integrable_sq
    (actual_increment_memLp_two s u).integrable_sq
  simpa only [Function.comp_def, Pi.mul_def, mul_pow] using hc

private theorem actual_cell_memLp_two (s u : ℝ≥0)
    (h : (Set.Iic s → ℝ) → ℝ) (hh : Measurable h)
    (hH : MemLp (fun w : C(ℝ≥0, ℝ) => h (fun r : Set.Iic s => w r.val)) 2 pathLaw) :
    MemLp (fun w : C(ℝ≥0, ℝ) =>
      h (fun r : Set.Iic s => w r.val) * (w (s + u) - w s)) 2 pathLaw := by
  exact (memLp_two_iff_integrable_sq
    (hH.aestronglyMeasurable.mul
      (actual_increment_memLp_two s u).aestronglyMeasurable)).mpr
        (actual_cell_square_integrable s u h hh hH)

private theorem actual_cell_isometry (s u : ℝ≥0)
    (h : (Set.Iic s → ℝ) → ℝ) (hh : Measurable h)
    (hH : MemLp (fun w : C(ℝ≥0, ℝ) => h (fun r : Set.Iic s => w r.val)) 2 pathLaw) :
    (∫ w : C(ℝ≥0, ℝ),
      (h (fun r : Set.Iic s => w r.val) * (w (s + u) - w s))^2 ∂pathLaw) =
      (u : ℝ) * ∫ w : C(ℝ≥0, ℝ), h (fun r : Set.Iic s => w r.val)^2 ∂pathLaw := by
  have hconv := actual_cell_square_integrable s u h hh hH
  have hi := (actual_past_increment_indep s u h hh).comp
    (show Measurable (fun x : ℝ => x^2) by fun_prop)
    (show Measurable (fun x : ℝ => x^2) by fun_prop)
  have he := hi.integral_fun_mul_eq_mul_integral
    hH.integrable_sq.aestronglyMeasurable
    (actual_increment_memLp_two s u).integrable_sq.aestronglyMeasurable
  simpa only [Function.comp_apply, ← mul_pow, actual_increment_second_moment,
    mul_comm] using he

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
