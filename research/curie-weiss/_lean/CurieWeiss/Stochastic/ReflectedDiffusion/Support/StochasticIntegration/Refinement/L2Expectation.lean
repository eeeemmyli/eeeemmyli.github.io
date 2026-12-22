module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicSteps
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Genuine expectation continuity under the actual Brownian law. The
limit-mean lemma concerns any actual convergent dyadic sequence; it does
not assert convergence or define a stochastic integral. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actual_L2_integrable (Z : Lp ℝ 2 pathLaw) :
    Integrable (fun w : C(ℝ≥0, ℝ) => Z w) pathLaw := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  exact (Lp.memLp Z).integrable (by norm_num)

private theorem actual_L2_expectation_continuous :
    Continuous (fun Z : Lp ℝ 2 pathLaw => ∫ w : C(ℝ≥0, ℝ), Z w ∂pathLaw) := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  have hOne : MemLp (fun _ : C(ℝ≥0, ℝ) => (1 : ℝ)) 2 pathLaw := memLp_const 1
  let oneLp : Lp ℝ 2 pathLaw := hOne.toLp (fun _ : C(ℝ≥0, ℝ) => (1 : ℝ))
  have he (Z : Lp ℝ 2 pathLaw) :
      (∫ w : C(ℝ≥0, ℝ), Z w ∂pathLaw) = inner ℝ Z oneLp := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hOne.coeFn_toLp] with w hw
    change Z w = inner ℝ (Z w) (oneLp w)
    change Z w = inner ℝ (Z w) ((hOne.toLp (fun _ : C(ℝ≥0, ℝ) => (1 : ℝ))) w)
    rw [hw,Real.inner_apply,mul_one]
  have hfun : (fun Z : Lp ℝ 2 pathLaw => ∫ w : C(ℝ≥0, ℝ), Z w ∂pathLaw) =
      (fun Z : Lp ℝ 2 pathLaw => inner ℝ Z oneLp) := funext he
  rw [hfun]
  exact continuous_id.inner continuous_const

private theorem actual_dyadic_convergent_limit_mean_zero (T : ℝ≥0)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ)
    (hh : ∀ t, Measurable (h t))
    (hH : ∀ t, MemLp (fun w : C(ℝ≥0, ℝ) => h t (fun q : Iic t.val => w q.val)) 2 pathLaw)
    (Z : Lp ℝ 2 pathLaw)
    (hlim : Tendsto (fun n : ℕ => actualDyadicStepLp T n h hh hH) atTop (𝓝 Z)) :
    (∫ w : C(ℝ≥0, ℝ), Z w ∂pathLaw) = 0 := by
  have ht := actual_L2_expectation_continuous.continuousAt.tendsto.comp hlim
  have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
      (𝓝 (∫ w : C(ℝ≥0, ℝ), Z w ∂pathLaw)) := by
    simpa only [Function.comp_def,actualDyadicStepLp_mean] using ht
  exact tendsto_nhds_unique hz tendsto_const_nhds

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
