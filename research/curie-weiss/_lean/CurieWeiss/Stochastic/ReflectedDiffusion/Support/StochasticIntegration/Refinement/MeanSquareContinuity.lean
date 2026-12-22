module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.Realization.ActualBrownianWitness
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual mean-square continuity on a compact time interval. A common
full-measure bounded continuous-path event suffices; no uniform-in-sample
modulus is assumed. This is an integrand-domain infrastructure result,
not a hypothesis of Cauchy/convergence for a stochastic integral. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actual_bounded_integrand_joint_mean_square_continuous
    (T : ℝ≥0) (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ)
    (hH : ∀ t, Measurable (H t))
    (hcont : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, Continuous (fun t : Icc 0 T => H t w))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ w : C(ℝ≥0, ℝ) ∂pathLaw, ∀ t : Icc 0 T, |H t w| ≤ C) :
    Continuous (fun q : Icc 0 T × Icc 0 T =>
      ∫ w : C(ℝ≥0, ℝ), (H q.1 w - H q.2 w)^2 ∂pathLaw) := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  apply continuous_iff_continuousAt.mpr
  intro q
  change Tendsto _ (𝓝 q) _
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : C(ℝ≥0, ℝ) => 4*C^2)
  · exact Filter.Eventually.of_forall (fun p =>
      (((hH p.1).sub (hH p.2)).pow_const 2).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro p
    filter_upwards [hbound] with w hw
    have ha : |H p.1 w - H p.2 w| ≤ 2*C :=
      (abs_sub _ _).trans (by linarith [hw p.1, hw p.2])
    have hs := mul_self_le_mul_self (abs_nonneg (H p.1 w - H p.2 w)) ha
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (H p.1 w - H p.2 w)]
  · exact integrable_const (4*C^2)
  · filter_upwards [hcont] with w hw
    exact (((hw.comp continuous_fst).sub (hw.comp continuous_snd)).pow 2).continuousAt.tendsto

private theorem actual_bounded_integrand_mean_square_diagonal
    (T : ℝ≥0) (H : Icc 0 T → C(ℝ≥0, ℝ) → ℝ) (t : Icc 0 T) :
    (∫ w : C(ℝ≥0, ℝ), (H t w - H t w)^2 ∂pathLaw) = 0 := by
  simp

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
