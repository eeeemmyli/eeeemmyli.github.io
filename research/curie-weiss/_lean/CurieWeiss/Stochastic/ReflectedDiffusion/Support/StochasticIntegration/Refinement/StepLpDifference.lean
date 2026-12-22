module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.StepLp
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.Difference

/-! Exact L2-class difference cost for actual common-grid adapted sums.
No Cauchy condition is assumed. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private theorem actualStepLp_difference_norm_sq
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s u : ι → ℝ≥0) (horder : ∀ i j, i < j → s i + u i ≤ s j)
    (h g : (i : ι) → (Set.Iic (s i) → ℝ) → ℝ)
    (hh : ∀ i, Measurable (h i)) (hg : ∀ i, Measurable (g i))
    (hH : ∀ i, MemLp (fun w : C(ℝ≥0, ℝ) => h i (fun r : Set.Iic (s i) => w r.val)) 2 pathLaw)
    (hG : ∀ i, MemLp (fun w : C(ℝ≥0, ℝ) => g i (fun r : Set.Iic (s i) => w r.val)) 2 pathLaw) :
    ‖actualStepLp s u horder h hh hH - actualStepLp s u horder g hg hG‖^2 =
      ∑ i : ι, (u i : ℝ) * ∫ w : C(ℝ≥0, ℝ),
        (h i (fun r : Set.Iic (s i) => w r.val) - g i (fun r : Set.Iic (s i) => w r.val))^2 ∂pathLaw := by
  unfold actualStepLp
  rw [← MemLp.toLp_sub, actual_toLp_norm_sq]
  exact actual_common_grid_difference_isometry s u horder h g hh hg hH hG

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
