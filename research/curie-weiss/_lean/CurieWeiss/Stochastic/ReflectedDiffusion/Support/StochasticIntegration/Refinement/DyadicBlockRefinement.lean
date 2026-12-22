module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicGeometry
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.FlatBlockRefinement

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
noncomputable section

private theorem actual_dyadic_block_refinement
    (T : ℝ≥0) (n r : ℕ) (A : Fin (2^n) → C(ℝ≥0, ℝ) → ℝ) (w : C(ℝ≥0, ℝ)) :
    (∑ a : Fin (2^n*2^r), A (finProdFinEquiv.symm a).1 w *
      (w (((a.val+1 : ℕ) : ℝ≥0)*dyadicStepWidth T (n+r)) -
        w ((a.val : ℝ≥0)*dyadicStepWidth T (n+r)))) =
    ∑ i : Fin (2^n), A i w *
      (w ((dyadicLeft T n i).val + dyadicStepWidth T n) - w (dyadicLeft T n i).val) := by
  rw [actual_flat_block_refinement]
  have hcast : ((2^r : ℕ) : ℝ≥0) = (2 : ℝ≥0)^r := by norm_cast
  rw [hcast, dyadic_width_refinement]
  apply Finset.sum_congr rfl
  intro i _
  have hi : ((i.val+1 : ℕ) : ℝ≥0)*dyadicStepWidth T n =
      (dyadicLeft T n i).val + dyadicStepWidth T n := by
    change ((i.val+1 : ℕ) : ℝ≥0)*dyadicStepWidth T n =
      (i.val : ℝ≥0)*dyadicStepWidth T n + dyadicStepWidth T n
    push_cast
    ring
  rw [hi]
  rfl

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
