module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicSteps
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
noncomputable section

private theorem dyadic_width_refinement (T : ℝ≥0) (n r : ℕ) :
    (2 : ℝ≥0)^r * dyadicStepWidth T (n+r) = dyadicStepWidth T n := by
  unfold dyadicStepWidth
  rw [pow_add]
  field_simp [dyadicStepWidth_nonzero_denominator] <;> ring

private def dyadicRefinedIndex (n r : ℕ) (i : Fin (2^n)) (j : Fin (2^r)) : Fin (2^(n+r)) :=
  Fin.cast (pow_add 2 n r).symm (finProdFinEquiv (i,j))

private theorem dyadicRefinedIndex_val (n r : ℕ) (i : Fin (2^n)) (j : Fin (2^r)) :
    (dyadicRefinedIndex n r i j).val = j.val + 2^r*i.val := rfl

private theorem dyadic_refined_left (T : ℝ≥0) (n r : ℕ)
    (i : Fin (2^n)) (j : Fin (2^r)) :
    (dyadicLeft T (n+r) (dyadicRefinedIndex n r i j)).val =
      (dyadicLeft T n i).val + (j.val : ℝ≥0)*dyadicStepWidth T (n+r) := by
  change ((j.val + 2^r*i.val : ℕ) : ℝ≥0)*dyadicStepWidth T (n+r) =
    (i.val : ℝ≥0)*dyadicStepWidth T n + (j.val : ℝ≥0)*dyadicStepWidth T (n+r)
  rw [← dyadic_width_refinement T n r]
  push_cast
  ring

private theorem dyadic_refined_left_order (T : ℝ≥0) (n r : ℕ)
    (i : Fin (2^n)) (j : Fin (2^r)) :
    (dyadicLeft T n i).val ≤ (dyadicLeft T (n+r) (dyadicRefinedIndex n r i j)).val := by
  rw [dyadic_refined_left]
  exact le_add_of_nonneg_right zero_le

private theorem dyadic_refined_left_gap (T : ℝ≥0) (n r : ℕ)
    (i : Fin (2^n)) (j : Fin (2^r)) :
    (dyadicLeft T (n+r) (dyadicRefinedIndex n r i j)).val ≤
      (dyadicLeft T n i).val + dyadicStepWidth T n := by
  have hj : (j.val : ℝ≥0) ≤ (2 : ℝ≥0)^r := by
    exact_mod_cast (Nat.le_of_lt j.isLt)
  rw [dyadic_refined_left, ← dyadic_width_refinement T n r]
  exact add_le_add (le_refl ((dyadicLeft T n i).val)) (mul_le_mul_of_nonneg_right hj zero_le)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
