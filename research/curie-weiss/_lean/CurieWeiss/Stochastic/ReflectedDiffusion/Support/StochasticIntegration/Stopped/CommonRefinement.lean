module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.DyadicSteps
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicCommonRefinement

/-! Actual raw stopped dyadic sums on their canonical common refinement.
Strict coarse stopping times are preserved on every fine subcell. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Classical
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
noncomputable section

private theorem actualStoppedDyadicSum_coarse_refinement (T : ℝ≥0) (n r : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ) (w : C(ℝ≥0, ℝ)) :
    (∑ i : Fin (2^n*2^r),
      strictStoppedValue (dyadicProductCoarseTime T n r i).val (τ w)
        (h (dyadicProductCoarseTime T n r i)
          (fun q : Iic (dyadicProductCoarseTime T n r i).val => w q.val)) *
        (w ((dyadicProductFineTime T n r i).val + dyadicStepWidth T (n+r)) -
          w (dyadicProductFineTime T n r i).val)) = actualStoppedDyadicSum T n τ h w := by
  have he := actual_dyadic_block_refinement T n r
    (fun i w => strictStoppedValue (dyadicLeft T n i).val (τ w)
      (h (dyadicLeft T n i) (fun q : Iic (dyadicLeft T n i).val => w q.val))) w
  change (∑ i : Fin (2^n*2^r),
    strictStoppedValue (dyadicLeft T n (finProdFinEquiv.symm i).1).val (τ w)
      (h (dyadicLeft T n (finProdFinEquiv.symm i).1)
        (fun q : Iic (dyadicLeft T n (finProdFinEquiv.symm i).1).val => w q.val)) *
      (w ((i.val : ℝ≥0)*dyadicStepWidth T (n+r) + dyadicStepWidth T (n+r)) -
        w ((i.val : ℝ≥0)*dyadicStepWidth T (n+r)))) = _
  convert he using 1
  · apply Finset.sum_congr rfl
    intro i _
    have ht : (i.val : ℝ≥0)*dyadicStepWidth T (n+r) + dyadicStepWidth T (n+r) =
        ((i.val+1 : ℕ) : ℝ≥0)*dyadicStepWidth T (n+r) := by
      push_cast
      ring
    rw [ht]
  · rfl

private theorem actualStoppedDyadicSum_fine_reindex (T : ℝ≥0) (n r : ℕ)
    (τ : C(ℝ≥0, ℝ) → ℝ≥0∞)
    (h : (t : Icc 0 T) → (Iic t.val → ℝ) → ℝ) (w : C(ℝ≥0, ℝ)) :
    (∑ i : Fin (2^n*2^r),
      strictStoppedValue (dyadicProductFineTime T n r i).val (τ w)
        (h (dyadicProductFineTime T n r i)
          (fun q : Iic (dyadicProductFineTime T n r i).val => w q.val)) *
        (w ((dyadicProductFineTime T n r i).val + dyadicStepWidth T (n+r)) -
          w (dyadicProductFineTime T n r i).val)) = actualStoppedDyadicSum T (n+r) τ h w := by
  unfold actualStoppedDyadicSum actualStoppedFiniteSum
  apply Fintype.sum_equiv (finCongr (pow_add 2 n r).symm)
  intro i
  rfl

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
