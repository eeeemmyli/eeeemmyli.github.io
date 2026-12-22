module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicSteps
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.BlockTelescoping

/-! Exact dyadic endpoint bounds and telescoping, including zero horizons.
These use the same literal grid as the admitted actual stochastic sums. -/
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal BigOperators
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open StochasticIntegration
noncomputable section

private theorem actual_dyadic_clock_total (T : ℝ≥0) (n : ℕ) :
    ((2^n:ℕ):ℝ≥0)*dyadicStepWidth T n=T := by
  have hc : ((2^n:ℕ):ℝ≥0)=(2:ℝ≥0)^n := by norm_cast
  rw [hc]
  unfold dyadicStepWidth
  rw [mul_comm,div_mul_cancel₀ _ (dyadicStepWidth_nonzero_denominator n)]

private theorem actual_dyadic_right_endpoint_le (T : ℝ≥0) (n : ℕ) (i : Fin (2^n)) :
    (dyadicLeft T n i).val+dyadicStepWidth T n≤T := by
  have hi : ((i.val+1:ℕ):ℝ≥0)≤((2^n:ℕ):ℝ≥0) := by
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  change (i.val:ℝ≥0)*dyadicStepWidth T n+dyadicStepWidth T n≤T
  calc
    _ = ((i.val+1:ℕ):ℝ≥0)*dyadicStepWidth T n := by push_cast; ring
    _ ≤ ((2^n:ℕ):ℝ≥0)*dyadicStepWidth T n := mul_le_mul_of_nonneg_right hi zero_le
    _ = T := actual_dyadic_clock_total T n

private theorem actual_dyadic_continuous_increment_sum (T : ℝ≥0) (n : ℕ) (K : C(ℝ≥0,ℝ)) :
    (∑ i : Fin (2^n), (K ((dyadicLeft T n i).val + dyadicStepWidth T n) - K (dyadicLeft T n i).val)) =
      K T-K 0 := by
  have he (i : Fin (2^n)) :
      (dyadicLeft T n i).val+dyadicStepWidth T n=((i.val+1:ℕ):ℝ≥0)*dyadicStepWidth T n := by
    change (i.val:ℝ≥0)*dyadicStepWidth T n+dyadicStepWidth T n= _
    push_cast
    ring
  simp_rw [he]
  change (∑ i : Fin (2^n), (K (((i.val+1:ℕ):ℝ≥0)*dyadicStepWidth T n) -
    K ((i.val:ℝ≥0)*dyadicStepWidth T n))) = _
  let F : ℕ → ℝ := fun k => K (((k+1:ℕ):ℝ≥0)*dyadicStepWidth T n) - K ((k:ℝ≥0)*dyadicStepWidth T n)
  change (∑ i : Fin (2^n), F i.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  have H := actual_uniform_increment_telescoping K 0 (dyadicStepWidth T n) (2^n)
  simpa only [zero_add,actual_dyadic_clock_total] using H

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
