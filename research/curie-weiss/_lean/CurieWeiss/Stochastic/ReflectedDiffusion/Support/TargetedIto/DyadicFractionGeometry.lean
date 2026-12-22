module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.DyadicTime
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Refinement.DyadicMeshLimit
set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open StochasticIntegration
noncomputable section

private theorem generic_dyadic_fraction_width (T : ℝ≥0) (k r n : ℕ) :
    dyadicStepWidth ((k:ℝ≥0)*dyadicStepWidth T r) n=(k:ℝ≥0)*dyadicStepWidth T (n+r) := by
  unfold dyadicStepWidth
  rw [pow_add]
  field_simp [dyadicStepWidth_nonzero_denominator] <;> ring

private theorem generic_dyadic_fraction_total (T : ℝ≥0) (k r n : ℕ) :
    ((2^n*k:ℕ):ℝ≥0)*dyadicStepWidth T (n+r)=(k:ℝ≥0)*dyadicStepWidth T r := by
  unfold dyadicStepWidth
  rw [pow_add]
  push_cast
  field_simp [dyadicStepWidth_nonzero_denominator] <;> ring

private theorem generic_dyadic_fraction_index_bound (k r n : ℕ) (hk : k≤2^r) :
    2^n*k≤2^(n+r) := by
  rw [pow_add]
  exact Nat.mul_le_mul_left (2^n) hk

private theorem generic_dyadic_fraction_le (T : ℝ≥0) (k r : ℕ) (hk : k≤2^r) :
    (k:ℝ≥0)*dyadicStepWidth T r≤T := by
  have hc : (k:ℝ≥0)≤((2^r:ℕ):ℝ≥0) := by exact_mod_cast hk
  calc
    _ ≤ ((2^r:ℕ):ℝ≥0)*dyadicStepWidth T r := mul_le_mul_of_nonneg_right hc zero_le
    _ = T := actual_dyadic_clock_total T r

private theorem generic_dyadic_fraction_coarse_mesh_tendsto_zero (T : ℝ≥0) (k r : ℕ) :
    Tendsto (fun n : ℕ => ((k:ℝ≥0)*dyadicStepWidth T (n+r):ℝ)) atTop (𝓝 0) := by
  have he : (fun n : ℕ => ((k:ℝ≥0)*dyadicStepWidth T (n+r):ℝ))=
      (fun n : ℕ => (dyadicStepWidth ((k:ℝ≥0)*dyadicStepWidth T r) n:ℝ)) := by
    funext n
    rw [generic_dyadic_fraction_width]
    simp only [NNReal.coe_mul]
  rw [he]
  exact actual_dyadic_mesh_tendsto_zero _

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
