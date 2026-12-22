module

import all CurieWeiss.Stochastic.CTMC.Support.NumericWeights
import CurieWeiss.Stochastic.CTMC.Frozen.EmbeddedKernelIsMarkov
import CurieWeiss.Stochastic.CTMC.Frozen.EmbeddedKernelSingleton
import CurieWeiss.Stochastic.CTMC.Frozen.EmbeddedRatesRecovered
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Private exact finite-state generator algebra; not a physical Markov theorem. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set CurieWeiss.Physical
open scoped BigOperators
namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private theorem embedded_average_sum (p : Parameters) (i : State p) (f : State p → ℝ) :
    (∫ j : State p, f j ∂embeddedKernel p i) = ∑ j : State p, embeddedWeight p i j * f j := by
  classical
  have hf : Integrable f (embeddedKernel p i) := by
    simpa [IntegrableOn] using (IntegrableOn.finset
      (μ := embeddedKernel p i) (s := Finset.univ) (f := f))
  rw [integral_fintype hf]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Measure.real, embeddedKernel_singleton,
    ENNReal.toReal_ofReal (embeddedWeight_nonneg p i j), smul_eq_mul]

private theorem initial_generator_exact_rate_sum (p : Parameters) (i : State p) (f : State p → ℝ) :
    exitRate p i * ((∫ j : State p, f j ∂embeddedKernel p i)-f i) =
      ∑ j : State p,
        ((if j.val=i.val+1 then upwardRate p.N i.val (beta p) else 0) +
          (if i.val=j.val+1 then downwardRate p.N i.val (beta p) else 0)) * (f j-f i) := by
  classical
  rw [embedded_average_sum]
  have hcenter : (∑ j : State p, embeddedWeight p i j * (f j-f i)) =
      (∑ j : State p, embeddedWeight p i j * f j)-f i := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, embeddedWeight_sum, one_mul]
  rw [← hcenter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← mul_assoc, embedded_rates_recovered]

end
end CurieWeiss.Stochastic.CTMC
