module

import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.SecondJumpProbability
import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.OneJumpIntegralComparison
import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.OneJumpExpectation

/-! Actual finite-state test semigroup quadratic remainder; no Markov assumption. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set CurieWeiss.Physical
open scoped NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section

private theorem actual_semigroup_one_jump_quadratic (p : Parameters) (start : State p)
    (f : State p → ℝ) (B : ℝ) (hB : ∀ i, |f i| ≤ B) (t : ℝ≥0) :
    |(∫ ω : Sample p, f (stateAt p ω t) ∂sampleLaw p start) -
      (f start * Real.exp (-(exitRate p start * (t:ℝ))) +
        (∫ j : State p, f j ∂embeddedKernel p start) *
          (1-Real.exp (-(exitRate p start * (t:ℝ)))))| ≤
      2*B*(p.N : ℝ)^2*(t:ℝ)^2 := by
  have hB0 : 0 ≤ B := (abs_nonneg (f start)).trans (hB start)
  have hNt : 0 ≤ (p.N : ℝ)*(t:ℝ) := mul_nonneg (Nat.cast_nonneg _) t.property
  have hp : (sampleLaw p start).real {ω : Sample p | clockSum p ω.val 2 ≤ (t:ℝ)} ≤
      ((p.N : ℝ)*(t:ℝ))*((p.N : ℝ)*(t:ℝ)) := by
    have h := ENNReal.toReal_mono (by finiteness)
      (second_jump_quadratic_bound p start (t:ℝ) t.property)
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hNt] using h
  have herr := one_jump_integral_remainder p start f B hB t
  rw [one_jump_expectation p start f B hB t] at herr
  calc
    _ ≤ 2*B*(sampleLaw p start).real {ω : Sample p | clockSum p ω.val 2 ≤ (t:ℝ)} := herr
    _ ≤ 2*B*(((p.N : ℝ)*(t:ℝ))*((p.N : ℝ)*(t:ℝ))) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num) hB0)
    _ = _ := by ring

end
end CurieWeiss.Stochastic.CTMC
