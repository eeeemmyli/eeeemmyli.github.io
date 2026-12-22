module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.RawProcessLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The actual RAW stopped Brownian finite sums converge in measure to the
already constructed unique terminal L2 integral. AE representatives are
transferred using the proved finite-sum characterization, not a new model. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private theorem actualRawStoppedDyadicSum_tendstoInMeasure (T : ℝ≥0)
    (τ : C(ℝ≥0,ℝ) → ℝ≥0∞) (hτ : IsStoppingTime actualBrownianNatural τ)
    (H : Icc 0 T → C(ℝ≥0,ℝ) → ℝ)
    (hHN : ∀ t,Measurable[actualBrownianNatural t.val] (H t))
    (hcont : ∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw,Continuous (fun t : Icc 0 T => H t W))
    (C : ℝ) (hC : 0≤C)
    (hbound : ∀ᵐ W : C(ℝ≥0,ℝ) ∂pathLaw,∀ t : Icc 0 T,|H t W|≤C) :
    TendstoInMeasure pathLaw (fun n => actualRawStoppedDyadicSum T n τ H) atTop
      (fun W : C(ℝ≥0,ℝ) => actualRawStoppedIntegralLp T τ hτ H hHN hcont C hC hbound W) := by
  letI : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
  have hL := (actualRawStoppedIntegralLp_characterization T τ hτ H hHN hcont C hC hbound).1
  have hM := tendstoInMeasure_of_tendsto_Lp hL
  exact hM.congr_left (fun n => actualRawStoppedDyadicStepLp_ae T n τ hτ H hHN C hbound)

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
