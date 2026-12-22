module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.BrownianStep

/-! Literal transport of an earlier observed-past coefficient to a later
observed-past carrier. Evaluation on every actual continuous sample is
preserved pointwise; no arbitrary measurable extension is chosen. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
open GaussianInstantiation.Realization
noncomputable section

private def transportedPastCoefficient (a b : ℝ≥0) (hab : a ≤ b)
    (h : (Iic a → ℝ) → ℝ) : (Iic b → ℝ) → ℝ :=
  fun z => h (fun r : Iic a => z ⟨r.val, le_trans r.property hab⟩)

private theorem transportedPastCoefficient_measurable (a b : ℝ≥0) (hab : a ≤ b)
    (h : (Iic a → ℝ) → ℝ) (hh : Measurable h) :
    Measurable (transportedPastCoefficient a b hab h) := by
  apply hh.comp
  exact Measurable.of_eval (fun r : Iic a =>
    measurable_pi_apply (⟨r.val, le_trans r.property hab⟩ : Iic b))

private theorem transportedPastCoefficient_actual_eval (a b : ℝ≥0) (hab : a ≤ b)
    (h : (Iic a → ℝ) → ℝ) (w : C(ℝ≥0, ℝ)) :
    transportedPastCoefficient a b hab h (fun r : Iic b => w r.val) =
      h (fun r : Iic a => w r.val) := rfl

private theorem transportedPastCoefficient_actual_memLp (a b : ℝ≥0) (hab : a ≤ b)
    (h : (Iic a → ℝ) → ℝ)
    (hH : MemLp (fun w : C(ℝ≥0, ℝ) => h (fun r : Iic a => w r.val)) 2 pathLaw) :
    MemLp (fun w : C(ℝ≥0, ℝ) =>
      transportedPastCoefficient a b hab h (fun r : Iic b => w r.val)) 2 pathLaw :=
  hH

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.StochasticIntegration
