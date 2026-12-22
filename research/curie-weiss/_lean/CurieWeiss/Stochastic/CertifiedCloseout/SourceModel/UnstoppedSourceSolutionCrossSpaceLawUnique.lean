module

public import CurieWeiss.Stochastic.SourceDiffusion.Interface
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.UnstoppedSourceCrossSpaceLawUniqueness

set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.SourceDiffusion
noncomputable section
@[expose] public section

public theorem unstopped_source_solution_cross_space_law_unique :
  ∀ {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (p : Parameters) (v : SourceInitial)
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    (F₁ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₁))
    (F₂ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₂))
    (W₁ X₁ R₁ I₁ : Ω₁ → ContinuousPath) (W₂ X₂ R₂ I₂ : Ω₂ → ContinuousPath),
  IsFilteredBrownian μ₁ F₁ W₁ → IsFilteredBrownian μ₂ F₂ W₂ →
  IsUnstoppedSourceSolution p v μ₁ F₁ W₁ X₁ R₁ I₁ →
  IsUnstoppedSourceSolution p v μ₂ F₂ W₂ X₂ R₂ I₂ → μ₁.map X₁=μ₂.map X₂ := by
  exact CurieWeiss.Stochastic.ReflectedDiffusionResearch.generic_unstopped_source_cross_space_law_unique_exact_type

end
end
end CurieWeiss.Stochastic.SourceDiffusion
