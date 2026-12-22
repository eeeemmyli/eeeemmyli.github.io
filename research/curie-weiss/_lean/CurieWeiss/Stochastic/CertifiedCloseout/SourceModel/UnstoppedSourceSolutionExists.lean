module

public import CurieWeiss.Stochastic.SourceDiffusion.Interface
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericUnstoppedExistence

set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.SourceDiffusion
noncomputable section
@[expose] public section

public theorem unstopped_source_solution_exists :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (p : Parameters) (v : SourceInitial)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (W : Ω → ContinuousPath),
  IsFilteredBrownian μ F W →
  ∃ X R I : Ω → ContinuousPath,IsUnstoppedSourceSolution p v μ F W X R I := by
  exact CurieWeiss.Stochastic.ReflectedDiffusionResearch.generic_unstopped_source_exists

end
end
end CurieWeiss.Stochastic.SourceDiffusion
