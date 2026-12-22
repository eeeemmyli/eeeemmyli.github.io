module

public import CurieWeiss.Stochastic.SourceDiffusion.Interface
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.StoppedSourcePathwiseUniqueness

set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter CurieWeiss.Physical
open scoped NNReal ENNReal Topology BigOperators
namespace CurieWeiss.Stochastic.SourceDiffusion
noncomputable section
@[expose] public section

public theorem stopped_source_solution_pathwise_unique :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (p : Parameters) (v : SourceInitial)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (W : Ω → ContinuousPath),
  IsFilteredBrownian μ F W →
  ∀ X R I Y S J : Ω → ContinuousPath,
  IsStoppedSourceSolution p v μ F W X R I → IsStoppedSourceSolution p v μ F W Y S J →
  X=ᵐ[μ]Y ∧ R=ᵐ[μ]S ∧ I=ᵐ[μ]J := by
  exact CurieWeiss.Stochastic.ReflectedDiffusionResearch.generic_stopped_source_pathwise_unique_exact_type

end
end
end CurieWeiss.Stochastic.SourceDiffusion
