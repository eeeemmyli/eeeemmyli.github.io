module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.GenericStoppedContinuousAdaptation
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory CurieWeiss.Physical
open scoped NNReal ENNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
open CurieWeiss.Stochastic.SourceDiffusion
noncomputable section

                                                                         
                                                                          
private theorem generic_unstopped_source_random_clock_raw_adaptation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (p : Parameters) (v : SourceInitial) (W X R I : Ω → ContinuousPath)
    (hSol : IsUnstoppedSourceSolution p v μ F W X R I)
    (θ : Ω → ℝ≥0∞) (hθ : IsStoppingTime F θ) :
    ∀ t : ℝ≥0,
      Measurable[F t] (fun ω : Ω => X ω (boundedClock (θ ω) t)) ∧
      Measurable[F t] (fun ω : Ω => R ω (boundedClock (θ ω) t)) ∧
      Measurable[F t] (fun ω : Ω => I ω (boundedClock (θ ω) t)) := by
  intro t
  exact ⟨generic_continuous_stopped_evaluation_measurable F X hSol.adaptedX θ hθ t,
    generic_continuous_stopped_evaluation_measurable F R hSol.adaptedR θ hθ t,
    generic_continuous_stopped_evaluation_measurable F I hSol.adaptedI θ hθ t⟩

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch.GenericCells
