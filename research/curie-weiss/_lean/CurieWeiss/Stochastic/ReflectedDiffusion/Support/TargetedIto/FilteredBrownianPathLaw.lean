module

import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.TargetedIto.FilteredIndependentIncrements
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.Realization.ActualBrownianWitness
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.GaussianInstantiation.JointLaws.ContinuousPathUniqueness

/-! Actual Wiener pushforward law from the approved primitive Brownian fields.
No pushforward-law premise is introduced; arbitrary sample spaces are retained. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion GaussianInstantiation.Realization
noncomputable section

private theorem filtered_brownian_path_law
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (W : Ω → ContinuousPath) (hW : IsFilteredBrownian μ F W) :
    μ.map W=pathLaw := by
  letI : IsProbabilityMeasure pathLaw := pathLaw_probability
  have hPre := filtered_brownian_isPreBrownianReal μ F W hW
  apply CurieWeiss.Stochastic.Brownian.JointLaws.continuous_path_law_unique_of_joint_fdd
  intro J
  have hRead : Measurable (fun w : ContinuousPath => fun t : J => w t.val) :=
    measurable_pi_lambda (fun t => ContinuousMap.measurable_eval t.val)
  rw [Measure.map_map hRead hW.measurable]
  exact (hPre.hasLaw J).map_eq.trans (actual_real_time_fdd J).symm

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
