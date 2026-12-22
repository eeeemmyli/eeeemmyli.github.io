module

import all CurieWeiss.Stochastic.SourceDiffusion.Interface
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.BrownianStep
import all CurieWeiss.Stochastic.ReflectedDiffusion.Support.StochasticIntegration.Stopped.RawCoefficient

/-! Nonvacuity of the approved primitive Brownian driver class under the
ACTUAL constructed continuous Wiener law and full raw natural filtration.
No new measure, marginal-law or past-independence hypothesis is assumed. -/
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace CurieWeiss.Stochastic.ReflectedDiffusionResearch
open CurieWeiss.Stochastic.SourceDiffusion GaussianInstantiation.Realization StochasticIntegration
noncomputable section

private theorem actual_filtered_brownian :
    IsFilteredBrownian pathLaw actualBrownianNatural (fun w : ContinuousPath => w) := by
  refine {
    measurable := measurable_id
    adapted := ?_
    initial := actual_path_isBrownianReal.toIsPreBrownianReal.eval_zero_ae_eq_zero
    gaussianIncrement := ?_
    incrementIndependent := ?_ }
  · intro t
    exact actualBrownianNatural_observation t t le_rfl
  · intro s t hst
    have he : s+(t-s)=t := add_tsub_cancel_of_le hst
    simpa only [he] using (actual_increment_hasLaw s (t-s)).map_eq
  · intro s t hst
    rw [actualBrownianNatural_eq_comap]
    have hi := actual_path_isBrownianReal.toIsPreBrownianReal.indepFun_shift s
    have hj := (hi.comp (measurable_pi_apply (t-s)) measurable_id).symm
    have he : s+(t-s)=t := add_tsub_cancel_of_le hst
    simpa only [Function.comp_def,id_eq,he] using (IndepFun_iff_Indep _ _ pathLaw).mp hj

end
end CurieWeiss.Stochastic.ReflectedDiffusionResearch
