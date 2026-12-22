module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.Dynamics
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeFirstHittingTimeMeasurable
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleLaw
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStateAtMeasurable
public import Mathlib.Topology.Order.Cadlag

import all CurieWeiss.Stochastic.CTMC.Support.HittingAnalysis.Integrability

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section

theorem hitting_time_finite_and_integrable (p : Parameters) (start : State p) :
    (∀ᵐ ω ∂sampleLaw p start, firstHittingTime p ω < ∞) ∧
      (∫⁻ ω : Sample p, firstHittingTime p ω ∂sampleLaw p start) < ∞ ∧
      Integrable (fun ω : Sample p => (firstHittingTime p ω).toReal) (sampleLaw p start) := by
  exact ⟨firstHittingTime_finite_ae p start,
    firstHittingTime_has_finite_mean p start,
    firstHittingTime_toReal_integrable p start⟩

end
end
end CurieWeiss.Stochastic.CTMC
