module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.Dynamics
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeFirstHittingTimeMeasurable
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleLaw
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStateAtMeasurable
public import Mathlib.Topology.Order.Cadlag

import all CurieWeiss.Stochastic.CTMC.Support.HittingAnalysis.GreenIdentification

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section

theorem jump_mean_equals_GJ (p : Parameters) (i : Initial p) :
    (∫ ω : Sample p, (firstHittingTime p ω).toReal ∂sampleLaw p i.val) = GJ p i := by
  exact actual_jump_mean_eq_GJ p i

end
end
end CurieWeiss.Stochastic.CTMC
