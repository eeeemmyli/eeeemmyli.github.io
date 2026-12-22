module

public import CurieWeiss.Canonical.Interface
public import CurieWeiss.Dynamics
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeFirstHittingTimeMeasurable
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleLaw
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStateAtMeasurable
public import Mathlib.Topology.Order.Cadlag

import all CurieWeiss.Stochastic.CTMC.Support.ProcessTheory.LeftLimits

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section

theorem paths_cadlag (p : Parameters) (ω : Sample p) : IsCadlag (stateAt p ω) := by
  exact stateAt_cadlag p ω

end
end
end CurieWeiss.Stochastic.CTMC
