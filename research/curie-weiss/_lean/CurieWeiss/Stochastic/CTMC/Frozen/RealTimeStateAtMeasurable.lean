module

public import CurieWeiss.Stochastic.CTMC.Frozen.DrivingLawProbability
public import CurieWeiss.Stochastic.CTMC.Frozen.SkeletonInitial
import all CurieWeiss.Stochastic.CTMC.Support.ClockGeometry
import all CurieWeiss.Stochastic.CTMC.Support.PhysicalClock
import all CurieWeiss.Stochastic.CTMC.Support.ClockCarrierFacts
import all CurieWeiss.StochasticResearch.InitialBoundary

public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeStateAt
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeClockIndexMeasurable

/-! Exact real-time path-model commands for author review only; not admitted. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section

theorem stateAt_measurable (p : Parameters) (t : ℝ≥0) :
    Measurable (fun ω : Sample p => stateAt p ω t) := by
  have hv : Measurable (fun q : ℕ × (ℕ → State p) => q.2 q.1) :=
    measurable_from_prod_countable_right (fun n => measurable_pi_apply n)
  exact hv.comp ((clockIndex_measurable p t).prodMk
    (measurable_fst.comp measurable_subtype_coe))

end
end
end CurieWeiss.Stochastic.CTMC
