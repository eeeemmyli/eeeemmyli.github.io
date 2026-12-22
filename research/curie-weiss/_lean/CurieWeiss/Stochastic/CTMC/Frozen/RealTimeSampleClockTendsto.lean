module

public import CurieWeiss.Stochastic.CTMC.Frozen.DrivingLawProbability
public import CurieWeiss.Stochastic.CTMC.Frozen.SkeletonInitial
import all CurieWeiss.Stochastic.CTMC.Support.ClockGeometry
import all CurieWeiss.Stochastic.CTMC.Support.PhysicalClock
import all CurieWeiss.Stochastic.CTMC.Support.ClockCarrierFacts
import all CurieWeiss.StochasticResearch.InitialBoundary

public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleClockStrictMono

/-! Exact real-time path-model commands for author review only; not admitted. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section

theorem sampleClock_tendsto (p : Parameters) (ω : Sample p) :
    Tendsto (clockSum p ω.val) atTop atTop := by
  apply tendsto_atTop_atTop.2
  intro B
  obtain ⟨M, hM⟩ := exists_nat_gt B
  obtain ⟨n, hn⟩ := ω.property.2 M
  refine ⟨n, fun m hm => ?_⟩
  exact le_trans (lt_trans hM hn).le ((sampleClock_strictMono p ω).monotone hm)

end
end
end CurieWeiss.Stochastic.CTMC
