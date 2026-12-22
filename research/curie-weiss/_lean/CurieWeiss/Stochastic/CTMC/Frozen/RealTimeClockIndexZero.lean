module

public import CurieWeiss.Stochastic.CTMC.Frozen.DrivingLawProbability
public import CurieWeiss.Stochastic.CTMC.Frozen.SkeletonInitial
import all CurieWeiss.Stochastic.CTMC.Support.ClockGeometry
import all CurieWeiss.Stochastic.CTMC.Support.PhysicalClock
import all CurieWeiss.Stochastic.CTMC.Support.ClockCarrierFacts
import all CurieWeiss.StochasticResearch.InitialBoundary

public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeClockIndexCharacterization
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleClockStrictMono

/-! Exact real-time path-model commands for author review only; not admitted. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section

theorem clockIndex_zero (p : Parameters) (ω : Sample p) : clockIndex p ω 0 = 0 := by
  apply (clockIndex_characterization p ω 0 0).mpr
  constructor
  · simp [clockSum]
  · have hs := sampleClock_strictMono p ω (show (0 : ℕ) < 1 by decide)
    simpa [clockSum] using hs

end
end
end CurieWeiss.Stochastic.CTMC
