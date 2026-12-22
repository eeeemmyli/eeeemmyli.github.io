module

public import CurieWeiss.Stochastic.CTMC.Frozen.DrivingLawProbability
public import CurieWeiss.Stochastic.CTMC.Frozen.SkeletonInitial
import all CurieWeiss.Stochastic.CTMC.Support.ClockGeometry
import all CurieWeiss.Stochastic.CTMC.Support.PhysicalClock
import all CurieWeiss.Stochastic.CTMC.Support.ClockCarrierFacts
import all CurieWeiss.StochasticResearch.InitialBoundary

public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeSampleLaw
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeGoodClockMeasurable
public import CurieWeiss.Stochastic.CTMC.Frozen.RealTimeGoodClockAe

/-! Exact real-time path-model commands for author review only; not admitted. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set CurieWeiss.Physical
open scoped BigOperators Topology ENNReal NNReal
namespace CurieWeiss.Stochastic.CTMC
noncomputable section
@[expose] public section

instance sampleLaw_probability (p : Parameters) (start : State p) :
    IsProbabilityMeasure (sampleLaw p start) := by
  apply (MeasurableEmbedding.subtype_coe (goodClock_measurable p)).isProbabilityMeasure_comap
  change ∀ᵐ a ∂drivingLaw p start, a ∈ Set.range (Subtype.val : Sample p → RawSample p)
  simpa [Subtype.range_coe] using goodClock_ae p start

end
end
end CurieWeiss.Stochastic.CTMC
